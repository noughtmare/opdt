{-# LANGUAGE DataKinds, GADTs, TypeAbstractions, LambdaCase, RankNTypes, EmptyCase #-}
{-# OPTIONS_GHC -Wincomplete-patterns -Wincomplete-uni-patterns #-}
module Main (main) where

import Common

data Tm n where
  Var :: !(Fin n) -> Tm n
  App :: Tm n -> Tm n -> Tm n
  Lam :: Tm (S n) -> Tm n

data Val n = VLam (Tm (S n))

data Under x y where
  H :: Under (S Z) Z
  T :: Under x y -> Under (S x) (S y)

data SNat n where
  SZ :: SNat Z
  SS :: SNat n -> SNat (S n)

sub :: Tm n -> (Fin n -> Tm m) -> Tm m
sub (Var i) k = k i
sub (App x y) k = App (sub x k) (sub y k)
sub (Lam x) k = Lam (sub x (\case FZ -> Var FZ; FS i -> sub (k i) (\i -> Var (FS i))))

evalTm :: Tm Z -> Val Z
evalTm (App x y) = case evalTm x of
  VLam z -> evalTm (sub z (\case FZ -> y))
evalTm (Lam x) = VLam x

data Mt n where
  Rav :: Mt (S Z)
  Ppa :: Sp n l r -> Mt l -> Mt r -> Mt n
  Mal :: Mt (S n) -> Mt n
  Mal_ :: Mt n -> Mt n

data Lav = forall n. MalV (Fin n -> Lav) (Mt (S n)) | forall n. MalV_ (Fin n -> Lav) (Mt n)

evalMt :: (Fin n -> Lav) -> Mt n -> Lav
evalMt e Rav = e FZ
evalMt e (Ppa s x y) = case evalMt (e . l s) x of
  MalV e' z -> evalMt (\case FZ -> evalMt (e . r s) y; FS i -> e' i) z
  MalV_ e' z -> evalMt e' z
evalMt e (Mal x) = MalV e x
evalMt e (Mal_ x) = MalV_ e x

main :: IO ()
main = putStrLn "Hello, Haskell!"

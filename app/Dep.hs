{-# LANGUAGE DataKinds, TypeFamilies, PatternSynonyms #-}
{-# OPTIONS_GHC -Wincomplete-patterns -Wincomplete-uni-patterns #-}
module Dep where

import Common
import qualified Data.Kind
import Control.Monad (guard)

type HsType = Data.Kind.Type

-- must be checked
data C n where
  Lam :: C (S n) -> C n
  Infer_ :: I n -> C n
{-# COMPLETE Lam, Infer #-}

pattern Infer x <- Infer_ x where
  Infer (Sig x _) = x 
  Infer x = Infer_ x

-- too syntactic
eqC :: C n -> C n -> Bool
eqC (Lam x) (Lam y) = eqC x y
eqC (Infer x) (Infer y) = eqI x y
eqC _ _ = False

-- inferrable
data I n where
  Sig_ :: C n -> I n -> I n
  Var :: !(Fin n) -> I n
  App :: I n -> C n -> I n
  Type :: I n
  Pi :: I n -> I (S n) -> I n
  Let :: I (S n) -> I (S n) -> I n

pattern Sig x t <- Sig_ x t where
  Sig (Infer_ x) _ = x 
  Sig x t = Sig_ x t
{-# COMPLETE Sig, Var, App, Type, Pi, Let #-}

-- note that we throw away the type annotation if it is unnecessary
-- this is mainly intended to be a compiler IR, so the signatures
-- are assumed to always be correct (and therefore can be thrown
-- away if they are redundant)

-- too syntactic
eqI :: I n -> I n -> Bool
eqI (Sig x1 t1) (Sig x2 t2) = eqC x1 x2 && eqI t1 t2
eqI (Var i) (Var j) = i == j
eqI (App x1 y1) (App x2 y2) = eqI x1 x2 && eqC y1 y2
eqI Type Type = True
eqI (Pi a1 b1) (Pi a2 b2) = eqI a1 a2 && eqI b1 b2
eqI _ _ = False

-- snoc list of types
data Ctx n where
  CNil :: Ctx Z
  CSnoc :: Ctx n -> I n -> Ctx (S n)

-- List of values
data Env n m where
  ENil :: Env Z m
  ECons :: IVal m -> Env n m -> Env (S n) m

lookupEnv :: Env n m -> Fin n -> IVal m
lookupEnv ENil i = case i of {}
lookupEnv (ECons x _) FZ = x
lookupEnv (ECons _ xs) (FS i) = lookupEnv xs i

wkEnv :: Env n m -> Env n (S m)
wkEnv ENil = ENil
wkEnv (ECons x xs) = ECons (wkIV x) (wkEnv xs)

envS :: Env n m -> Env (S n) (S m)
envS e = ECons (VVar FZ) (wkEnv e)

ctxEnvId :: Ctx n -> Env n n
ctxEnvId CNil = ENil
ctxEnvId (CSnoc xs _) = envS (ctxEnvId xs)

data Closure n = forall m. Closure (Env m n) (C (S m))

data CVal n where
  VLam :: Closure n -> CVal n
  VInfer_ :: IVal n -> CVal n
pattern VInfer x <- VInfer_ x where
  VInfer (VSig_ x _) = x
  VInfer x = VInfer_ x
{-# COMPLETE VLam, VInfer #-}

-- the only variables are metavariables! 
data IVal n where
  VSig_ :: CVal n -> IVal n -> IVal n
  VVar :: !(Fin n) -> IVal n
  VApp :: IVal n -> CVal n -> IVal n
  VType :: IVal n
  VPi :: IVal n -> Closure n -> IVal n
pattern VSig x t <- VSig_ x t where
  VSig (VInfer_ x) _ = x
  VSig x t = VSig x t
{-# COMPLETE VSig, VVar, VApp, VType, VPi #-}

-- normI :: I n -> I n
-- normI (Sig (Infer x) _) = normI x
-- normI (Sig x t) = Sig (normC x) (normI t)
-- normI (Var i) = Var i
-- normI (App x y) = App (normI x) (normC y)
-- normI (Pi a b) = Pi (normI a) (normI b)
-- normI Type = Type
-- 
-- normC :: C n -> C n
-- normC (Infer (Sig x _)) = normC x
-- normC (Lam x) = Lam (normC x)
-- normC (Infer x) = Infer (normI x)
-- 
-- normIV :: IVal n -> IVal n
-- normIV (VSig (VInfer x) _) = normIV x
-- normIV (VSig x t) = VSig (normCV x) (normIV t)
-- normIV (VVar i) = VVar i
-- normIV (VApp x y) = VApp (normIV x) (normCV y)
-- normIV (VPi a (Closure e b)) = VPi (normIV a) (Closure e $ normC b)
-- normIV VType = VType
-- 
-- normCV :: CVal n -> CVal n
-- normCV (VInfer (VSig x _)) = normCV x
-- normCV (VLam (Closure e x)) = VLam (Closure e $ normC x)
-- normCV (VInfer x) = VInfer (normIV x)

subEnv :: Env m n -> (Fin n -> IVal n') -> Env m n'
subEnv ENil _ = ENil
subEnv (ECons x xs) s = ECons (subIV x s) (subEnv xs s)

subClosure :: Closure n -> (Fin n -> IVal m) -> Closure m
subClosure (Closure e x) s = Closure (subEnv e s) x

wkIV :: IVal n -> IVal (S n)
wkIV x = subIV x (VVar . FS)

wkCV :: CVal n -> CVal (S n)
wkCV x = subCV x (VVar . FS)

subCV :: CVal n -> (Fin n -> IVal m) -> CVal m
subCV (VLam x) k = VLam (subClosure x k)
subCV (VInfer x) k = VInfer (subIV x k)

subIV :: IVal n -> (Fin n -> IVal m) -> IVal m
subIV (VSig x t) k = VSig (subCV x k) (subIV t k)
subIV (VVar i) k = k i
subIV (VApp x y) k = VApp (subIV x k) (subCV y k)
subIV (VPi a b) k = VPi (subIV a k) (subClosure b k)
subIV VType _ = VType

whnfC :: Env n m -> C n -> CVal m
whnfC e (Lam x) = VLam (Closure e x)
whnfC e (Infer x) = VInfer (whnfI e x)

whnfI :: Env n m -> I n -> IVal m
whnfI e (Sig x t) = VSig (whnfC e x) (whnfI e t)
whnfI e (Var i) = lookupEnv e i
whnfI e (App x y) = case whnfI e x of
  VSig (VLam (Closure ex x)) (VPi a (Closure eb b)) -> 
    let yv = VSig (whnfC e y) a
    in VSig (whnfC (ECons yv ex) x) (VSig (whnfC (ECons yv eb) b) VType)
  VVar i -> VApp (VVar i) (whnfC e y)
  VApp xx xy -> VApp (VApp xx xy) (whnfC e y)
  -- These should error:
  _ -> error "unreachable"
  -- VType -> _
  -- VPi a b -> _
  -- VSig (VInfer x) t -> _ -- unreachable
whnfI e Type = VType
whnfI e (Pi a b) = VPi (whnfI e a) (Closure e (Infer b))
whnfI e (Let x y) = let e' = ECons (whnfI e' x) e in whnfI e' y

-- well-scoped proof terms
-- doesn't really proof anything, 
-- but still helps guide implementation
type Typed :: Nat -> HsType
data Typed n where
  TVar :: Fin n -> Typed n
  -- TVarZ :: Typed (CSnoc ctx a) (Var FZ) (wk a)
  -- TVarS :: Typed ctx x a -> Typed (CSnoc ctx b) (wk x) (wk a)
  TLambda :: Typed (S n) -> Typed n -> Typed n
  -- TLambda :: Typed (CSnoc ctx a) y b -> Typed ctx a Type -> Typed ctx (Lam a y) (Pi a b)
  TApp :: Typed n -> Typed n -> Typed n
  -- TApp :: Typed ctx x (Pi a b) -> Typed ctx y a -> Typed ctx (App x y) (Sub b y)
  TPi :: Typed n -> Typed (S n) -> Typed n
  -- TPi :: Typed ctx a Type -> Typed (CSnoc ctx a) b Type -> Typed ctx (Pi a b) Type
  TType :: Typed n
  -- Typed ctx Type Type

-- TODO:
-- for whnf we need both a proof that the result is equal to the input and that it is in whnf
-- the latter can be done intrinsically by introducing a separate Value data type
-- Should Value use DB levels or co-DB? Or just DB indices?

-- data E ctx a b where
--   EBeta  :: E ctx (App (Lam a) b) (Sub a b)
--   ERefl  :: E ctx a a
--   ESym   :: E ctx a b -> E ctx b a
--   ETrans :: E ctx a b -> E ctx b c -> E ctx a c
--   EPi    :: E ctx a1 a2 -> E (CSnoc ctx a1) ctx b1 b2 -> E ctx (EPi a1 b1) (EPi a2 b2)
--   ELam   :: E (CSnoc ctx a) b1 b2 -> E ctx (Lam b1) (Lam b2)
--   EApp   :: E ctx a1 a2 -> E ctx b1 b2 -> E ctx (App a1 b1) (App a2 b2)
--   ELift  :: E (CSnoc ctx a) 
-- TODO finish this ^

wkI :: I n -> I (S n)
wkI x = subI x (Var . FS)

wkC :: C n -> C (S n)
wkC x = subC x (Var . FS)

wkTyped :: (Fin n -> Fin m) -> Typed n -> Typed m
wkTyped f (TVar i) = TVar (f i)
wkTyped f (TLambda x y) = TLambda (wkTyped (\case FZ -> FZ; FS i -> FS (f i)) x) (wkTyped f y)
wkTyped f (TApp x y) = TApp (wkTyped f x) (wkTyped f y)
wkTyped f (TPi a b) = TPi (wkTyped f a) (wkTyped (\case FZ -> FZ; FS i -> FS (f i)) b)
wkTyped _ TType = TType

check :: Ctx n -> C n -> I n -> Maybe (Typed n)
check ctx (Lam x) (Pi a b) = do
  (Type, pa) <- infer ctx a
  px <- check (CSnoc ctx a) x b
  pure (TLambda px pa)
check ctx (Lam x) _ = Nothing
check ctx (Infer x) t = do
  (t', p) <- infer ctx x
  guard (eqI t t')
  pure p

subC :: C n -> (Fin n -> I m) -> C m
subC (Lam x) k = Lam (subC x (\case FZ -> Var FZ; FS i -> wkI (k i)))
subC (Infer x) k = Infer (subI x k)

subI :: I n -> (Fin n -> I m) -> I m
subI (Sig x t) k = Sig (subC x k) (subI t k)
subI (Var i) k = k i
subI (App x y) k = App (subI x k) (subC y k)
subI (Pi a b) k = Pi (subI a k) (subI b (\case FZ -> Var FZ; FS i -> wkI (k i)))
subI Type _ = Type

infer :: Ctx n -> I n -> Maybe (I n, Typed n)
infer ctx (Sig x t) = do
  p <- check ctx x t
  pure (t, p)
infer (CSnoc ctx x) (Var FZ) = Just (wkI x, TVar FZ)
infer (CSnoc ctx _) (Var (FS i)) = fmap (\(x, y) -> (wkI x, wkTyped FS y)) $ infer ctx (Var i)
infer ctx (App x y) = do
  (x', xp) <- infer ctx x -- whnf
  Pi xa xb <- pure x'
  yp <- check ctx y xa
  pure (subI xb (\case FZ -> x; FS i -> Var i), TApp xp yp)
infer ctx (Pi a b) = do
  (Type, ap) <- infer ctx a -- whnf
  (Type, bp) <- infer (CSnoc ctx a) b -- whnf
  pure (Type, TPi ap bp)
infer ctx Type = pure (Type, TType)

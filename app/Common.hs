module Common where

data Nat where
  Z :: Nat
  S :: Nat -> Nat

data Fin n where
  FZ :: Fin (S n)
  FS :: !(Fin n) -> Fin (S n)
deriving instance Eq (Fin n)

data Th n m where
  K :: Th n m -> Th (S n) (S m)
  D :: Th n m -> Th (S n) m
  E :: Th Z Z

data Sp n l r where
  L :: Sp n l r -> Sp (S n) (S l) r
  R :: Sp n l r -> Sp (S n) l (S r)
  B :: Sp n l r -> Sp (S n) (S l) (S r)
  X :: Sp Z Z Z

l :: Sp n l r -> Fin l -> Fin n
l (L s) FZ = FZ
l (R s) i = FS (l s i)
l (B s) FZ = FZ
l (L s) (FS i) = FS (l s i)
l (B s) (FS i) = FS (l s i)
l X i = case i of {}

r :: Sp n l r -> Fin r -> Fin n
r (R s) FZ = FZ
r (L s) i = FS (r s i)
r (B s) FZ = FZ
r (R s) (FS i) = FS (r s i)
r (B s) (FS i) = FS (r s i)
r X i = case i of {}

{-# OPTIONS --safe #-}

record ⊤ : Set where constructor tt
data ⊥ : Set where
data _≡_ {A : Set} (a : A) : A -> Set where refl : a ≡ a

ap : ∀ {A B : Set} (f : A -> B) {a1 a2 : A} -> (a1 ≡ a2) -> (f a1 ≡ f a2)
ap f refl = refl

data Trit : Set where zero one two : Trit

record WrappedTrit : Set where
  -- no-eta-equality
  constructor mk
  field trit : Trit
open WrappedTrit

pred0W : Trit → WrappedTrit
pred0W zero = mk zero
pred0W one  = mk zero
pred0W two  = mk one

-- pred0W : Trit → WrappedTrit
-- pred0W zero .trit = zero
-- pred0W one  .trit = zero
-- pred0W two  .trit = one

record CannotBeTwo (t : Trit) : Set where
  field
    w : WrappedTrit
    p : w ≡ pred0W (trit w)
    q : w ≡ pred0W t
open CannotBeTwo

bad : (t : Trit) → CannotBeTwo t
bad t = record{ w = _; p = refl; q = refl }

-- oops : ⊥
-- oops with () <- ap trit (bad two .p)
_ = {!   !}

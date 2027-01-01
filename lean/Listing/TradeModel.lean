import Listing.BitModel
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

/-- Joint time bounds for integer radix L = q b. q pays in delay, b
    in startup. All choices precede the input. -/
def TradeClaim : Prop :=
  ∀ p : Nat, 0 < p → ∃ C : Nat, 0 < C ∧
    ∃ policy : (X : Type) → Nat → Nat → Nat → X → Plan X,
    ∀ (q b : Nat), 0 < q → 0 < b →
    ∀ (I : Type) (S : Source I) (r : I),
      let L := q*b
      let F := S.total r
      S.d r < L^p →
      Meets (S.world r) (S.initial r) F (C*b*L^p*F) (C*q*S.g r) (policy _ L b F (S.initial r))

/-- The second endpoint, using the same rounded depth parameter. -/
def LinearClaim : Prop :=
  ∀ p : Nat, 0 < p → ∃ C : Nat, 0 < C ∧
    ∃ (choose : Nat → Nat) (policy : (X : Type) → Nat → Nat → X → Plan X),
    ∀ (I : Type) (S : Source I) (r : I),
      let F := S.total r
      let L := choose (S.d r)
      0 < L ∧ S.d r < L^p ∧ L^p ≤ 2^p * (S.d r+1) ∧
      Meets (S.world r) (S.initial r) F (C*L^p*F) (C*L*S.g r) (policy _ L F (S.initial r))

end Listing

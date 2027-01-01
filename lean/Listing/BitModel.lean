import Listing.Challenge
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

/-- The suffix formulation of Definition 28. All big-O constants have
    already been absorbed into the three constructible functions. -/
structure Source (I : Type) where
  d : I → Nat
  child : I → Bool → I
  answers : I → List (List Bool)
  time : I → Nat
  splitTime : I → Nat
  f : I → Nat
  g : I → Nat
  s : I → Nat
  pos : ∀ x, 0 < g x
  unique : ∀ x, (answers x).Nodup
  bits : ∀ x a, a ∈ answers x → a.length = d x
  listing : ∀ x, time x ≤ f x + g x * (answers x).length
  splitting : ∀ x, 0 < d x → splitTime x ≤ s x
  next : ∀ x, 0 < d x → ∀ b,
    d (child x b) + 1 = d x ∧ (∀ a, a ∈ answers (child x b) ↔ b::a ∈ answers x)
  mono : ∀ x, 0 < d x → ∀ b,
    f (child x b) ≤ f x ∧ g (child x b) ≤ g x ∧ s (child x b) ≤ s x

namespace Source
variable {I : Type} (S : Source I)

def total (r : I) := S.f r + S.g r + S.s r

inductive Below (r : I) : I → Prop where
  | root : Below r r
  | down {i : I} (h : Below r i) (b : Bool) (hd : 0 < S.d i) : Below r (S.child i b)

structure Handle (r : I) where
  path : List Bool
  node : I
  below : S.Below r node

def initial (r : I) : S.Handle r := ⟨[], r, .root⟩

def go {r : I} (x : S.Handle r) (b : Bool) : S.Handle r :=
  if hd : 0 < S.d x.node then
    ⟨x.path ++ [b], S.child x.node b, .down x.below b hd⟩
  else x

def world (r : I) : World (S.Handle r) (List Bool) where
  depth x := S.d x.node
  children x := (S.go x false, S.go x true)
  answers x := (S.answers x.node).map (x.path ++ ·)
  time x := S.time x.node

end Source

/-- Stronger, source-facing acceptance test. The same algorithm is chosen
    before the instance type or the source. The final integer inequality
    states the exponent (p+1)/p without using real powers. -/
def BitClaim : Prop :=
  ∀ p : Nat, 0 < p → ∃ C : Nat, 0 < C ∧
    ∃ (choose : Nat → Nat) (policy : (X : Type) → Nat → Nat → X → Plan X),
    ∀ (I : Type) (S : Source I) (r : I),
      let F := S.total r
      let L := choose (S.d r)
      let M := S.world r
      let x := S.initial r
      0 < L ∧ S.d r < L^p ∧ L ≤ S.d r + 1 ∧
      (L * L^p)^p ≤ (2^p * (S.d r+1))^(p+1) ∧
      M.answers x = S.answers r ∧ Valid M F (S.g r) ∧
      (∀ y : S.Handle r, 0 < S.d y.node → S.splitTime y.node ≤ F) ∧
      Meets M x F (C * L * L^p * F) (C * S.g r) (policy _ L F x)

end Listing

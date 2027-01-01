/- SPDX-License-Identifier: MIT
   Adapted from the specification of listing-to-enumeration v1.0.0.
   Joint endpoint, §8.8, final pair under Improvements.
   Source model: Bringmann, Fischer and Wang, arXiv:2606.02183v2, §8.
   This file contains no proposed scheduler or accounting invariant. -/
set_option autoImplicit false
namespace Endpoint

variable {X A : Type}

/-- Handles include their fixed prefix. Answers have been lifted to the
    original answer space. The order here is the order of a completed run. -/
structure World (X A : Type) where
  depth : X → Nat
  children : X → X × X
  answers : X → List A
  time : X → Nat

/-- F is a common envelope for one split and the additive listing cost.
    A fully written answer has the output convention of §8. -/
structure Valid (M : World X A) (F g : Nat) : Prop where
  pos : 0 < g
  dom : g ≤ F
  time : ∀ x, M.time x ≤ F + g * (M.answers x).length
  unique : ∀ x, (M.answers x).Nodup
  leaf : ∀ x, M.depth x = 0 → (M.answers x).length ≤ 1
  split : ∀ x, M.depth x ≠ 0 →
    M.depth (M.children x).1 + 1 = M.depth x ∧
    M.depth (M.children x).2 + 1 = M.depth x ∧
    (M.answers x).Perm (M.answers (M.children x).1 ++ M.answers (M.children x).2)

/-- Only these instructions are available. A pass is an internal interface.
    An open instruction splits at positive depth and lists at depth zero.
    A race has three continuations, no access to counts or partial output.
    The language describes lazy control, not a materialized decision tree. -/
inductive Plan (X : Type) where
  | stop
  | tick (tail : Plan X)
  | pass (x : X) (tail : Plan X)
  | inspect (x : X) (leaf : Plan X) (fork : X → X → Plan X)
  | race (x y : X) (extra : Nat) (left right timeout : Plan X)

inductive Event (X A : Type) where
  | pay (n : Nat)
  | batch (xs : List A)
  | pass (x : X)

abbrev Trace (X A : Type) := List (Event X A)

/-- x and y run in alternating rounds from scratch, to the first halt
    (left tie) or through F + extra rounds. Only the winner is committed.
    The time fields in this semantics are hidden from the plan. -/
def run (M : World X A) (F : Nat) : Plan X → Trace X A
  | .stop => []
  | .tick tail => .pay F :: run M F tail
  | .pass x tail => .pass x :: run M F tail
  | .inspect x leaf fork =>
    if M.depth x = 0 then
      .pay (M.time x) :: .batch (M.answers x) :: run M F leaf
    else .pay F :: run M F (fork (M.children x).1 (M.children x).2)
  | .race x y b l r t =>
    if M.time x ≤ M.time y then
      if M.time x ≤ F + b then
        .pay (2 * M.time x) :: .batch (M.answers x) :: run M F l
      else .pay (2 * (F+b)) :: run M F t
    else
      if M.time y ≤ F + b then
        .pay (2 * M.time y) :: .batch (M.answers y) :: run M F r
      else .pay (2 * (F+b)) :: run M F t

def charge (F : Nat) : Event X A → Nat
  | .pay n => n
  | .batch _ => 0
  | .pass _ => F

def output : Event X A → List A
  | .batch xs => xs
  | _ => []

def work (F : Nat) : Trace X A → Nat
  | [] => 0
  | e :: t => charge F e + work F t

def printed (s : Trace X A) := s.flatMap output

/-- Contents available by the indicated clock value, including committed
    batches at exactly that instant. This function models the buffer. -/
def ready (F : Nat) : Trace X A → Nat → List A
  | [], _ => []
  | e :: t, clock =>
    if charge F e ≤ clock then output e ++ ready F t (clock - charge F e)
    else []

/-- At slot i (zero based), pop answer i if available, else terminate.
    Every prefix includes charges even when no answer has arrived.
    A full execution, including its tail, must meet the same inequality. -/
def Meets (M : World X A) (x : X) (F start gap : Nat) (P : Plan X) : Prop :=
  let t := run M F P
  (∀ y, Event.pass y ∉ t) ∧
  (printed t).Perm (M.answers x) ∧
  (printed t).Nodup ∧
  (∀ u v, t = u ++ v → work F u ≤ start + gap * (printed u).length) ∧
  (∀ i : Nat, (ready F t (start + (i+1)*gap))[i]? = (printed t)[i]?) ∧
  work F t ≤ start + gap * (printed t).length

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

/-- One constant and one algorithm for all depths, worlds and instances.
    Its only parameters are the depth bound d, the root F, g and the handle.
    The word "printed" in the cost test refers to the internal queue.
    The external service test holds even at and after exhaustion. -/
def Uniform : Prop :=
  ∃ C : Nat, 0 < C ∧
    ∃ policy : (X : Type) → Nat → Nat → Nat → X → Plan X,
    ∀ (d F g : Nat) (X A : Type) (M : World X A), Valid M F g →
    ∀ x : X, M.depth x ≤ d →
      Meets M x F (C * (d+1) * F) (C * g) (policy X d F g x)

/-- Original bit-string input. Root parameters are available under
    Definition 30. Their construction and the implementation of timed
    primitives are external machine-model obligations. -/
def Claim : Prop :=
  ∃ C : Nat, 0 < C ∧
    ∃ policy : (X : Type) → Nat → Nat → Nat → X → Plan X,
    ∀ (I : Type) (S : Source I) (r : I),
      let F := S.total r
      let M := S.world r
      let x := S.initial r
      M.answers x = S.answers r ∧ Valid M F (S.g r) ∧
      (∀ y : S.Handle r, 0 < S.d y.node → S.splitTime y.node ≤ F) ∧
      Meets M x F (C * (S.d r+1) * F) (C * S.g r) (policy _ (S.d r) F (S.g r) x)

end Endpoint

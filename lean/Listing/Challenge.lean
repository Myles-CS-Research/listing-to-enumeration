/- SPDX-License-Identifier: MIT
   Specification for the listing-to-enumeration reduction.
   Source model: Bringmann, Fischer and Wang, arXiv:2606.02183v2, §8.
   This file contains no proposed scheduler or accounting invariant. -/
set_option autoImplicit false
namespace Listing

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

/-- A single family, fixed before the world and input are supplied.
    L can be any positive integer with L^p ≥ d+1. -/
def Claim : Prop :=
  ∀ p : Nat, 0 < p → ∃ C : Nat, 0 < C ∧
    ∀ (L F g : Nat), 0 < L →
    ∀ X : Type, ∃ policy : X → Plan X,
    ∀ (A : Type) (M : World X A), Valid M F g →
    ∀ x : X, M.depth x < L^p →
      Meets M x F (C * L * L^p * F) (C * g) (policy x)

end Listing

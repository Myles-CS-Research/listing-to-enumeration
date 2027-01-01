import Endpoint.Plan
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Endpoint

/-- A reusable unary block length. The product with F below denotes the
    length of a nested loop. Its iterations need not be materialized. -/
abbrev Tape := List Unit

def shrink : Tape → Tape
  | [] => []
  | [_] => [()]
  | _ :: _ :: t => () :: shrink t

def twice (t : Tape) := t ++ t

theorem scales (t : Tape) :
    (shrink t).length = half t.length ∧ (twice t).length = 2*t.length := by
  refine ⟨?_,by simp [twice, Nat.two_mul]⟩
  induction t using shrink.induct with
  | case1 => rfl
  | case2 => simp [shrink,half]
  | case3 _ _ t ih =>
    simp only [shrink, List.length_cons, ih, half]
    omega

/-- While consuming the budget of m splits, allocate two cells after
    each successful child race. On the last success an entire new tape
    is available, with no final scan. -/
def Building (m : Nat) (left acc : Tape) : Prop :=
  acc.length + 2*left.length = 2*m

theorem upgrade (t : Tape) :
    Building t.length t [] ∧
    (∀ l a, Building t.length (()::l) a → Building t.length l (()::()::a)) ∧
    (∀ a, Building t.length [] a → a.length = 2*t.length) := by
  simp [Building]
  omega

def chunks : Tape → Nat → Nat
  | [], _ => 0
  | _::t, F => F + F + chunks t F

theorem rounds (t : Tape) (F : Nat) : F + chunks t F = F + 2*(t.length * F) := by
  induction t with
  | nil => simp [chunks]
  | cons u t ih =>
    simp only [chunks,List.length_cons,Nat.add_one_mul t.length]
    omega

/-- One left-to-right test at time zero and after each round.
    The arguments to this observer are the two halt flags by round.
    No halt time is given to it. -/
def observe (l r : Nat → Bool) : Nat → Option Bool × Nat
  | 0 => (if l 0 then some false else if r 0 then some true else none, 0)
  | k+1 =>
    if l 0 then (some false,0) else if r 0 then (some true,0) else
      let z := observe (fun i => l (i+1)) (fun i => r (i+1)) k
      (z.1,z.2+1)

def flag (t i : Nat) : Bool := decide (t ≤ i)

def outcome (x y k : Nat) : Option Bool × Nat :=
  if x ≤ y then
    if x ≤ k then (some false,x) else (none,k)
  else
    if y ≤ k then (some true,y) else (none,k)

theorem race_rounds (x y k : Nat) :
    observe (flag x) (flag y) k = outcome x y k := by
  induction k generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp [flag,observe,outcome] <;> split <;> rfl
  | succ k ih =>
    cases x with
    | zero => simp [observe, flag, outcome]
    | succ x =>
      cases y with
      | zero => simp [observe, flag, outcome]
      | succ y =>
        have shift (z : Nat) : (fun i => flag (z+1) (i+1)) = flag z := by
          funext i
          simp [flag]
        rw [observe,shift,shift,ih]
        simp [flag, outcome]
        split <;> split <;> rfl

/-- The opaque semantics used in the main proof agrees with
    running the above observer from the initial states. -/
theorem realize {X A : Type} (M : World X A) (F : Nat) (a b : X)
    (t : Tape) (l r u : Plan X) :
    let z := observe (flag (M.time a)) (flag (M.time b)) (F + chunks t F)
    run M F (.race a b (2*(t.length*F)) l r u) =
      Event.pay (2*z.2) :: (match z.1 with
        | none => run M F u
        | some false => Event.batch (M.answers a) :: run M F l
        | some true => Event.batch (M.answers b) :: run M F r) := by
  simp only [rounds, race_rounds, run, outcome]
  split <;> split <;> rfl

end Endpoint

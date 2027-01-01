import Listing.Challenge
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type}

/-- Sequential composition and substitution at a pass. -/
def cat : Plan X → Plan X → Plan X
  | .stop, q => q
  | .tick t, q => .tick (cat t q)
  | .pass x t, q => .pass x (cat t q)
  | .inspect x t k, q => .inspect x (cat t q) (fun a b => cat (k a b) q)
  | .race x y b l r t, q => .race x y b (cat l q) (cat r q) (cat t q)

def plug (k : X → Plan X) : Plan X → Plan X
  | .stop => .stop
  | .tick t => .tick (plug k t)
  | .pass x t => .tick (cat (k x) (plug k t))
  | .inspect x t f => .inspect x (plug k t) (fun a b => plug k (f a b))
  | .race x y b l r t => .race x y b (plug k l) (plug k r) (plug k t)

/-- One waiting handle per invocation. Even the first arrival pays a tick.
    The first timeout branch exports the old handle and holds the new one. -/
def collect (B : Nat) : Plan X → Option X → Plan X
  | .stop, none => .stop
  | .stop, some x => .pass x .stop
  | .tick t, p => .tick (collect B t p)
  | .pass x t, none => .tick (collect B t (some x))
  | .pass x t, some y => .tick (.race y x B
      (collect B t (some x)) (collect B t (some y))
      (.pass y (collect B t (some x))))
  | .inspect x t f, p => .inspect x (collect B t p) (fun a b => collect B (f a b) p)
  | .race x y b l r t, p =>
    .race x y b (collect B l p) (collect B r p) (collect B t p)

def sub (F : Nat) (k : X → Trace X A) : Trace X A → Trace X A
  | [] => []
  | .pay n :: t => .pay n :: sub F k t
  | .batch a :: t => .batch a :: sub F k t
  | .pass x :: t => .pay F :: (k x ++ sub F k t)

def mix (M : World X A) (F B : Nat) : Trace X A → Option X → Trace X A
  | [], none => []
  | [], some x => [.pass x]
  | .pay n :: t, p => .pay n :: mix M F B t p
  | .batch a :: t, p => .batch a :: mix M F B t p
  | .pass x :: t, none => .pay F :: mix M F B t (some x)
  | .pass x :: t, some y =>
    .pay F :: (if M.time y ≤ M.time x then
      if M.time y ≤ F + B then
        .pay (2*M.time y) :: .batch (M.answers y) :: mix M F B t (some x)
      else .pay (2*(F+B)) :: .pass y :: mix M F B t (some x)
    else
      if M.time x ≤ F + B then
        .pay (2*M.time x) :: .batch (M.answers x) :: mix M F B t (some y)
      else .pay (2*(F+B)) :: .pass y :: mix M F B t (some x))

theorem run_cat (M : World X A) (F : Nat) (p q : Plan X) :
    run M F (cat p q) = run M F p ++ run M F q := by
  induction p <;> simp only [cat, run, List.nil_append, List.cons_append, *]
  all_goals (repeat' split) <;> simp_all

theorem run_plug (M : World X A) (F : Nat) (k : X → Plan X) (p : Plan X) :
    run M F (plug k p) = sub F (fun x => run M F (k x)) (run M F p) := by
  induction p <;> simp only [plug, run, run_cat, sub, *]
  all_goals (repeat' split) <;> simp_all [sub]

theorem run_collect (M : World X A) (F B : Nat) (p : Plan X) (w : Option X) :
    run M F (collect B p w) = mix M F B (run M F p) w := by
  induction p generalizing w <;> cases w <;> simp only [collect, run, mix, *]
  all_goals (repeat' split) <;> simp_all [mix]

end Listing

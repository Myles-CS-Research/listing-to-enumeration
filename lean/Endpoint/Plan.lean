import Endpoint.Challenge
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Endpoint
variable {X A : Type}

def seq (q : Plan X) : Plan X → Plan X
  | .stop => q
  | .tick t => .tick (seq q t)
  | .pass x t => .pass x (seq q t)
  | .inspect x l f => .inspect x (seq q l) fun a b => seq q (f a b)
  | .race a b w l r t => .race a b w (seq q l) (seq q r) (seq q t)

theorem run_seq (M : World X A) (F : Nat) (q p : Plan X) :
    run M F (seq q p) = run M F p ++ run M F q := by
  induction p with
  | stop => simp [seq, run]
  | tick t ih | pass _ t ih => simp [seq, run, ih]
  | inspect x l f ih ihf =>
    by_cases e : M.depth x = 0 <;> simp [seq, run, e, ih, ihf]
  | race x y b l r t il ir it =>
    simp only [seq, run]
    split <;> split <;> simp [il, ir, it]

/-- Both slots may run the same job. The duplicated work is charged. -/
def probe (F m : Nat) (x : X) (t : Plan X) : Plan X :=
  .race x x (2 * (m * F)) .stop .stop t

def half (m : Nat) := (m+1)/2

/-- A new block always begins with a probe. 'body n' is the continuation
    past a failed probe. Its r parameter counts remaining splits in the
    current block, including the next one. The implementation is lazy. -/
def body (F : Nat) : Nat → Nat → Nat → X → Plan X
  | 0, _, _, x => .inspect x .stop (fun _ _ => .stop)
  | n+1, m, r, x =>
    .inspect x .stop fun a b =>
      let start := fun k y => probe F k y (body F n k k y)
      let more := fun y => if r = 1 then start (2*m) y else body F n m (r-1) y
      .race a b (2 * (m * F)) (more b) (more a)
        (seq (start (2*m) b) (start (half m) a))

def fresh (F n m : Nat) (x : X) := probe F m x (body F n m m x)

def policy (X : Type) (d F _g : Nat) (x : X) := fresh F d 1 x

end Endpoint

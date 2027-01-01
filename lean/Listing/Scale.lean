import Listing.Accounting
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

/-- Zero rounds pass the input. Each extra round substitutes a fresh
    continuation on every export of the coalesced lower-level stream. -/
def rounds (B : Nat) (low : X → Plan X) : Nat → X → Plan X
  | 0, x => .pass x .stop
  | m+1, x => plug (rounds B low m) (collect B (low x) none)

def oneLevel (x : X) : Plan X :=
  .inspect x .stop (fun a b => .pass a (.pass b .stop))

structure Guarantee (M : World X A) (F g L : Nat) (c h : Int)
    (d : Nat) (x : X) (t : Trace X A) : Prop extends Covers M x d t where
  full : net (basic M F g c h) t ≤ c*h
  cut : peak (basic M F g c h) t ≤ c*(L*h)

variable {c h : Int} {d L : Nat}

def allowance (c h : Int) (m : Nat) := 9*(c*h)*(m+1)
theorem allowance_succ (c h : Int) (m : Nat) :
    allowance c h (m+1) = allowance c h m + 9*(c*h) := by
  simp only [allowance, Int.natCast_add, Int.natCast_one]
  grind

theorem start (valid : Valid M F g) (l : 0 < L) (x : X) :
    Guarantee M F g L 3 F 1 x (run M F (oneLevel x)) := by
  have dom := valid.dom
  have fl := Nat.mul_le_mul_right F (show 1 ≤ L from l)
  simp only [Nat.one_mul] at fl
  have fl' : (F:Int) ≤ L*(F:Int) := by rw [← Int.natCast_mul]; omega
  simp only [oneLevel, run]
  split <;> rename_i hd
  · have mt := valid.time x
    have lim := Nat.mul_le_mul_left g (valid.leaf x hd)
    rw [Nat.mul_one] at lim
    have nn := val_nn g (M.answers x)
    constructor
    · constructor
      · simp [content]
      · simp
    · simp only [basic, net, rate]; omega
    · simp only [basic, peak, rate]; omega
  · obtain ⟨d1,d2,p⟩ := valid.split x hd
    have ne (y : X) : 0 ≤ min (F:Int) (mass M g y) := by
      have := mass_nn M g y; omega
    have a := ne (M.children x).1
    have b := ne (M.children x).2
    constructor
    · constructor
      · simpa [run, content] using p.symm
      · intro y hy
        simp at hy
        rcases hy with rfl | rfl <;> omega
    · simp only [basic, net, rate]; omega
    · simp only [basic, peak, rate]; omega

def coeff : Nat → Nat
  | 0 => 3
  | k+1 => 48 * coeff k

theorem coeff_pos (k : Nat) : 0 < coeff k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (by decide : 0 < 48) ih

end Listing

import Listing.Grid
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

def factor (q : Nat) : Nat → Nat
  | 0 => 3
  | k+1 => coeff (k+1)*q

def limit (L b F : Nat) : Nat → Nat
  | 0 => F
  | k+1 => b*(L^k*F)

def schedule (L b F : Nat) : Nat → X → Plan X
  | 0, x => .inspect x .stop (fun a b => .pass a (.pass b .stop))
  | k+1, x => rounds (limit L b F (k+1)) (schedule L b F k) L x

variable {q b : Nat}

theorem balance (q b F k : Nat) :
    factor q k * limit (q*b) b F k = coeff k * ((q*b)^k * F) := by
  cases k with
  | zero => simp [factor, limit, coeff]
  | succ k => simp only [factor, limit, Nat.pow_succ]; grind

theorem makeFrame (hq : 0 < q) (hb : 0 < b) (F k : Nat) :
    Frame F (limit (q*b) b F (k+1)) b (q*b) (factor q k)
      (limit (q*b) b F k) (↑(coeff k*q : Nat)) := by
  have hl := Nat.mul_pos hq hb
  have pc := coeff_pos k
  have lf (j) : F ≤ (q*b)^j * F := by
    have t := Nat.mul_le_mul_right F (show 1 ≤ (q*b)^j from Nat.pow_pos hl)
    simpa using t
  have more (j) : (q*b)^j*F ≤ b*((q*b)^j*F) := by
    simpa using Nat.mul_le_mul_right ((q*b)^j*F) (show 1 ≤ b from hb)
  have fc : 0 < factor q k ∧ factor q k ≤ coeff k*q := by
    cases k with
    | zero => simp only [factor, coeff]; omega
    | succ k => exact ⟨Nat.mul_pos pc hq, Nat.le_refl _⟩
  constructor
  · omega
  · cases k with
    | zero => simp [limit]
    | succ j => exact Int.ofNat_le.mpr (Nat.le_trans (lf j) (more j))
  · cases k with
    | zero => apply Int.ofNat_le.mpr; simpa [limit] using more 0
    | succ j =>
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_left b (Nat.mul_le_mul_right F
        (Nat.pow_le_pow_right hl (Nat.le_succ j))))
  · exact hb
  · exact hl
  · omega
  · rw [← Int.natCast_mul, balance, ← Int.natCast_mul]
    apply Int.ofNat_le.mpr
    apply Nat.mul_le_mul_left b
    simpa using Nat.mul_le_mul_right ((q*b)^k*F) (show 1 ≤ coeff k from pc)
  · rw [← Int.natCast_mul, ← Int.natCast_mul, balance, ← Int.natCast_mul]
    simp only [limit]
    grind

theorem hierarchy (valid : Valid M F g) (hq : 0 < q) (hb : 0 < b) (k : Nat) (x : X) :
    Guarantee M F g b (factor q k) (limit (q*b) b F k) ((q*b)^k) x
      (run M F (schedule (q*b) b F k x)) := by
  induction k generalizing x with
  | zero => simpa [factor, limit, schedule, oneLevel] using start valid hb x
  | succ k ih =>
    have step := grid_boost valid (makeFrame hq hb F k) (schedule (q*b) b F k) ih x
    rw [factor, coeff, Nat.mul_assoc, Int.natCast_mul 48, schedule,
      show (q*b)^(k+1) = (q*b) * (q*b)^k by rw [Nat.pow_succ, Nat.mul_comm]]
    exact step

end Listing

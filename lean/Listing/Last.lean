import Listing.Scale
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

/-- Only the last event may export a handle without a timeout certificate. -/
def Certified (M : World X A) (g B : Nat) : Trace X A → Prop
  | [] => True
  | .pay _ :: t => Certified M g B t
  | .batch _ :: t => Certified M g B t
  | .pass x :: t => (t = [] ∨ (B:Int) < mass M g x) ∧ Certified M g B t

theorem cert (v : Valid M F g) (B : Nat) (t : Trace X A) (p : Option X) :
    Certified M g B (mix M F B t p) := by
  have large (x : X) (late : F+B < M.time x) : (B:Int) < mass M g x := by
    have := v.time x
    unfold mass value
    omega
  induction t generalizing p with
  | nil => cases p <;> simp [mix, Certified]
  | cons e t ih =>
    cases e with
    | pay | batch => exact ih p
    | pass x =>
      cases p with
      | none => exact ih _
      | some y =>
        simp only [mix, Certified]
        split <;> split
        · exact ih _
        · exact ⟨.inr (large y (by omega)), ih _⟩
        · exact ih _
        · exact ⟨.inr (large y (by omega)), ih _⟩

/-- Use the complete-call allowance only on passes followed by further
    work. A final singleton can use the peak bound all the way to return. -/
theorem last_pass (M : World X A) (F g B : Nat) (c z z' u V : Int)
    (hv : 0 ≤ V) (zz : z' ≤ z) (can : u + z'*B ≤ z*B)
    (k : X → Trace X A)
    (hn : ∀ x, net (rate M F g (winnerRate c z) z B 0) (k x) ≤
        u - z * min (B:Int) (mass M g x))
    (hp : ∀ x, peak (rate M F g (winnerRate c z) z B 0) (k x) ≤ V)
    (t : Trace X A) (good : Certified M g B t) :
    peak (rate M F g (winnerRate c z) z B 0) (sub F k t) ≤
      peak (rate M F g (winnerRate c z') z' B 0) t + V + F := by
  induction t with
  | nil => simp only [sub, peak]; omega
  | cons e t ih =>
    cases e with
    | pay =>
      have := ih good
      simp only [sub, peak, rate]; omega
    | batch a =>
      have := ih good
      have bound := Int.mul_le_mul_of_nonneg_right
        (show winnerRate c z' ≤ winnerRate c z by unfold winnerRate; omega) (val_nn g a)
      simp only [sub, peak, rate]; omega
    | pass x =>
      have := hp x
      have n := hn x
      obtain ⟨hl,tail⟩ := good
      have next := ih tail
      rcases hl with rfl|late
      · simp only [sub, List.append_nil, peak, rate]; omega
      · have full : min (B:Int) (mass M g x) = B := by omega
        rw [full] at n
        simp only [sub, peak, peak_append, rate, full]
        omega

end Listing

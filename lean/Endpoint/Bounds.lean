import Endpoint.Plan
import Endpoint.Accounting
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Endpoint
variable {X A : Type} {M : World X A} {F g n m r : Nat} {a b : List A}

def startPeak (F n m : Nat) : Int := 72 * ↑(n * F) + 48 * ↑(m * F)
def residualPeak (F n m r : Nat) : Int :=
  72 * ↑(n * F) + 96 * ↑(m * F) - 60 * ↑(r * F)
def credit (F g m : Nat) (a : List A) : Int :=
  2 * ↑F - 160 * min (↑(m * F)) (value g a)
def residualEnd (F g m r : Nat) (a : List A) : Int :=
  credit F g (2*m) a + 3 * ↑(r * F)

abbrev Block (F g n m : Nat) (s : Trace X A) (a : List A) :=
  Cert F g s a (startPeak F n m) (credit F g m a)

abbrev Segment (F g n m r : Nat) (s : Trace X A) (a : List A) :=
  Cert F g s a (residualPeak F n m r) (residualEnd F g m r a)

theorem scale_pos (F : Nat) (p : 0 < m) : F ≤ m * F := by
  simpa using Nat.mul_le_mul_right F (show 1 ≤ m from p)

theorem run_bound (v : Valid M F g) (x : X) :
    (M.time x : Int) ≤ F + value g (M.answers x) := by
  have := v.time x
  unfold value
  omega

theorem cap_sound (v : Valid M F g) (x : X) (k : Nat)
    (slow : ¬ M.time x ≤ F + k) : (k : Int) < value g (M.answers x) := by
  have := run_bound v x
  omega

/-- Turn the bound on m remaining steps into the contract for a fresh
    block. On timeout the stronger terminal estimate absorbs the probe. -/
theorem enter (v : Valid M F g) (x : X) (p : 0 < m)
    (t : Plan X) (ok : Segment F g n m m (run M F t) (M.answers x)) :
    Block F g n m (run M F (probe F m x t)) (M.answers x) := by
  have dom := scale_pos F p
  simp only [probe, run, Nat.le_refl, if_true]
  split
  · have := run_bound v x
    have := value_pos g (M.answers x)
    apply (Cert.batch g (M.answers x) (2*M.time x)).adjust
    · unfold startPeak
      omega
    · unfold credit
      omega
  · rename_i slow
    have := cap_sound v x _ slow
    apply (ok.pay _).adjust
    · unfold residualPeak startPeak
      omega
    · simp only [residualEnd, credit, Nat.mul_assoc]
      omega

theorem at_leaf (v : Valid M F g) (x : X) (z : M.depth x = 0)
    (p : 0 < m) (u : r ≤ m) :
    Segment (X:=X) F g n m r [.pay (M.time x),.batch (M.answers x)] (M.answers x) := by
  have tm := run_bound v x
  have small : value g (M.answers x) ≤ (F : Int) := by
    have := Nat.mul_le_mul_left g (v.leaf x z)
    have := v.dom
    simp only [Nat.mul_one] at *
    unfold value
    omega
  have := value_pos g (M.answers x)
  have := scale_pos F p
  have := Nat.mul_le_mul_right F u
  apply (Cert.batch g (M.answers x) (M.time x)).adjust
  · unfold residualPeak
    omega
  · unfold residualEnd credit
    omega

/-- The race completed on one child. Its size is not compared to its
    sibling's size. The split and both simulations are fully charged. -/
theorem winner (p : 0 < m) (u : 0 < r) (w : r ≤ m) (q : Nat)
    (timed : q ≤ F + 2 * (m*F)) (list : (q : Int) ≤ F + value g a)
    {s : Trace X A} (tail : Segment F g n m (r-1) s b) :
    Segment F g (n+1) m r (.pay F :: .pay (2*q) :: .batch a :: s) (a ++ b) := by
  have := scale_pos F p
  have := Nat.mul_le_mul_right F w
  have := value_pos g a
  have rel : (r-1)*F + F = r*F := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel u]
  apply (((Cert.batch g a (2*q)).append tail).pay F).adjust
  · simp only [residualPeak, Nat.add_one_mul n F]
    omega
  · simp only [residualEnd, credit, value_append]
    omega

theorem half_bounds (F : Nat) (p : 0 < m) :
    0 < half m ∧ m*F ≤ 2*(half m*F) ∧ 2*(half m*F) ≤ m*F + F := by
  have l : m ≤ 2 * half m := by unfold half; omega
  have h : 2 * half m ≤ m + 1 := by unfold half; omega
  refine ⟨by unfold half; omega,?_,?_⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right F l
  · simpa only [Nat.mul_assoc, Nat.add_one_mul m F] using Nat.mul_le_mul_right F h

/-- On double timeout the first child starts on the smaller scale. Its
    final credit is already available at every cut in the second child. -/
theorem fork (p : 0 < m) (w : r ≤ m)
    (ha : (↑(2 * (m*F)) : Int) < value g a) (hb : (↑(2 * (m*F)) : Int) < value g b)
    {s t : Trace X A} (first : Block F g n (half m) s a) (second : Block F g n (2*m) t b) :
    Segment F g (n+1) m r
      (.pay F :: .pay (2*(F+2*(m*F))) :: (s ++ t)) (a ++ b) := by
  have := scale_pos F p
  have := Nat.mul_le_mul_right F w
  obtain ⟨_,lo,hi⟩ := half_bounds F p
  apply (((first.append second).pay _).pay _).adjust
  · simp only [credit, startPeak, residualPeak, Nat.mul_assoc, Nat.add_one_mul n F]
    omega
  · simp only [credit, residualEnd, Nat.mul_assoc, value_append]
    omega

end Endpoint

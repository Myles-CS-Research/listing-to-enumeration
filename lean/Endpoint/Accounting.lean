import Endpoint.Slots
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Endpoint
variable {X A : Type} {F g : Nat} {s t : Trace X A} {a b : List A}
  {P Q R S : Int}

def value (g : Nat) (a : List A) : Int := ↑(g * a.length)
def debt (F g : Nat) (s : Trace X A) : Int := ↑(work F s) - 256 * value g (printed s)

theorem value_pos (g : Nat) (a : List A) : 0 ≤ value g a := by
  unfold value
  omega

theorem value_append (g : Nat) (a b : List A) :
    value g (a ++ b) = value g a + value g b := by
  simp [value, Nat.mul_add]

theorem debt_append (F g : Nat) (s t : Trace X A) :
    debt F g (s ++ t) = debt F g s + debt F g t := by
  simp only [debt, work_append, print_append, value_append, Int.natCast_add]
  omega

structure Cert (F g : Nat) (s : Trace X A) (a : List A) (P Q : Int) : Prop where
  closed : ∀ x, Event.pass x ∉ s
  perm : (printed s).Perm a
  peak : ∀ u v, s = u ++ v → debt F g u ≤ P
  last : debt F g s ≤ Q

namespace Cert

theorem adjust (h : Cert F g s a P Q) (hp : P ≤ R) (hq : Q ≤ S) :
    Cert F g s a R S :=
  ⟨h.closed, h.perm, fun u v e => Int.le_trans (h.peak u v e) hp, Int.le_trans h.last hq⟩

theorem rewriteAnswers (h : Cert F g s a P Q) (e : a.Perm b) :
    Cert F g s b P Q :=
  ⟨h.closed, h.perm.trans e, h.peak, h.last⟩

theorem append (l : Cert F g s a P Q) (r : Cert F g t b R S) :
    Cert F g (s ++ t) (a ++ b) (max P (Q+R)) (Q+S) := by
  refine ⟨fun x => by simp [l.closed x, r.closed x], ?_, ?_, ?_⟩
  · rw [print_append]
    exact l.perm.append r.perm
  · intro u v e
    rcases List.append_eq_append_iff.mp e with ⟨w,rfl,hw⟩|⟨w,hw,_⟩
    · rw [debt_append]
      have := r.peak w v hw
      have := l.last
      omega
    · have := l.peak u w hw
      omega
  · rw [debt_append]
    exact Int.add_le_add l.last r.last

theorem pay (n : Nat) (h : Cert F g s a P Q) :
    Cert F g (.pay n :: s) a (n + P) (n + Q) := by
  have step (t : Trace X A) : debt F g (.pay n :: t) = n + debt F g t := by
    have e : printed (.pay n :: t) = printed t := by simp [printed, output]
    simp only [debt, work, e, charge, Int.natCast_add]
    omega
  refine ⟨fun x => by simp [h.closed x], ?_, ?_, ?_⟩
  · simpa [printed, output] using h.perm
  · intro u v e
    cases u with
    | nil =>
      have := h.peak [] s rfl
      simp [debt, printed, work, value] at this ⊢
      omega
    | cons i u =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      rw [step]
      exact Int.add_le_add_left (h.peak u v he) _
  · rw [step]
    exact Int.add_le_add_left h.last _

theorem batch (g : Nat) (a : List A) (n : Nat) :
    Cert F g (X := X) [.pay n, .batch a] a n (n - 256*value g a) := by
  have h : Cert F g (X := X) [.batch a] a 0 (-(256*value g a)) := by
    refine ⟨by simp, by simp [printed, output], ?_, ?_⟩
    · intro u v e
      have z := work_append F u v
      rw [← e] at z
      simp only [work,charge] at z
      have := value_pos g (printed u)
      unfold debt
      omega
    · simp [debt, work, charge, printed, output]
  exact (h.pay n).adjust (by omega) (by omega)

end Cert
end Endpoint

import Endpoint.Induction
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Endpoint
variable {X A : Type} {M : World X A} {F g : Nat} {s t : Trace X A}
  {a b : Nat}

/-- Control cannot be hidden by zero-time or empty batches. -/
def Dense (F a : Nat) (s : Trace X A) : Prop :=
  ∀ u w, s = u ++ w → u.length ≤ a + 4*work F u

namespace Dense

theorem short (h : s.length ≤ a) : Dense F a s := by
  intro u w e
  rw [e, List.length_append] at h
  omega

theorem cons (e : Event X A) (h : Dense F a s) (cost : 1+a ≤ b + 4*charge F e) :
    Dense F b (e::s) := by
  intro u w he
  cases u with
  | nil => simp
  | cons x xs =>
    obtain ⟨rfl,eq⟩ := List.cons.inj he
    have := h xs w eq
    simp only [List.length_cons,work]
    omega

theorem append (l : Dense F a s) (r : Dense F b t) : Dense F (a+b) (s ++ t) := by
  intro u w e
  rcases List.append_eq_append_iff.mp e with ⟨z,rfl,h⟩|⟨z,h,_⟩
  · have := r z w h
    have := l s [] (by simp)
    rw [List.length_append, work_append]
    omega
  · have := l u z h
    omega

theorem probe_ok {m : Nat} {p : Plan X} {x : X}
    (pos : 0 < F) (h : Dense F 2 (run M F p)) :
    Dense F 2 (run M F (probe F m x p)) := by
  simp only [probe,run,Nat.le_refl,if_true]
  split
  · exact short (by simp)
  · apply cons _ h
    simp only [charge]
    omega

theorem sibling {x y : X} {l r i j : Plan X} {B : Nat}
    (pos : 0 < F) (L : Dense F 2 (run M F l)) (R : Dense F 2 (run M F r))
    (I : Dense F 2 (run M F i)) (J : Dense F 2 (run M F j)) :
    Dense F 2 (.pay F :: run M F (.race x y B l r (seq j i))) := by
  apply cons _ (a := 5) _ (by simp [charge]; omega)
  simp only [run, run_seq]
  split <;> split
  · apply cons _ (a := 4) _ (by omega)
    exact cons _ L (by omega)
  · exact cons _ (I.append J) (by omega)
  · apply cons _ (a := 4) _ (by omega)
    exact cons _ R (by omega)
  · exact cons _ (I.append J) (by omega)

theorem body_ok (pos : 0 < F) (n m r : Nat) (x : X) :
    Dense F 2 (run M F (body F n m r x)) := by
  induction n generalizing m r x with
  | zero =>
    simp only [body,run]
    split <;> exact short (by simp)
  | succ n ih =>
    rw [body,run]
    split
    · exact short (by simp [run])
    · have more (y : X) : Dense F 2 (run M F
          (if r = 1 then fresh F n (2*m) y else body F n m (r-1) y)) := by
        split
        · exact probe_ok pos (ih _ _ _)
        · exact ih _ _ _
      exact sibling pos (more _) (more _)
        (probe_ok pos (ih _ _ _)) (probe_ok pos (ih _ _ _))

end Dense

theorem control (v : Valid M F g) (d : Nat) (x : X) :
    Dense F 2 (run M F (policy X d F g x)) := by
  have pos := Nat.lt_of_lt_of_le v.pos v.dom
  exact Dense.probe_ok pos (Dense.body_ok pos _ _ _ _)

end Endpoint

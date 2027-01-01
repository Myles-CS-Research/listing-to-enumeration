import Endpoint.Bounds
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Endpoint
variable {X A : Type} {M : World X A} {F g n m r : Nat}

/-- Reorder only the coverage proof. The target budget depends on
    the number of answers and is invariant under this permutation. -/
theorem transfer {s : Trace X A} {a b : List A}
    (h : Segment F g n m r s a) (eq : a.Perm b) : Segment F g n m r s b := by
  have e : residualEnd F g m r a = residualEnd F g m r b := by
    simp only [residualEnd, credit, value, eq.length_eq]
  exact (h.rewriteAnswers eq).adjust (by omega) (by omega)

/-- Verifies the split and every possible race outcome on distinct
    subproblems, including ties and a winner with more answers. -/
theorem combine (v : Valid M F g) (p : 0 < m) (u : 0 < r) (w : r ≤ m)
    (a b : X) (l rgt left right : Plan X)
    (afterA : Segment F g n m (r-1) (run M F l) (M.answers b))
    (afterB : Segment F g n m (r-1) (run M F rgt) (M.answers a))
    (first : Block F g n (half m) (run M F left) (M.answers a))
    (second : Block F g n (2*m) (run M F right) (M.answers b)) :
    Segment F g (n+1) m r
      (.pay F :: run M F (.race a b (2*(m*F)) l rgt (seq right left)))
      (M.answers a ++ M.answers b) := by
  simp only [run, run_seq]
  split
  · rename_i le
    split
    · rename_i t
      exact winner p u w _ t (run_bound v a) afterA
    · rename_i slow
      exact fork p w (cap_sound v a _ slow) (cap_sound v b _ (by omega)) first second
  · rename_i le
    split
    · rename_i t
      exact transfer (winner p u w _ t (run_bound v b) afterB) List.perm_append_comm
    · rename_i slow
      exact fork p w (cap_sound v a _ (by omega)) (cap_sound v b _ slow) first second

theorem reset {s : Trace X A} {a : List A} (h : Block F g n (2*m) s a) :
    Segment F g n m 0 s a := by
  apply h.adjust
  · simp only [startPeak, residualPeak, Nat.zero_mul, Nat.mul_assoc]
    omega
  · simp [residualEnd]

theorem segments (v : Valid M F g) (n : Nat) :
    ∀ (m r : Nat) (x : X), 0 < m → 0 < r → r ≤ m → M.depth x ≤ n →
    Segment F g n m r (run M F (body F n m r x)) (M.answers x) := by
  induction n with
  | zero =>
    intro m r x p u w h
    have z : M.depth x = 0 := by omega
    simp only [body, run, z, if_true]
    exact at_leaf v x z p w
  | succ n ih =>
    intro m r x p u w h
    by_cases z : M.depth x = 0
    · simp only [body, run, z, if_true]
      exact at_leaf v x z p w
    obtain ⟨da, db, eq⟩ := v.split x z
    have start (k : Nat) (y : X) (pk : 0 < k) (dy : M.depth y ≤ n) :
        Block F g n k (run M F (fresh F n k y)) (M.answers y) :=
      enter v y pk _ (ih k k y pk pk (by omega) dy)
    have more (y : X) (dy : M.depth y ≤ n) :
        Segment F g n m (r-1)
          (run M F (if r = 1 then fresh F n (2*m) y else body F n m (r-1) y))
          (M.answers y) := by
      split
      · rename_i one
        rw [one, Nat.sub_self]
        exact reset (start (2*m) y (by omega) dy)
      · exact ih m (r-1) y p (by omega) (by omega) dy
    have a : M.depth (M.children x).1 ≤ n := by omega
    have b : M.depth (M.children x).2 ≤ n := by omega
    rw [body, run, if_neg z]
    exact transfer (combine v p u w _ _ _ _ _ _
      (more _ b) (more _ a)
      (start (half m) _ (half_bounds F p).1 a)
      (start (2*m) _ (by omega) b)) eq.symm

theorem blocks (v : Valid M F g) (n m : Nat) (x : X) (p : 0 < m)
    (h : M.depth x ≤ n) :
    Block F g n m (run M F (fresh F n m x)) (M.answers x) :=
  enter v x p _ (segments v n m m x p p (by omega) h)

end Endpoint

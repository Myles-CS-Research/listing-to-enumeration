import Listing.Hierarchy
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

theorem work_append (F : Nat) (u v : Trace X A) :
    work F (u ++ v) = work F u + work F v := by
  induction u <;> simp [work, *, Nat.add_assoc]

theorem print_append (u v : Trace X A) :
    printed (u ++ v) = printed u ++ printed v := by simp [printed]

/-- Either the stream has finished, or the next unaffordable event is a
    charge without output. This includes the case of a zero clock. -/
theorem clock_cut (F : Nat) (s : Trace X A) (n : Nat) :
    ∃ u v, s = u ++ v ∧ ready F s n = printed u ∧
      (v = [] ∨ ∃ e r, v = e :: r ∧ output e = [] ∧ n < work F u + charge F e) := by
  induction s generalizing n with
  | nil => exact ⟨[],[],rfl,rfl,.inl rfl⟩
  | cons e t ih =>
    by_cases lim : charge F e ≤ n
    · obtain ⟨u,v,h,k,br⟩ := ih (n - charge F e)
      refine ⟨e::u,v,by simp [h],?_,?_⟩
      · simp [ready, lim, k, printed]
      · rcases br with fin | ⟨a,r,ha,oa,late⟩
        · exact .inl fin
        · exact .inr ⟨a,r,ha,oa,by simp only [work]; omega⟩
    · refine ⟨[], e :: t, rfl, by simp [ready, lim, printed], .inr ⟨e,t,rfl,?_,?_⟩⟩
      · cases e <;> simp_all [charge, output]
      · simp only [work]; omega

theorem slots (F S G : Nat) (t : Trace X A)
    (pref : ∀ u v, t = u ++ v → work F u ≤ S + G * (printed u).length) (i : Nat) :
    (ready F t (S + (i+1)*G))[i]? = (printed t)[i]? := by
  obtain ⟨u,v,h,eq,br⟩ := clock_cut F t (S + (i+1)*G)
  rw [eq, h, print_append]
  rcases br with fin | ⟨e,r,hv,oe,late⟩
  · simp [fin, printed]
  · apply (List.getElem?_append_left _).symm
    have charge_bound := pref (u ++ [e]) r (by simp [h, hv])
    have empty : printed [e] = [] := by simp [printed, oe]
    simp only [work_append, work, Nat.add_zero, print_append, empty,
      List.append_nil] at charge_bound
    by_cases le : (printed u).length ≤ i
    · have := Nat.mul_le_mul_left G (show (printed u).length ≤ i+1 by omega)
      rw [Nat.mul_comm G (i+1)] at this
      omega
    · omega

theorem closed_trace (M : World X A) (F g C : Nat) (H : Int) (t : Trace X A)
    (hp : ∀ y, Event.pass y ∉ t) :
    content M t = printed t ∧
    net (basic M F g C H) t = (work F t : Int) - ↑(C*g*(printed t).length : Nat) := by
  induction t with
  | nil => simp [content, printed, net, work]
  | cons a t ih =>
    obtain ⟨left,right⟩ := ih (fun y h => hp y (List.mem_cons_of_mem a h))
    have eq : printed (a::t) = output a ++ printed t := by simp [printed]
    rw [eq]
    unfold basic at right
    cases a with
    | pass x => exact False.elim (hp x (by simp))
    | pay n =>
      simp only [content, output, List.nil_append, left, work, charge, net, right, basic, rate,
        Int.natCast_add]
      exact ⟨trivial,by omega⟩
    | batch l =>
      simp only [content, output, left, work, charge, Nat.zero_add, net, right, basic, rate,
        List.length_append, Nat.mul_add, Int.natCast_add, value, Int.natCast_mul]
      exact ⟨trivial, by grind⟩

end Listing

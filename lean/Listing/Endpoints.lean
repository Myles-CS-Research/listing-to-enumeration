import Listing.Bridge
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

theorem finishGrid (valid : Valid M F g) {C b d H : Nat} {x : X} {t : Trace X A}
    (hd : M.depth x < d) (good : Guarantee M F g b C H d x t) :
    (∀ y, Event.pass y ∉ t) ∧ (printed t).Perm (M.answers x) ∧ (printed t).Nodup ∧
    (∀ u v, t = u ++ v → work F u ≤ C*b*H + C*g*(printed u).length) := by
  have no (y : X) : Event.pass y ∉ t := by
    intro hy
    have := good.deep y hy
    omega
  have perm := good.perm
  rw [(closed_trace M F g C (H:Int) t no).1] at perm
  refine ⟨no,perm,perm.symm.nodup (valid.unique x),?_⟩
  intro u v huv
  have del := prefix_net (basic M F g C (H:Int)) u v
  rw [← huv, (closed_trace M F g C (H:Int) u
    (fun y h => no y (by rw [huv]; exact List.mem_append_left v h))).2] at del
  have pk := good.cut
  have mul : (C:Int)*(b*(H:Int)) = ↑(C*b*H : Nat) := by
    simp only [Int.natCast_mul, Int.mul_assoc]
  rw [mul] at pk
  omega


theorem timed (val : Valid M F g) {p q b : Nat}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) {x : X} (hd : M.depth x < (q*b)^p) :
    Meets M x F (coeff p*b*(q*b)^p*F) (coeff p*q*g) (schedule (q*b) b F p x) := by
  have t := hierarchy val hq hb p x
  obtain ⟨no,perm,nd,pr⟩ := finishGrid val hd t
  have fc : factor q p = coeff p*q := by
    cases p with
    | zero => omega
    | succ => rfl
  have e : factor q p * b * limit (q*b) b F p = coeff p*b*(q*b)^p*F := by
    rw [Nat.mul_comm (factor q p) b, Nat.mul_assoc, balance]
    grind
  rw [e, fc] at pr
  exact ⟨no,perm,nd,pr,slots _ _ _ _ pr, pr _ [] (List.append_nil _).symm⟩

theorem fixed (val : Valid M F g) {p L : Nat}
    (hp : 0 < p) (hl : 0 < L) {x : X} (hd : M.depth x < L^p) :
    Meets M x F (coeff p*L*L^p*F) (coeff p*g) (schedule L L F p x) := by
  simpa only [Nat.one_mul, Nat.mul_one] using
    (timed val hp (by decide : 0 < 1) hl (x := x) (by simpa using hd))

theorem generic : Claim := by
  intro p hp
  refine ⟨coeff p, coeff_pos p, ?_⟩
  intro L F g l X
  exact ⟨schedule L L F p, fun _ _ v _ hd => fixed v hp l hd⟩

theorem bitResult : BitClaim := by
  intro p hp
  refine ⟨coeff p, coeff_pos _, radix p, (fun _ L F => schedule L L F p), ?_⟩
  intro I S r
  obtain ⟨lo,mid,hi,pw⟩ := rootBound hp (S.d r)
  have v := S.lifted r
  refine ⟨lo,mid,hi,pw,?_,v,(fun y h => S.cost y h),fixed v hp lo mid⟩
  simp [Source.world, Source.initial]

theorem trade : TradeClaim := by
  intro p hp
  refine ⟨coeff p, coeff_pos p, (fun _ L b F => schedule L b F p), ?_⟩
  intro q b hq hb I S r
  dsimp only
  intro hd
  exact timed (S.lifted r) hp hq hb hd

theorem linear : LinearClaim := by
  intro p hp
  refine ⟨coeff p, coeff_pos p, radix p, (fun _ L F => schedule L 1 F p), ?_⟩
  intro I S r
  obtain ⟨lo,mid,_⟩ := rootBound hp (S.d r)
  refine ⟨lo,mid,radixPower hp _,?_⟩
  simpa only [Nat.mul_one] using (timed (S.lifted r) hp lo (by decide : 0 < 1)
    (x := S.initial r) (by simpa [Source.world, Source.initial] using mid))

end Listing

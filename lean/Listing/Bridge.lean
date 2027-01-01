import Listing.Slots
import Listing.TradeModel
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

theorem injective_map {a b : Type} (f : a → b)
    (inj : ∀ x y, f x = f y → x = y) (l : List a) (ok : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp ok
    refine List.nodup_cons.mpr ⟨?_, ih ht⟩
    intro h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    exact hx (inj y x e ▸ hy)

namespace Source
variable {I : Type} (S : Source I) {r : I}

theorem beneath (x : I) (a : S.Below r x) :
    S.f x ≤ S.f r ∧ S.g x ≤ S.g r ∧ S.s x ≤ S.s r := by
  induction a with
  | root => omega
  | down h b hd ih =>
    have := S.mono _ hd b
    omega

theorem at_zero (i : I) (h : S.d i = 0) : (S.answers i).length ≤ 1 := by
  have only (a) (m : a ∈ S.answers i) : a = [] :=
    List.length_eq_zero_iff.mp ((S.bits i a m).trans h)
  have nd := S.unique i
  cases he : S.answers i with
  | nil => simp
  | cons x t =>
    cases t with
    | nil => simp
    | cons y ys =>
      have ex := only x (by simp [he])
      have ey := only y (by simp [he])
      rw [he,ex,ey] at nd
      simp at nd

theorem partition (i : I) (hi : 0 < S.d i) :
    (S.answers i).Perm
      ((S.answers (S.child i false)).map (false :: ·) ++
       (S.answers (S.child i true)).map (true :: ·)) := by
  have sep (b : Bool) : ((S.answers (S.child i b)).map (b :: ·)).Nodup :=
    injective_map _ (by intro x y h; simpa using h) _ (S.unique _)
  have dis := List.nodup_append.mpr (And.intro (sep false) (And.intro (sep true)
    (by
      intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      simp)))
  apply (List.perm_ext_iff_of_nodup (S.unique i) dis).mpr
  intro a
  cases a with
  | nil =>
    have no : [] ∉ S.answers i := by
      intro h
      have := S.bits i [] h
      simp at this
      omega
    simp [no]
  | cons b a =>
    cases b <;> simp [(S.next i hi false).2, (S.next i hi true).2]

theorem lifted (r : I) : Valid (S.world r) (S.total r) (S.g r) := by
  refine ⟨S.pos r, by unfold total; omega, ?_,?_,?_,?_⟩
  · intro x
    obtain ⟨hf,hg,_⟩ := S.beneath x.node x.below
    have tm := S.listing x.node
    have mg := Nat.mul_le_mul_right (S.answers x.node).length hg
    simp only [world, total, List.length_map]
    omega
  · intro x
    exact injective_map (x.path ++ ·) (fun _ _ h => List.append_cancel_left h) _ (S.unique _)
  · intro x h
    simp only [world, List.length_map]
    exact S.at_zero x.node h
  · intro x hd
    have h : 0 < S.d x.node := Nat.pos_of_ne_zero hd
    have e := (S.partition x.node h).map (x.path ++ ·)
    simp [world, go, h, (S.next x.node h false).1, (S.next x.node h true).1,
      List.map_append, List.map_map, Function.comp_def, List.append_assoc] at e ⊢
    exact e

theorem cost (x : S.Handle r) (hd : 0 < S.d x.node) : S.splitTime x.node ≤ S.total r := by
  have := S.splitting x.node hd
  have := S.beneath x.node x.below
  unfold total
  omega

end Source

/-- Search upward for the least L with d < L^p. -/
def rootLoop (p d : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => let a := rootLoop p d n; if d < a^p then a else a+1

theorem rootInv (p d n : Nat) :
    let a := rootLoop p d n
    0 < a ∧ a ≤ n+1 ∧ (a = n+1 ∨ d < a^p) ∧ (a = 1 ∨ (a-1)^p ≤ d) := by
  induction n with
  | zero => simp [rootLoop]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [rootLoop]
    split
    · omega
    · rw [Nat.add_sub_cancel]
      omega

def radix (p d : Nat) := rootLoop p d d

theorem radixPower {p : Nat} (_hp : 0 < p) (d : Nat) : (radix p d)^p ≤ 2^p*(d+1) := by
  let L := radix p d
  obtain ⟨pos,_,_,prev⟩ :
    0 < L ∧ L ≤ d+1 ∧ (L = d+1 ∨ d < L^p) ∧ (L = 1 ∨ (L-1)^p ≤ d) := rootInv p d d
  have small : L^p ≤ 2^p*(d+1) := by
    by_cases one : L = 1
    · rw [one, Nat.one_pow]
      exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by omega)
    have up := Nat.pow_le_pow_left (show L ≤ 2*(L-1) by omega) p
    rw [Nat.mul_pow] at up
    exact Nat.le_trans up (Nat.mul_le_mul_left _ (by omega))
  exact small

theorem rootBound {p : Nat} (hp : 0 < p) (d : Nat) :
    let L := radix p d
    0 < L ∧ d < L^p ∧ L ≤ d+1 ∧ (L*L^p)^p ≤ (2^p * (d+1))^(p+1) := by
  let L := radix p d
  obtain ⟨pos,ub,stop,prev⟩ :
    0 < L ∧ L ≤ d+1 ∧ (L = d+1 ∨ d < L^p) ∧ (L = 1 ∨ (L-1)^p ≤ d) := rootInv p d d
  have h : d < L^p := by
    rcases stop with e|e
    · have le := Nat.pow_le_pow_right pos hp
      rw [Nat.pow_one] at le
      omega
    exact e
  refine ⟨pos,h,ub,?_⟩
  have small := radixPower hp d
  change (L*L^p)^p ≤ _
  rw [Nat.mul_comm L, ← Nat.pow_succ, ← Nat.pow_mul, Nat.mul_comm (p+1), Nat.pow_mul]
  exact Nat.pow_le_pow_left small _

end Listing

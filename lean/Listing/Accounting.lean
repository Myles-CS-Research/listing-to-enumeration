import Listing.Scores
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

/-- A scale change. h is the incoming cap, B the race allowance,
    u the overhead for a recursive continuation, z the new pass credit. -/
structure Budget (F B : Nat) (c z h u : Int) : Prop where
  base : F ≤ B
  c0 : 0 ≤ c
  z0 : 0 ≤ z
  h0 : 0 ≤ h
  u0 : 0 ≤ u
  buys : u + 2*B + 4*(c*h) ≤ z*B

variable {c z h u : Int}

def winnerRate (c z : Int) := 4*c+2+z

def Bound (M : World X A) (F g B : Nat) (c z h u : Int)
    (p : Option X) (t v : Trace X A) : Prop :=
  let r := rate M F g (winnerRate c z) z B u
  let f := basic M F g c h
  let a := held M g p
  net r v + 4*(c*min h a) + z*min (B:Int) (a + size M g t)
      ≤ 4*net f t + 4*(c*h) + F + u ∧
  peak r v + 4*(c*min h a) ≤ 4*peak f t + 4*(c*h) + 6*B + u

theorem winner_rate (c z a : Int) :
    winnerRate c z * a = 4*(c*a) + 2*a + z*a := by
  unfold winnerRate
  grind

theorem hit (v : Valid M F g) (b : Budget F B c z h u)
    (p x w l : X) (t r : Trace X A)
    (sides : (p = w ∧ x = l) ∨ (p = l ∧ x = w))
    (hw : M.time w ≤ F+B)
    (ih : Bound M F g B c z h u (some l) t r) :
    Bound M F g B c z h u (some p) (.pass x :: t)
      (.pay F :: .pay (2*M.time w) :: .batch (M.answers w) :: r) := by
  have wt : (M.time w : Int) ≤ F + mass M g w := by
    unfold mass value
    have := v.time w
    omega
  have he := mass_nn M g w
  have zl := Int.mul_nonneg b.z0 he
  have cm := Int.mul_le_mul_of_nonneg_left (show min h (mass M g w) ≤ mass M g w by omega) b.c0
  have left := Int.mul_le_mul_of_nonneg_left (show min h (mass M g p) ≤ h by omega) b.c0
  have move := Int.mul_le_mul_of_nonneg_left
    (show min (B:Int) (mass M g p + (mass M g x + size M g t)) ≤
      mass M g w + min (B:Int) (mass M g l + size M g t) by
      rcases sides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega) b.z0
  rw [Int.mul_add] at move
  have swap : c*min h (mass M g p) + c*min h (mass M g x) =
      c*min h (mass M g w) + c*min h (mass M g l) := by
    rcases sides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have nn := peak_pos (basic M F g c h) (.pass x :: t)
  have up := peak_use (basic M F g c h) (.pass x) t
  have un := b.u0
  have base := b.base
  simp only [Bound, held_some, net, rate, size_pass, basic, peak, winner_rate,
    Int.natCast_mul, show ((2:Nat):Int) = 2 from rfl, ← show mass M g w = value g (M.answers w) from rfl] at ih ⊢
  simp only [basic, rate, peak] at nn up
  constructor
  · omega
  · omega

theorem miss (v : Valid M F g) (b : Budget F B c z h u)
    (p x : X) (t r : Trace X A)
    (hp : F+B < M.time p) (hx : F+B < M.time x)
    (ih : Bound M F g B c z h u (some x) t r) :
    Bound M F g B c z h u (some p) (.pass x :: t)
      (.pay F :: .pay (2*(F+B)) :: .pass p :: r) := by
  have large (a : X) (ha : F+B < M.time a) : (B : Int) < mass M g a := by
    unfold mass value
    have := v.time a
    omega
  have lp := large p hp
  have lx := large x hx
  have st := size_nn M g t
  have first : min (B:Int) (mass M g p) = B := by omega
  have next : min (B:Int) (mass M g x + size M g t) = B := by omega
  have both : min (B:Int) (mass M g p + (mass M g x + size M g t)) = B := by omega
  have left := Int.mul_le_mul_of_nonneg_left (show min h (mass M g p) ≤ h by omega) b.c0
  have buys := b.buys
  have base := b.base
  have un := b.u0
  have nn := Int.mul_nonneg b.c0 b.h0
  simp only [Bound, held_some, net, rate, size_pass, basic, peak, first, next, both,
    Int.natCast_mul, show ((2:Nat):Int) = 2 from rfl, Int.natCast_add] at ih ⊢
  constructor <;> omega

/-- Scanning any stream, including one with an arbitrary pending handle.
    No order between the two cardinalities is used. -/
theorem mix_bound (v : Valid M F g) (b : Budget F B c z h u)
    (t : Trace X A) (p : Option X) :
    Bound M F g B c z h u p t (mix M F B t p) := by
  have nn := Int.mul_nonneg b.c0 b.h0
  have un := b.u0
  have base := b.base
  have zero : min h 0 = 0 := by have := b.h0; omega
  have zero' : min (B:Int) 0 = 0 := by omega
  have left := Int.mul_le_mul_of_nonneg_left (show min h (held M g p) ≤ h by omega) b.c0
  induction t generalizing p with
  | nil =>
    cases p with
    | none =>
      simp only [Bound, mix, held_nil, size_nil, peak, net, zero, Int.add_zero,
        zero', Int.mul_zero]
      omega
    | some x =>
      simp only [Bound, mix, held_some, size_nil, net, peak, rate, Int.add_zero] at *
      have zn := Int.mul_nonneg b.z0 (show 0 ≤ min (B:Int) (mass M g x) by
        have := mass_nn M g x; omega)
      omega
  | cons a t ih =>
    have lft (s : Option X) :=
      Int.mul_le_mul_of_nonneg_left (show min h (held M g s) ≤ h by omega) b.c0
    cases a with
    | pay n =>
      have prev := ih p (lft p)
      simp only [Bound, mix, net, peak, rate, basic, size_pay] at prev ⊢
      omega
    | batch a =>
      have prev := ih p (lft p)
      have av := val_nn g a
      have za := Int.mul_nonneg b.z0 av
      have change := Int.mul_le_mul_of_nonneg_left
        (show min (B:Int) (held M g p + (value g a + size M g t)) ≤
          value g a + min (B:Int) (held M g p + size M g t) by omega) b.z0
      rw [Int.mul_add] at change
      simp only [Bound, mix, net, peak, rate, basic, size_batch, winner_rate] at prev ⊢
      omega
    | pass x =>
      cases p with
      | none =>
        have prev := ih (some x) (lft _)
        simp only [Bound, mix, held_nil, held_some, net, peak, rate, basic, size_pass,
          zero, Int.mul_zero, Int.zero_add] at prev ⊢
        omega
      | some y =>
        simp only [mix]
        split <;> rename_i ord <;> split <;> rename_i lim
        · exact hit v b y x y x _ _ (.inl ⟨rfl,rfl⟩) lim (ih _ (lft _))
        · exact miss v b y x _ _ (by omega) (by omega) (ih _ (lft _))
        · exact hit v b y x x y _ _ (.inr ⟨rfl,rfl⟩) lim (ih _ (lft _))
        · exact miss v b y x _ _ (by omega) (by omega) (ih _ (lft _))

end Listing

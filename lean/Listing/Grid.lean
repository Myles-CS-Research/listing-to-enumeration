import Listing.Last
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

/-- q is implicit in the identities below. h, B are consecutive caps.
    a*B covers L copies of the previous full allowance c*h. -/
structure Frame (F B b L : Nat) (c h a : Int) : Prop where
  cg : 1 ≤ c
  fg : (F:Int) ≤ h
  hg : h ≤ B
  bg : 1 ≤ b
  lg : 1 ≤ L
  ca : c ≤ a
  cap : (B:Int) ≤ b*(c*h)
  total : a*B = L*(c*h)

def slack (b : Nat) (c h : Int) (m : Nat) := 15*(b*(c*h))*(m+1)

theorem slack_succ (b : Nat) (c h : Int) (m : Nat) :
    slack b c h (m+1) = slack b c h m + 15*(b*(c*h)) := by
  simp only [slack, Int.natCast_add, Int.natCast_one]; grind

variable {c h a : Int} {d L b : Nat}

theorem Frame.ranges (s : Frame F B b L c h a) :
    F ≤ B ∧ (F:Int) ≤ c*h ∧ c*h ≤ a*B ∧ (B:Int) ≤ a*B ∧ c*h ≤ b*(c*h) := by
  have hc := s.cg
  have hh := s.fg
  have hb := s.hg
  have hg := s.bg
  have hl := s.lg
  have ha := s.ca
  have ht := s.total
  have le := Int.mul_le_mul_of_nonneg_right hc (show 0 ≤ h by omega)
  rw [Int.one_mul] at le
  have mid := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ L by omega) (show 0 ≤ c*h by omega)
  have bb := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ b by omega) (show 0 ≤ c*h by omega)
  have last := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ (B:Int) by omega)
  rw [Int.one_mul] at mid last bb
  omega

theorem Frame.units (s : Frame F B b L c h a) (m : Nat) (hm : m+1 ≤ L) :
    0 ≤ allowance c h m ∧ allowance c h m ≤ 9*(a*B) := by
  obtain ⟨_,le,_,_,_⟩ := s.ranges
  have nn : 0 ≤ 9*(c*h) := by omega
  have eq : 9*(c*h)*L = 9*(a*B) := by rw [s.total]; grind
  rw [← eq]
  exact ⟨Int.mul_nonneg nn (by omega),
    Int.mul_le_mul_of_nonneg_left (show (m:Int)+1 ≤ L by omega) nn⟩

theorem Frame.afford (s : Frame F B b L c h a) (m : Nat) (hm : m+1 ≤ L) :
    Budget F B c (16*a) h (allowance c h m) ∧ Budget F B c (6*a) h 0 ∧
      allowance c h m + (6*a)*B ≤ (16*a)*B := by
  obtain ⟨base,le,mid,last,_⟩ := s.ranges
  obtain ⟨lo,hi⟩ := s.units m hm
  have hc := s.cg
  have hh := s.fg
  have ca := s.ca
  have r6 := Int.mul_assoc 6 a (B:Int)
  have r16 := Int.mul_assoc 16 a (B:Int)
  exact ⟨⟨base, by omega, by omega, by omega, lo, by omega⟩,
    ⟨base, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩

def outer (M : World X A) (F g B : Nat) (c a : Int) :=
  rate M F g (winnerRate c (16*a)) (16*a) B 0

theorem grid_bounds (valid : Valid M F g) (s : Frame F B b L c h a)
    (low : X → Plan X) (small : ∀ y, Guarantee M F g b c h d y (run M F (low y)))
    (m : Nat) (hm : m ≤ L) (x : X) :
    let t := run M F (rounds B low m x)
    Covers M x (m*d) t ∧
    net (outer M F g B c a) t ≤ allowance c h m - (16*a)*min (B:Int) (mass M g x) ∧
    peak (outer M F g B c a) t ≤ slack b c h m := by
  obtain ⟨base,le,mid,last,bb⟩ := s.ranges
  have hc := s.cg
  have hh := s.fg
  have ca := s.ca
  have cap := s.cap
  induction m generalizing x with
  | zero =>
    simp only [rounds, run, Nat.zero_mul]
    constructor
    · constructor
      · simp [content]
      · intro y hy
        simp only [List.mem_singleton, Event.pass.injEq] at hy
        simp [hy]
    · have zz := Int.mul_nonneg (show 0 ≤ 16*a by omega)
        (show 0 ≤ min (B:Int) (mass M g x) by have := mass_nn M g x; omega)
      simp only [outer, net, peak, rate, allowance, slack, Int.natCast_zero, Int.zero_add, Int.mul_one]
      omega
  | succ m ih =>
    rw [rounds, run_plug, run_collect]
    let k := fun y => run M F (rounds B low m y)
    let t := run M F (low x)
    let w := mix M F B t none
    have subok := (small x).toCovers.mix_ok F B
    have ih' := ih (show m ≤ L by omega)
    have nn : 0 ≤ slack b c h m := Int.mul_nonneg (by omega : 0 ≤ 15*(b*(c*h))) (by omega)
    obtain ⟨bu,bp,ck⟩ := s.afford m hm
    have fn := (charge_sub M F g (winnerRate c (16*a)) (16*a) B
      (allowance c h m) (slack b c h m) nn k
      (fun y => (ih' y).2.1) (fun y => (ih' y).2.2) w).1
    have pn := last_pass M F g B c (16*a) (6*a) (allowance c h m) (slack b c h m)
      nn (by omega) ck k (fun y => (ih' y).2.1) (fun y => (ih' y).2.2) w
        (cert valid B t none)
    have full := (mix_bound valid bu t none).1
    have cut := (mix_bound valid bp t none).2
    have sz : size M g t = mass M g x := by
      unfold size mass value
      rw [show (content M t).length = (M.answers x).length from (small x).perm.length_eq]
    have pp : peak (basic M F g c h) t ≤ b*(c*h) := by
      rw [show b*(c*h) = c*((b:Int)*h) by grind]; exact (small x).cut
    have ff : net (basic M F g c h) t ≤ c*h := (small x).full
    have zero : min h 0 = 0 := by omega
    simp only [held_nil, sz, zero, Int.mul_zero, Int.zero_add, Int.add_zero] at full cut
    constructor
    · rw [Nat.succ_mul, Nat.add_comm]
      exact subok.sub_ok F k (m*d) (fun y => (ih' y).1)
    · change net (outer M F g B c a) (sub F k w) ≤ _ ∧ peak (outer M F g B c a) (sub F k w) ≤ _
      rw [allowance_succ, slack_succ]
      unfold outer
      unfold w at fn pn ⊢
      omega

theorem grid_boost (valid : Valid M F g) (s : Frame F B b L c h a)
    (low : X → Plan X) (small : ∀ y, Guarantee M F g b c h d y (run M F (low y)))
    (x : X) : Guarantee M F g b (48*a) B (L*d) x (run M F (rounds B low L x)) := by
  obtain ⟨ok,fn,pn⟩ := grid_bounds valid s low small L (by omega) x
  obtain ⟨base,le,mid,last,_⟩ := s.ranges
  have hc := s.cg
  have ca := s.ca
  have wz : winnerRate c (16*a) ≤ 48*a := by unfold winnerRate; omega
  have z : 16*a ≤ 48*a := by omega
  obtain ⟨nm,pm⟩ := score_mono wz z (show 0 ≤ (B:Int) by omega) M F g
    (run M F (rounds B low L x))
  have nc := Int.mul_nonneg (show 0 ≤ 16*a by omega)
    (show 0 ≤ min (B:Int) (mass M g x) by have := mass_nn M g x; omega)
  have fa : allowance c h L = 9*(a*B)+9*(c*h) := by
    unfold allowance; rw [s.total]; grind
  have pa : slack b c h L = 15*(b*(a*B))+15*(b*(c*h)) := by
    unfold slack; rw [s.total]; grind
  have cmp := Int.mul_le_mul_of_nonneg_left mid (show (0:Int) ≤ b by omega)
  have pos := Int.mul_nonneg (show (0:Int) ≤ b by omega) (show (0:Int) ≤ a*B by omega)
  unfold outer at fn pn
  refine ⟨ok, ?_, ?_⟩
  · rw [Int.mul_assoc]; omega
  · rw [show 48*a*(b*(B:Int)) = 48*(b*(a*B)) by grind]; omega

end Listing

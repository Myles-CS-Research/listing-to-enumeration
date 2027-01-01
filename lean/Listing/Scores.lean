import Listing.Correct
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

/-- Signed excess of work over credit, and the largest prefix excess.
    The empty prefix has score zero. -/
def net {E : Type} (f : E → Int) : List E → Int
  | [] => 0
  | e :: t => f e + net f t

def peak {E : Type} (f : E → Int) : List E → Int
  | [] => 0
  | e :: t => max 0 (f e + peak f t)

section Generic
variable {E : Type} {f r : E → Int}

theorem peak_pos (f : E → Int) (t : List E) : 0 ≤ peak f t := by
  cases t <;> simp only [peak] <;> omega

theorem peak_use (f : E → Int) (e : E) (t : List E) :
    f e + peak f t ≤ peak f (e :: t) := by simp only [peak] <;> omega

theorem prefix_net (f : E → Int) (u v : List E) :
    net f u ≤ peak f (u ++ v) := by
  induction u with
  | nil => exact peak_pos f v
  | cons e u ih => simp only [net, List.cons_append, peak]; omega

theorem net_append (f : E → Int) (u v : List E) :
    net f (u ++ v) = net f u + net f v := by
  induction u <;> simp [*, net, Int.add_assoc]

theorem peak_append (f : E → Int) (u v : List E) :
    peak f (u ++ v) = max (peak f u) (net f u + peak f v) := by
  induction u with
  | nil => have := peak_pos f v; simp only [List.nil_append, net, peak]; omega
  | cons e u ih => simp only [List.cons_append, peak, ih, net]; omega

theorem mono_scores (le : ∀ e, f e ≤ r e) (t : List E) :
    net f t ≤ net r t ∧ peak f t ≤ peak r t := by
  induction t with
  | nil => simp [net, peak]
  | cons e t ih => have := le e; simp only [net, peak]; omega
end Generic

def value (g : Nat) (a : List A) : Int := ↑(g * a.length)
def mass (M : World X A) (g : Nat) (x : X) := value g (M.answers x)
def held (M : World X A) (g : Nat) (p : Option X) := value g (saved M p)
def size (M : World X A) (g : Nat) (t : Trace X A) := value g (content M t)

@[simp] theorem value_nil (g : Nat) : value g ([] : List A) = 0 := by simp [value]
@[simp] theorem value_cat (g : Nat) (a b : List A) :
    value g (a ++ b) = value g a + value g b := by
  simp [value, Nat.mul_add]
@[simp] theorem held_nil (M : World X A) (g : Nat) : held M g none = 0 := by
  simp [held, saved]
@[simp] theorem held_some (M : World X A) (g : Nat) (x : X) :
    held M g (some x) = mass M g x := rfl
@[simp] theorem size_nil (M : World X A) (g : Nat) : size M g [] = 0 := by
  simp [size, content]
@[simp] theorem size_pay (M : World X A) (g n : Nat) (t : Trace X A) :
    size M g (.pay n :: t) = size M g t := rfl
@[simp] theorem size_batch (M : World X A) (g : Nat) (a : List A) (t : Trace X A) :
    size M g (.batch a :: t) = value g a + size M g t := by simp [size, content]
@[simp] theorem size_pass (M : World X A) (g : Nat) (x : X) (t : Trace X A) :
    size M g (.pass x :: t) = mass M g x + size M g t := by simp [size, content, mass]
theorem val_nn (g : Nat) (a : List A) : 0 ≤ value g a := by unfold value; omega
theorem mass_nn (M : World X A) (g : Nat) (x : X) : 0 ≤ mass M g x := val_nn _ _
theorem size_nn (M : World X A) (g : Nat) (t : Trace X A) : 0 ≤ size M g t := val_nn _ _

def rate (M : World X A) (F g : Nat) (c z h u : Int) : Event X A → Int
  | .pay n => n
  | .batch a => -(c * value g a)
  | .pass x => F + u - z * min h (mass M g x)

def basic (M : World X A) (F g : Nat) (c h : Int) := rate M F g c c h 0

theorem score_mono {c z r h : Int} (hc : c ≤ r) (hz : z ≤ r) (hh : 0 ≤ h)
    (M : World X A) (F g : Nat) (t : Trace X A) :
    net (basic M F g r h) t ≤ net (rate M F g c z h 0) t ∧
    peak (basic M F g r h) t ≤ peak (rate M F g c z h 0) t := by
  apply mono_scores
  intro e
  cases e with
  | pay => exact Int.le_refl _
  | batch a =>
    have := Int.mul_le_mul_of_nonneg_right hc (val_nn g a)
    simp only [basic, rate]
    omega
  | pass x =>
    have := Int.mul_le_mul_of_nonneg_right hz (show 0 ≤ min h (mass M g x) by
      have := mass_nn M g x; omega)
    simp only [basic, rate]
    omega

/-- Replacing each pass by a continuation costs one F-tick. A full
    continuation uses its net bound. At most one needs its peak bound. -/
theorem charge_sub (M : World X A) (F g : Nat) (c z H u V : Int)
    (hv : 0 ≤ V) (k : X → Trace X A)
    (hn : ∀ x, net (rate M F g c z H 0) (k x) ≤ u - z * min H (mass M g x))
    (hp : ∀ x, peak (rate M F g c z H 0) (k x) ≤ V)
    (t : Trace X A) :
    net (rate M F g c z H 0) (sub F k t) ≤ net (rate M F g c z H u) t ∧
    peak (rate M F g c z H 0) (sub F k t) ≤ peak (rate M F g c z H u) t + V + F := by
  induction t with
  | nil => simp only [sub, peak, net]; omega
  | cons a t ih =>
    cases a with
    | pay | batch =>
      simp only [sub, peak, net, rate]; omega
    | pass x =>
      have hh := hn x
      have pp := hp x
      simp only [sub, peak, net, rate, net_append, peak_append]
      omega

end Listing

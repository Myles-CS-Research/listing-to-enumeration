import Listing.Streams
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Listing
variable {X A : Type} {M : World X A} {F g B : Nat}

def content (M : World X A) : Trace X A → List A
  | [] => []
  | .pay _ :: t => content M t
  | .batch a :: t => a ++ content M t
  | .pass x :: t => M.answers x ++ content M t

def saved (M : World X A) : Option X → List A
  | none => []
  | some x => M.answers x

theorem content_cat (M : World X A) (t v : Trace X A) :
    content M (t ++ v) = content M t ++ content M v := by
  induction t with
  | nil => simp [content]
  | cons e t ih => cases e <;> simp [content, ih, List.append_assoc]

theorem content_mix (M : World X A) (F B : Nat) (t : Trace X A) (p : Option X) :
    (content M (mix M F B t p)).Perm (saved M p ++ content M t) := by
  induction t generalizing p with
  | nil => cases p <;> simp [mix, saved, content]
  | cons e t ih =>
    cases e with
    | pay => simpa [mix, content] using ih p
    | batch a =>
      simp only [mix, content]
      exact ((ih p).append_left a).trans (List.perm_append_comm_assoc _ _ _)
    | pass x =>
      cases p with
      | none => simpa [mix, saved, content] using ih (some x)
      | some y =>
        have hx := ih (some x)
        have hy := ih (some y)
        simp only [saved] at hx hy
        simp only [mix, saved, content]
        split <;> split <;> simp only [content]
        · exact hx.append_left _
        · exact hx.append_left _
        · exact (hy.append_left _).trans (List.perm_append_comm_assoc _ _ _)
        · exact hx.append_left _

theorem origin (M : World X A) (F B : Nat) (t : Trace X A) (p : Option X)
    (y : X) (hy : Event.pass y ∈ mix M F B t p) :
    p = some y ∨ Event.pass y ∈ t := by
  induction t generalizing p with
  | nil => cases p <;> simp_all [mix]
  | cons e t ih =>
    cases e with
    | pay | batch =>
      simp only [mix, List.mem_cons] at hy
      simp only [List.mem_cons]
      grind
    | pass x =>
      cases p <;> simp only [mix] at hy
      · simp only [List.mem_cons] at *
        grind
      · split at hy <;> split at hy <;> simp only [List.mem_cons] at * <;> grind

structure Covers (M : World X A) (x : X) (d : Nat) (t : Trace X A) : Prop where
  perm : (content M t).Perm (M.answers x)
  deep : ∀ y, Event.pass y ∈ t → M.depth y + d ≤ M.depth x

theorem Covers.mix_ok {x : X} {d : Nat} {t : Trace X A} (ok : Covers M x d t)
    (F B : Nat) : Covers M x d (mix M F B t none) := by
  constructor
  · simpa [saved] using (content_mix M F B t none).trans (by simpa [saved] using ok.perm :
      (saved M none ++ content M t).Perm (M.answers x))
  · intro y hy
    exact ok.deep y ((origin M F B t none y hy).resolve_left (by simp))

theorem sub_facts (M : World X A) (F : Nat) (k : X → Trace X A) (e : Nat)
    (ok : ∀ x, Covers M x e (k x)) (t : Trace X A) :
    (content M (sub F k t)).Perm (content M t) ∧
    ∀ z, Event.pass z ∈ sub F k t →
      ∃ y, Event.pass y ∈ t ∧ M.depth z + e ≤ M.depth y := by
  induction t with
  | nil => simp [sub, content]
  | cons a t ih =>
    rcases ih with ⟨ip, idp⟩
    constructor
    · cases a with
      | pay => exact ip
      | batch => exact ip.append_left _
      | pass x =>
        simp only [sub, content, content_cat]
        exact (ok x).perm.append ip
    · intro z hz
      cases a with
      | pay | batch =>
        simp only [sub, List.mem_cons] at hz
        obtain ⟨y, hy, le⟩ := idp z (hz.resolve_left (by simp))
        exact ⟨y, List.mem_cons_of_mem _ hy, le⟩
      | pass x =>
        simp only [sub, List.mem_cons, List.mem_append] at hz
        rcases hz with bad | h | h
        · contradiction
        · exact ⟨x, by simp, (ok x).deep z h⟩
        · obtain ⟨y, hy, le⟩ := idp z h
          exact ⟨y, List.mem_cons_of_mem _ hy, le⟩

theorem Covers.sub_ok {x : X} {d : Nat} {t : Trace X A} (h : Covers M x d t)
    (F : Nat) (k : X → Trace X A) (e : Nat) (ok : ∀ z, Covers M z e (k z)) :
    Covers M x (d+e) (sub F k t) := by
  obtain ⟨hp, hd⟩ := sub_facts M F k e ok t
  refine ⟨hp.trans h.perm, ?_⟩
  intro z hz
  obtain ⟨y, hy, le⟩ := hd z hz
  have := h.deep y hy
  omega

end Listing

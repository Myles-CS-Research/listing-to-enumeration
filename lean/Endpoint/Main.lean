import Endpoint.Control
import Endpoint.Clock
import Endpoint.Bridge
/- SPDX-License-Identifier: MIT -/
set_option autoImplicit false
namespace Endpoint

theorem scheduled {X A : Type} {M : World X A} {F g : Nat} (v : Valid M F g)
    (x : X) (d S : Nat) (h : M.depth x ≤ d)
    (room : 72 * (d*F) + 48 * F ≤ S) :
    Meets M x F S (256*g) (policy X d F g x) := by
  let t := run M F (policy X d F g x)
  have ok : Block F g d 1 t (M.answers x) := blocks v d 1 x (by decide) h
  have pref (u z : Trace X A) (e : t = u ++ z) :
      work F u ≤ S + 256*g*(printed u).length := by
    have := ok.peak u z e
    simp only [debt, value, startPeak, Nat.one_mul] at this
    rw [Nat.mul_assoc 256]
    omega
  exact ⟨ok.closed, ok.perm, ok.perm.nodup_iff.mpr (v.unique x),
    pref, slots _ _ _ t pref, pref t [] (by simp)⟩

theorem joint {X A : Type} {M : World X A} {F g : Nat} (v : Valid M F g)
    (x : X) (d : Nat) (h : M.depth x ≤ d) :
    Meets M x F (256*(d+1)*F) (256*g) (policy X d F g x) := by
  apply scheduled v x d _ h
  rw [Nat.mul_assoc 256, Nat.add_one_mul d F]
  omega

theorem acceptedUniform : Uniform := by
  refine ⟨256, by decide, policy, ?_⟩
  intro d F g X A M v x h
  exact joint v x d h

/-- Main check against the frozen statement for bit-string instances. -/
theorem accepted : Claim := by
  refine ⟨256, by decide, policy, ?_⟩
  intro I S r
  exact ⟨by simp [Source.world, Source.initial], S.lifted r, S.cost,
    joint (S.lifted r) (S.initial r) (S.d r) (Nat.le_refl _)⟩

#print axioms accepted
#print axioms acceptedUniform
#print axioms scheduled
#print axioms Source.lifted
#print axioms slots
#print axioms enter
#print axioms fork
#print axioms winner
#print axioms segments
#print axioms blocks
#print axioms control
#print axioms scales
#print axioms upgrade
#print axioms rounds
#print axioms race_rounds
#print axioms realize

end Endpoint

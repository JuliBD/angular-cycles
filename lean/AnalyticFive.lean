import Direct
import Contacts

open Real Finset InnerProductGeometry
noncomputable section
namespace Direct
open Sweep
variable {v : I → V}

/-- Five separated points in the plane have moment at least 17/5 about any origin. -/
theorem fiveMoment (hv : Apart v) : 17/5 ≤ ∑ i, ‖v i‖ ^2 := by
 by_contra! h
 obtain ⟨u,hu,opt,bad⟩ := minimum hv (by change (∑ i, ‖v i‖ ^2) < 3.4; linarith)
 exact impossible hu bad (degree hu opt bad)

/-- All of the packing inputs used in the radius proof. -/
theorem packing (hv : Apart v) : Packing (rad v) := by
 intro F
 by_cases h : F.card = 5
 · rw [if_pos h]
   rw [eq_univ_of_card F (by simpa [I] using h)]
   unfold rad
   linarith only [fiveMoment hv]
 · rw [if_neg h]
   exact smallMom hv F h

/-- The strict, angle-dependent pentagon bounds. The plane is translated so that
the viewing point is zero, distances are normalized by the minimum separation,
and φ is the supplement of the prescribed angle. -/
theorem analyticFive {φ : ℝ} (hp : 0 < φ) (hu : φ ≤ π/2)
    (hv : Apart v) (ha : View φ v) :
    178/25+4*cos φ < ∑ i, Budget.cost v i ^2 ∧
    3+4*K (cos φ) < ∑ i, Budget.cost v i := by
 obtain ⟨e,p⟩ := pentagon hp hu hv ha (packing hv)
 exact ⟨by linarith,p⟩
end Direct

namespace Sweep
theorem five {φ : ℝ} {v : Fin 5 → V} (hp : 0 < φ) (hu : φ ≤ π/2)
    (hv : Apart v) (ha : View φ v) : Bound (cos φ) (Budget.cost v) := by
 have hs := Real.cos_nonneg_of_mem_Icc (show φ ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hu⟩)
 have hl := limit5 hu ha
 obtain ⟨e,p⟩ := Direct.analyticFive hp hu hv ha
 have hq : 4*cos φ^2-2 ≤ 1 := by nlinarith
 unfold Bound
 rw [(small hs hq).1,(small hs hq).2]
 push_cast
 constructor <;> linarith
end Sweep
#print axioms Direct.fiveMoment
#print axioms Direct.analyticFive
#print axioms Sweep.five

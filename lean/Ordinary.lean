import Radii
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
variable {m : ℝ} {r : I → ℝ}
lemma ordinary (d : Base r m) (hm : 0.2 ≤ m)
    (hu : φ ≤ π/2) (hs : 0 < cos φ) (hp : 0 < φ)
    (hw : ∀ i, cos φ < w v i) :
    3.56+2*cos φ < M r + W r (w v) := by
 have b : 0.16 ≤ m*(1-m) := by
   nlinarith [d.hi]
 have H := mul_lt_mul_of_pos_left d.full hs
 by_cases h : φ < π/3
 · have g := cos_lt_cos_of_nonneg_of_le_pi hp.le (by linarith [pi_pos]) h
   rw [cos_pi_div_three] at g
   have e : cos φ*A r ≤ W r (w v) := by
     unfold A W
     rw [mul_sum]
     apply sum_le_sum
     intro i _
     rw [mul_comm (cos φ)]
     exact mul_le_mul_of_nonneg_left (hw i).le (by linarith [d.edge i])
   linarith only [e,H,g,d.moment]
 have e : 0.16*((∑ i, w v i)-5*cos φ) ≤ W r (w v)-cos φ*A r := by
   have hh := sum_le_sum (s:=univ) (fun i _ =>
     mul_le_mul_of_nonneg_right (b.trans (d.edge i)) (sub_nonneg.mpr (hw i).le))
   simp only [mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,card_univ,
     Fintype.card_fin,nsmul_eq_mul] at hh
   unfold W A
   unfold I at hh
   norm_num only [Nat.cast_ofNat] at hh
   linarith only [hh]
 have g := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/3) (by linarith [pi_pos]) (le_of_not_gt h)
 rw [cos_pi_div_three] at g
 linarith only [H,e,oddCost hu (le_of_not_gt h) hw,d.moment,
   mul_nonneg hs.le (sub_nonneg.mpr g),hs]
end Direct

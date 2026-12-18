import Radii
import Cancel
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma tiny {r a u : I → ℝ} {m : ℝ} (d : Base r m) (hm : r 0 = m) (h : m < 0.2)
    (hs : 0 ≤ s) (hw : ∀ i, s < u i)
    (he : ∀ i, u i = -cos (a i-a (N i)))
    (sep : ∀ i j, i ≠ j → 1 ≤ r i^2+r j^2-2*r i*r j*cos (a i-a j)) :
    3.56+2*s < M r + W r u := by
 by_contra! hbad
 let T := W r u-s*A r
 let D := 0.16-0.56*s
 let z := fun i => r i*r (N i)*(u i-s)
 have eq : T = ∑ i, z i := by
   simp only [T,W,A,z,mul_sub,sum_sub_distrib,← sum_mul,mul_comm s]
 have zn : ∀ i, 0 < z i := by
   intro i
   exact mul_pos (mul_pos (d.lo.trans_le (d.all i)) (d.lo.trans_le (d.all _))) (sub_pos.mpr (hw i))
 have tp : 0 < T := by rw [eq]; exact sum_pos (fun i _ => zn i) univ_nonempty
 have slack : M r-3.4+T ≤ D := by
   unfold T D
   linarith only [hbad,mul_le_mul_of_nonneg_left (d.more hm h).le hs]
 have tl : T ≤ D := by linarith only [slack,d.moment]
 have dl := tp.trans_le tl
 have mm : M r ≤ 3.56 := by unfold D at slack;linarith
 have low : ∀ i : I, i ≠ 0 → 0.8 ≤ r i := fun i hi => by linarith only [h,d.rest i hi]
 have high : ∀ i : I, i ≠ 0 → r i ≤ 1.3 := by
   have q (i : I) (hi : i ≠ 0) : 0.64 ≤ r i^2 := by nlinarith only [low i hi]
   unfold M at mm
   simp [I,Fin.sum_univ_succ] at mm
   intro i hi
   fin_cases i
   · exact (hi rfl).elim
   all_goals
     norm_num
     nlinarith! only [mm,sq_nonneg (r 0),q 1 (by decide),q 2 (by decide),q 3 (by decide),q 4 (by decide)]
 have v : ∀ i : I, i ≠ 0 → N i ≠ 0 → 0.64*(u i-s) ≤ z i := by
   intro i hi hj
   apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hw i).le)
   nlinarith only [low i hi,low _ hj,mul_nonneg (sub_nonneg.mpr (low i hi)) (sub_nonneg.mpr (low _ hj))]
 have top : ∀ i : I, i ≠ 0 → N i ≠ 0 → u i ≤ 2/7 := by
   intro i hi hj
   have zz : z i ≤ T := by rw [eq];exact single_le_sum (f:=z) (fun j _ => (zn j).le) (mem_univ i)
   unfold D at tl
   linarith only [v i hi hj,zz,tl,tp]
 have pair (i j k : I) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : N i = j) (hjk : N j = k) (hik : i ≠ k) :
     -(1.05*(u i+u j)) ≤ cos (a i-a 0)+cos (a k-a 0) := by
   subst j k
   exact project _ _ _ _ _ _ (he i) (he _) (hs.trans (hw i).le) (hs.trans (hw _).le)
     (top i hi hj) (top _ hj hk) (outside (low _ hi) (low _ hk) (high _ hi) (high _ hk) (sep _ _ hik))
 have tri : 0.64*(u 1+2*u 2+u 3-4*s) ≤ 2*T := by
   have zz := eq
   simp [I,Fin.sum_univ_succ] at zz
   linarith only [zz,zn 0,zn 4,zn 1,zn 3,v 1 (by decide) (by decide),v 2 (by decide) (by decide),v 3 (by decide) (by decide)]
 let C := ∑ i ∈ ({1,2,3,4} : Finset I), cos (a i-a 0)
 let B := 1.05*(4*s+2*T*25/16)
 have c : -B ≤ C := by
   simp [C,B]
   linarith! only [tri,pair 1 2 3 (by decide) (by decide) (by decide) rfl rfl (by decide),
     pair 2 3 4 (by decide) (by decide) (by decide) rfl rfl (by decide)]
 let L := 2*m*√(1-m^2)
 have ml := d.lo
 have ll : 0 ≤ L := by unfold L; positivity
 have lu : L ≤ 0.4 := by
   have j : √(1-m^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
   unfold L
   nlinarith
 have mlower : 4-3*m^2+L*C ≤ M r := by
   have rr (i : I) (hi : i ≠ 0) : 1-m^2+L*cos (a i-a 0) ≤ r i^2 := by
     have f := sep i 0 hi
     rw [hm] at f
     exact nearRad (low _ hi) ml h (neg_one_le_cos _) (cos_le_one _) f
   simp [M,I,Fin.sum_univ_succ,C,hm]
   linarith only [rr 1 (by decide),rr 2 (by decide),rr 3 (by decide),rr 4 (by decide)]
 have bb : 0 ≤ B := by unfold B; positivity
 have fin : 3.88-0.4*B ≤ M r := by
   linarith only [mlower,mul_le_mul_of_nonneg_left c ll,mul_le_mul_of_nonneg_right lu bb,
      mul_self_le_mul_self ml.le h.le]
 unfold B at fin
 unfold D at slack
 linarith only [tp,fin,slack,hs,d.moment]
end Direct

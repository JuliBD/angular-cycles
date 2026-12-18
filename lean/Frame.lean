import FourPack
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
def X (u v : V) := ⟪u,v⟫
def Y (u v : V) := u 0*v 1-u 1*v 0
lemma frame (u : V) (hu : ‖u‖=1) (v : V) : ‖v‖^2 = X u v ^2 + Y u v ^2 := by
 have b := norm2 u
 rw [hu] at b
 rw [norm2]
 unfold X Y
 rw [EuclideanSpace.inner_eq_star_dotProduct]
 simp [dotProduct,Fin.sum_univ_two]
 linarith only [congrArg (fun z : ℝ => z*((v 0)^2+(v 1)^2)) b]
lemma diff (u : V) (hu : ‖u‖=1) (a b : V) :
    dist a b ^2 = (X u a-X u b)^2+(Y u a-Y u b)^2 := by
 rw [dist_eq_norm,frame u hu]
 simp only [X,Y,inner_sub_right,PiLp.sub_apply]
 ring

lemma annulus (hv : Apart v) (cen : ∑ i, v i = 0) (bad : M (rad v) < 3.4) (i : I) :
    0.12 < ‖v i‖^2 ∧ ‖v i‖^2 < 1.12 := by
 let F := univ.erase i
 have card : F.card = 4 := by simp [F,I]
 have ev : ∑ j ∈ F, v j = -v i := eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ (mem_univ i)).trans cen)
 have add : (∑ j ∈ F, ‖v j‖^2)+‖v i‖^2 = M (rad v) := sum_erase_add _ (fun j => ‖v j‖^2) (mem_univ i)
 have q (z : V) : (∑ j ∈ F, ‖v j-z‖^2) =
     (∑ j ∈ F, ‖v j‖^2)+4*‖z‖^2+2*⟪v i,z⟫ := by
   simp only [Budget.dotD,sum_sub_distrib,sum_add_distrib,sum_const,card,nsmul_eq_mul,
     ← mul_sum,← sum_inner,ev,inner_neg_left]
   push_cast;ring
 constructor
 · have g := sum_le_sum (s:=F) (fun j hj => sep2 hv (mem_erase.mp hj).1)
   simp only [sum_const,card,nsmul_eq_mul,dist_eq_norm,q,real_inner_self_eq_norm_sq] at g
   push_cast at g
   linarith
 · let w := fun j => v j-(-1/4:ℝ) • v i
   have h := smallMom (v:=w) (by intro j k hjk;simpa [dist_eq_norm,w] using hv j k hjk)
       F (by omega)
   rw [if_pos card] at h
   unfold w at h
   rw [q,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs] at h
   norm_num at h
   linarith

lemma strip {x y a : ℝ} (ha : 0.34 ≤ a) (ha' : a ≤ 0.66)
    (h : x^2+y^2 ≤ 1.12) (l : 1 ≤ (x-a)^2+y^2) : x ≤ 0.43 := by
 by_contra! hh
 linarith only [l,h,mul_lt_mul_of_pos_left hh (show 0 < a by linarith),
   mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha'),ha']
lemma narrow {x y a : ℝ} (ha : 0.34 ≤ a) (ha' : a ≤ 0.66)
    (h : x^2+y^2 ≤ 1.12) (l : 1 ≤ (x-a)^2+y^2) (r : 1 ≤ (x-(a-1))^2+y^2) :
    |x| ≤ 0.43 ∧ 0.75 ≤ |y| ∧ |y| ≤ 1.06 := by
 have b : |x| ≤ 0.43 := abs_le.mpr ⟨neg_le.mp (strip (x:=-x) (y:=y) (a:=1-a)
    (by linarith) (by linarith) (by linarith) (by linarith)),strip ha ha' h l⟩
 have g : 0.75 ≤ x^2+y^2 := by
   linarith only [mul_nonneg (show 0 ≤ 1-a by linarith) (sub_nonneg.mpr l),
    mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr r),sq_nonneg (a-0.5)]
 have k := mul_self_le_mul_self (abs_nonneg _) b
 rw [← sq,sq_abs] at k
 exact ⟨b,by nlinarith [sq_abs y,abs_nonneg y],by nlinarith [sq_abs y,sq_nonneg x]⟩
end Direct

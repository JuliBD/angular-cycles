import Frame
import Optimum
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma signs (x y z : ℝ) : 0 ≤ x*y ∨ 0 ≤ x*z ∨ 0 ≤ y*z := by
 rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b <;> rcases le_total 0 z with c|c <;>
   first | exact Or.inl (mul_nonneg a b) | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos a b)
         | exact Or.inr (Or.inl (mul_nonneg a c)) | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos a c))
         | exact Or.inr (Or.inr (mul_nonneg b c)) | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos b c))
lemma same {x y u w : ℝ}
    (a : |x| ≤ 0.43 ∧ 0.75 ≤ |y| ∧ |y| ≤ 1.06)
    (b : |u| ≤ 0.43 ∧ 0.75 ≤ |w| ∧ |w| ≤ 1.06)
    (h : 0 ≤ y*w) (d : 1 ≤ (x-u)^2+(y-w)^2) : False := by
 have l : (x-u)^2 ≤ 0.86^2 := by
   rw [← sq_abs]
   exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub x u,a.1,b.1]) _
 have k : (|y|-|w|)^2 ≤ 0.31^2 := by
   rw [← sq_abs]
   exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [a.2.1,b.2.2],by linarith [b.2.1,a.2.2]⟩) _
 linarith only [d,l,k,sq_abs y,sq_abs w,show |y| * |w|=y*w by rw [← abs_mul,abs_of_nonneg h]]

def Two (v : I → V) := ∀ i j : I, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ dist (v i) (v k) = 1

lemma degree (hv : Apart v) (opt : best v) (bad : M (rad v) < 3.4) : Two v := by
 have an := annulus hv (centered hv opt) bad
 intro i j ij
 by_contra! h
 have onlyJ : ∀ k, i ≠ k → dist (v i) (v k) = 1 → k = j := by
   intro k ik e
   exact by_contra fun kj => h k ik.symm kj e
 have c : dist (v i) (v j) = 1 := by
   by_contra hc
   have a := direction hv opt i (-v i) (by
     intro k ik he; rw [onlyJ k ik he] at he;exact (hc he).elim)
   rw [inner_neg_right,real_inner_self_eq_norm_sq] at a
   linarith [(an i).1]
 let u := v i-v j
 have un : ‖u‖=1 := by rw [← dist_eq_norm]; exact c
 let a := ⟪v i,u⟫
 have dir := direction hv opt i (a • u-v i) (by
   intro k ik he
   rw [onlyJ k ik he]
   change 0 ≤ ⟪u,a • u-v i⟫
   rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,un,real_inner_comm (v i)]
   unfold a;linarith)
 rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at dir
 have e : v i = a • u := by
   apply sub_eq_zero.mp
   apply norm_eq_zero.mp
   have z := Budget.dotD (v i) (a • u)
   rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,un,real_inner_smul_right] at z
   change 0 ≤ a*a-‖v i‖^2 at dir
   change ‖v i-a • u‖^2 = ‖v i‖^2+a^2*1^2-2*(a*a) at z
   nlinarith [norm_nonneg (v i-a • u)]
 have f : v j = (a-1) • u := by rw [sub_smul,one_smul,← e];unfold u;abel
 have ai := an i
 have aj := an j
 rw [e,norm_smul,un,mul_one,Real.norm_eq_abs,sq_abs] at ai
 rw [f,norm_smul,un,mul_one,Real.norm_eq_abs,sq_abs] at aj
 have al : 0.34 ≤ a := by
   by_contra! hh
   have : -0.1 ≤ a := by nlinarith
   nlinarith
 have ah : a ≤ 0.66 := by
   by_contra! hh
   have : a ≤ 1.1 := by nlinarith
   nlinarith
 let F := (univ.erase i).erase j
 have card : F.card = 3 := by simp [F,card_erase_of_mem,ij.symm,I]
 have bound (k : I) (hk : k ∈ F) : |X u (v k)| ≤ 0.43 ∧ 0.75 ≤ |Y u (v k)| ∧ |Y u (v k)| ≤ 1.06 := by
   simp only [F,mem_erase] at hk
   have l := sep2 hv hk.2.1
   have r := sep2 hv hk.1
   have xx (b : ℝ) : X u (b • u) = b := by simp [X,real_inner_smul_right,un]
   have yy (b : ℝ) : Y u (b • u) = 0 := by simp [Y];ring
   rw [e,diff u un,xx,yy,sub_zero] at l
   rw [f,diff u un,xx,yy,sub_zero] at r
   exact narrow al ah (by rw [← frame u un];exact (an k).2.le) l r
 obtain ⟨x,y,z,xy,xz,yz,he⟩ := card_eq_three.mp card
 have bx := bound x (by rw [he];simp)
 have by' := bound y (by rw [he];simp)
 have bz := bound z (by rw [he];simp)
 rcases signs (Y u (v x)) (Y u (v y)) (Y u (v z)) with t|t|t
 · exact same bx by' t (by rw [← diff u un];exact sep2 hv xy)
 · exact same bx bz t (by rw [← diff u un];exact sep2 hv xz)
 · exact same by' bz t (by rw [← diff u un];exact sep2 hv yz)
end Direct

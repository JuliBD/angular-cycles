import Radii
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma lengths {f : I → ℝ} (unit : ∀ i, 1 ≤ f i) (hs : 0 ≤ s) (hu : s ≤ 1)
    (eng : 7.12+4*s < ∑ i, f i^2)
    (path : ∀ i, 4.4+2.6*s < (∑ j, f j^2)-f i^2) :
    3+4*K s < ∑ i, f i := by
 by_contra! h
 let x := 2*K s
 let y := √(1.4+2.6*s)
 have ex : x^2 = 2+2*s := by unfold x; rw [mul_pow,ksq hs];ring
 have ey : y^2 = 1.4+2.6*s := Real.sq_sqrt (by positivity)
 have hx : 1.41 ≤ x := by have : 0 ≤ x := by unfold x K; positivity
                          nlinarith
 have hy : 1.18 ≤ y := by have : 0 ≤ y := by unfold y; positivity
                          nlinarith
 have hxy : y ≤ x := by nlinarith
 have gap : x-y ≤ 0.24 := by
   by_contra! he
   linarith only [mul_lt_mul_of_pos_right he (show 0 < x+y by linarith),ex,ey,hx,hy,hs]
 have total : (∑ i, f i) ≤ 3+2*x := by unfold x;linarith
 obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
 let F := univ.erase i
 have card : F.card = 4 := by simp [F,I]
 have add : (∑ j ∈ F, f j)+f i = ∑ j, f j := sum_erase_add _ _ (mem_univ i)
 have add2 : (∑ j ∈ F, f j^2)+f i^2 = ∑ j, f j^2 :=
   sum_erase_add _ (fun j => f j^2) (mem_univ i)
 have p := Budget.total_excess F f unit (4.4+2.6*s) (by linarith only [add2,path i])
 rw [card] at p
 simp only [Nat.cast_ofNat] at p
 rw [show 4.4+2.6*s-4+1=1.4+2.6*s by ring] at p
 have cap : f i ≤ 2*x-y := by unfold y;linarith only [total,add,p]
 rcases le_total (f i) x with l|l
 · have b := sum_le_sum (s:=univ) (fun j _ =>
      mul_nonneg (sub_nonneg.mpr (unit j)) (sub_nonneg.mpr ((hi j (mem_univ j)).trans l)))
   have q : ∀ j, (f j-1)*(x-f j) = (x+1)*f j-f j^2-x := fun j => by ring
   simp only [q,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
   norm_num only [I,Nat.cast_ofNat] at b
   linarith only [b,eng,ex,mul_le_mul_of_nonneg_left total (show 0 ≤ x+1 by linarith)]
 · have g := Budget.total_excess F f unit (7.12+4*s-f i^2) (by linarith only [add2,eng])
   rw [card] at g
   simp only [Nat.cast_ofNat] at g
   have e : 7.12+4*s-f i^2-4+1 < (2*x-f i)^2 := by
     have hh : √(7.12+4*s-f i^2-4+1) < 2*x-f i := by linarith only [g,total,add]
     exact (Real.sqrt_lt' (by linarith)).mp hh
   linarith only [e,ex,mul_self_le_mul_self (sub_nonneg.mpr l)
     (show f i-x ≤ 0.24 by linarith)]
end Direct

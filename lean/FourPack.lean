import Radii
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma crossBound {a b c d X : ℝ} (h : a+b+c+d=0) (hx : 1 ≤ X) :
    4*a*b*(X-1) ≤ (a^2+b^2+c^2+d^2)*(X-1) := by
 have l : 4*a*b ≤ a^2+b^2+c^2+d^2 := by
   linarith only [sq_nonneg (a-b),sq_nonneg (c-d),congrArg (fun z : ℝ => z*(a+b-c-d)) h]
 exact mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hx)

lemma four (A B C D : V)
    (hAB : 1 ≤ dist A B ^2)
    (hAC : 1 ≤ dist A C ^2)
    (hAD : 1 ≤ dist A D ^2)
    (hBC : 1 ≤ dist B C ^2)
    (hBD : 1 ≤ dist B D ^2)
    (hCD : 1 ≤ dist C D ^2)
    : 8 ≤ dist A B ^2+dist A C ^2+dist A D ^2+dist B C ^2+dist B D ^2+dist C D ^2 := by
 let f : Fin 3 → V := ![A-D,B-D,C-D]
 have hn : ¬ LinearIndependent ℝ f := by
   intro hh
   have hh' := hh.fintype_card_le_finrank
   norm_num [V,Sweep.V,Budget.V] at hh'
 obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
 let a := g 0
 let b := g 1
 let c := g 2
 let d := -(a+b+c)
 have h : a+b+c+d=0 := by unfold d;ring
 have pos : 0 < a^2+b^2+c^2+d^2 := by
   have nz : 0 < (g i)^2 := sq_pos_of_ne_zero hi
   fin_cases i <;> dsimp only [a,b,c] <;> linarith! only [nz,sq_nonneg (g 0),sq_nonneg (g 1),sq_nonneg (g 2),sq_nonneg d]
 have rel : a • A+b • B+c • C+d • D = 0 := by
   simp [f,Fin.sum_univ_succ,smul_sub] at hg
   unfold a b c d
   simp only [a,b,c,neg_smul,add_smul]
   convert hg using 1
   abel
 apply le_of_mul_le_mul_left _ pos
 have eA := congrArg (fun z : V => ⟪z,A⟫) rel
 simp only [inner_add_left,real_inner_smul_left,inner_zero_left,real_inner_self_eq_norm_sq,real_inner_comm A B,real_inner_comm A C,real_inner_comm A D] at eA
 have tA := congrArg (fun x : ℝ => x*a) eA
 have uA := congrArg (fun x : ℝ => x*a*‖A‖^2) h
 have eB := congrArg (fun z : V => ⟪z,B⟫) rel
 simp only [inner_add_left,real_inner_smul_left,inner_zero_left,real_inner_self_eq_norm_sq,real_inner_comm B C,real_inner_comm B D] at eB
 have tB := congrArg (fun x : ℝ => x*b) eB
 have uB := congrArg (fun x : ℝ => x*b*‖B‖^2) h
 have eC := congrArg (fun z : V => ⟪z,C⟫) rel
 simp only [inner_add_left,real_inner_smul_left,inner_zero_left,real_inner_self_eq_norm_sq,real_inner_comm C D] at eC
 have tC := congrArg (fun x : ℝ => x*c) eC
 have uC := congrArg (fun x : ℝ => x*c*‖C‖^2) h
 have eD := congrArg (fun z : V => ⟪z,D⟫) rel
 simp only [inner_add_left,real_inner_smul_left,inner_zero_left,real_inner_self_eq_norm_sq] at eD
 have tD := congrArg (fun x : ℝ => x*d) eD
 have uD := congrArg (fun x : ℝ => x*d*‖D‖^2) h
 have gAB := crossBound (a:=a) (b:=b) (c:=c) (d:=d) (by linarith) hAB
 have gAC := crossBound (a:=a) (b:=c) (c:=b) (d:=d) (by linarith) hAC
 have gAD := crossBound (a:=a) (b:=d) (c:=b) (d:=c) (by linarith) hAD
 have gBC := crossBound (a:=b) (b:=c) (c:=a) (d:=d) (by linarith) hBC
 have gBD := crossBound (a:=b) (b:=d) (c:=a) (d:=c) (by linarith) hBD
 have gCD := crossBound (a:=c) (b:=d) (c:=a) (d:=b) (by linarith) hCD
 simp only [dist_eq_norm,Budget.dotD] at gAB gAC gAD gBC gBD gCD ⊢
 linarith only [gAB,gAC,gAD,gBC,gBD,gCD,tA,uA,tB,uB,tC,uC,tD,uD,congrArg (fun x : ℝ => x^2) h]
lemma sep2 (hv : Apart v) {i j : I} (h : i ≠ j) : 1 ≤ dist (v i) (v j)^2 :=
 one_le_pow₀ (hv i j h)

lemma norm2 (A : V) : ‖A‖^2 = (A 0)^2+(A 1)^2 := by
 rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
 simp [Fin.sum_univ_two,Real.norm_eq_abs]
lemma dd (A B : V) : dist A B ^2 = (A 0-B 0)^2+(A 1-B 1)^2 := by
 rw [dist_eq_norm,norm2];rfl

lemma moment2 (A B : V) :
    dist A B ^2 ≤ 2*(‖A‖^2+‖B‖^2) := by
 simp only [dd,norm2]
 linarith only [sq_nonneg (A 0+B 0),sq_nonneg (A 1+B 1)]
lemma moment3 (A B C : V) :
    dist A B ^2+dist A C ^2+dist B C ^2 ≤ 3*(‖A‖^2+‖B‖^2+‖C‖^2) := by
 simp only [dd,norm2]
 linarith only [sq_nonneg (A 0+B 0+C 0),sq_nonneg (A 1+B 1+C 1)]
lemma moment4 (A B C D : V) :
    dist A B ^2+dist A C ^2+dist A D ^2+dist B C ^2+dist B D ^2+dist C D ^2 ≤ 4*(‖A‖^2+‖B‖^2+‖C‖^2+‖D‖^2) := by
 simp only [dd,norm2]
 linarith only [sq_nonneg (A 0+B 0+C 0+D 0),sq_nonneg (A 1+B 1+C 1+D 1)]
lemma moment5 (A B C D E : V) :
    dist A B ^2+dist A C ^2+dist A D ^2+dist A E ^2+dist B C ^2+dist B D ^2+dist B E ^2+dist C D ^2+dist C E ^2+dist D E ^2 ≤ 5*(‖A‖^2+‖B‖^2+‖C‖^2+‖D‖^2+‖E‖^2) := by
 simp only [dd,norm2]
 linarith only [sq_nonneg (A 0+B 0+C 0+D 0+E 0),sq_nonneg (A 1+B 1+C 1+D 1+E 1)]
lemma smallMom (hv : Apart v) (F : Finset I) (h : F.card ≠ 5) :
    (if F.card = 4 then 2 else if F.card = 3 then 1 else if F.card = 2 then 0.5 else 0 : ℝ) ≤
    ∑ i ∈ F, ‖v i‖ ^2 := by
 by_cases h4 : F.card = 4
 · rw [if_pos h4]
   obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp h4
   simp [hab,hac,had,hbc,hbd,hcd]
   linarith only [moment4 (v a) (v b) (v c) (v d),four _ _ _ _ (sep2 hv hab) (sep2 hv hac) (sep2 hv had) (sep2 hv hbc) (sep2 hv hbd) (sep2 hv hcd)]
 rw [if_neg h4]
 by_cases h3 : F.card = 3
 · rw [if_pos h3]
   obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h3
   simp [hab,hac,hbc]
   linarith only [moment3 (v a) (v b) (v c),sep2 hv hab,sep2 hv hac,sep2 hv hbc]
 rw [if_neg h3]
 by_cases h2 : F.card = 2
 · rw [if_pos h2]
   obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
   simp [hab]
   linarith only [moment2 (v a) (v b),sep2 hv hab]
 rw [if_neg h2]
 exact sum_nonneg fun _ _ => sq_nonneg _
end Direct

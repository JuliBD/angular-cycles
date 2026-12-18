import Tiny
import Ordinary
import Perimeter
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma energy {m : ℝ} (hu : φ ≤ π/2) (ha : View φ v) (hv : Apart v)
    (d : Base (rad v) m) (hm : m = min (rad v 0) (1/2)) :
    7.12+4*cos φ < ∑ i, Budget.cost v i ^2 := by
 let t := fun i => angle (v i) (-(v (N i)))
 obtain ⟨i,_,hi⟩ := exists_max_image univ t univ_nonempty
 have hi' : t i < φ := ha i
 have hn : 0 ≤ t i := angle_nonneg _ _
 let ψ := (φ+t i)/2
 have up : ψ < φ := by unfold ψ;linarith
 have pp : 0 < ψ := by unfold ψ;linarith
 have hp := Real.cos_pos_of_mem_Ioo (show ψ ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
 have ha' : View ψ v := fun j => (hi j (mem_univ j)).trans_lt (by unfold ψ;linarith)
 have hψ := up.le.trans hu
 have hw := fun j => (watts hψ ha' j).1
 have h : 3.56+2*cos ψ < M (rad v) + W (rad v) (w v) := by
   rcases lt_or_ge m 0.2 with l|l
   · have f : rad v 0 = m := by
       rcases min_choice (rad v 0) (1/2) with e|e <;> linarith
     apply tiny (a:=fun j => arg (v j)) d f l hp.le hw
     · intro j;unfold w turn;rw [cos_sub_pi]
     · exact fun j k hjk => distArg _ _ (ha.nz hu j) (ha.nz hu k) (hv _ _ hjk)
   · exact ordinary d l hψ hp pp hw
 have e := sum_congr (s₁:=univ) rfl (fun j _ => (watts hu ha j).2)
 simp only [sum_add_distrib,← mul_sum,Equiv.sum_comp N (fun j => rad v j ^2)] at e
 unfold M W at h
 linarith only [e,h,Real.cos_lt_cos_of_nonneg_of_le_pi pp.le (by linarith [pi_pos]) up]

lemma deleted {m : ℝ} (hu : φ ≤ π/2) (hp : 0 < φ) (ha : View φ v)
    (d : Base (rad v) m) (i : I) :
    4.4+2.6*cos φ < (∑ j, Budget.cost v j ^2)-Budget.cost v i^2 := by
 let F := univ.erase i
 have ne : N i ≠ i := by fin_cases i <;> decide
 have mem : N i ∈ F := mem_erase.mpr ⟨ne,mem_univ _⟩
 have hm := d.pack (F.erase (N i))
 rw [card_erase_of_mem mem,show F.card=4 by simp [F,I]] at hm
 norm_num only [show (4:ℕ)-1=3 by decide,show (3:ℕ) ≠ 5 by decide,show (3:ℕ) ≠ 4 by decide, if_false,if_true] at hm
 let f := fun j => rad v j ^2
 have core : 1 ≤ M (rad v)-f i-f (N i) := by
   unfold M
   have e := sum_erase_add _ f (mem_univ i)
   change (∑ j ∈ F, f j)+f i = ∑ j, f j at e
   change 1 ≤ ∑ j ∈ F.erase (N i), f j at hm
   change 1 ≤ (∑ j, f j)-f i-f (N i)
   linarith only [hm,e,sum_erase_add F f mem]
 have g : (∑ j ∈ F, (f j+f (N j)+2*cos φ*(rad v j*rad v (N j)))) <
     ∑ j ∈ F, Budget.cost v j ^ 2 :=
   sum_lt_sum_of_nonempty ⟨_,mem⟩ (fun j _ => edgeAngle hu (ha j))
 have e := sum_erase_add _ (fun j => f j+f (N j)+2*cos φ*(rad v j*rad v (N j))) (mem_univ i)
 simp only [sum_add_distrib,← mul_sum,Equiv.sum_comp N f] at e g
 have b := sum_erase_add _ (fun j => Budget.cost v j ^2) (mem_univ i)
 have hs := Real.cos_nonneg_of_mem_Icc (show φ ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hu⟩)
 have l := mul_le_mul_of_nonneg_left (d.path i).le hs
 have q := d.moment
 unfold A at l
 unfold M at q core
 dsimp only [F,f] at *
 linarith only [core,q,g,e,b,l]
theorem pentagon (hp : 0 < φ) (hu : φ ≤ π/2) (hv : Apart v) (ha : View φ v)
    (pack : Packing (rad v)) :
    7.12+4*cos φ < ∑ i, Budget.cost v i ^2 ∧ 3+4*K (cos φ) < ∑ i, Budget.cost v i := by
 obtain ⟨k,_,hk⟩ := exists_min_image univ (rad v) univ_nonempty
 let σ := Equiv.addLeft k
 have rot : ∀ i, σ (N i) = N (σ i) := by
   intro i
   simp only [N,finRotate_apply,σ,Equiv.coe_addLeft,add_assoc]
 let u := fun i => v (σ i)
 have au : Apart u := fun i j hij => hv _ _ (σ.injective.ne hij)
 have vu : View φ u := by
   intro i
   change angle (v (σ i)) (-(v (σ (N i)))) < φ
   rw [rot]
   exact ha _
 have pu : Packing (rad u) := by
   intro F
   have h := pack (F.map σ.toEmbedding)
   rw [card_map,sum_map] at h
   exact h
 let m := min (rad u 0) (1/2)
 have ml : 0 < m := lt_min (norm_pos_iff.mpr (vu.nz hu 0)) (by norm_num)
 have d : Base (rad u) m := by
   refine ⟨ml,min_le_right _ _,min_le_left _ _,?_,pu⟩
   intro i hi
   have j : rad u 0 ≤ rad u i := by
     change rad v (σ 0) ≤ rad v (σ i)
     rw [show σ 0 = k by simp [σ]]
     exact hk _ (mem_univ _)
   have b : 1 ≤ rad u i+rad u 0 := (au _ _ hi).trans (dist_le_norm_add_norm _ _)
   unfold m
   rcases min_choice (rad u 0) (1/2) with e|e
   · linarith
   · have := min_le_left (rad u 0) (1/2)
     linarith
 have hs := Real.cos_nonneg_of_mem_Icc (show φ ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hu⟩)
 have e := energy hu vu au d rfl
 have p := lengths (au.unit (by decide)) hs (cos_le_one _) e (deleted hu hp vu d)
 have c : ∀ i, Budget.cost u i = Budget.cost v (σ i) := by
   intro i
   change dist (v (σ i)) (v (σ (N i))) = _
   rw [rot];rfl
 simp only [c,Equiv.sum_comp σ (Budget.cost v),Equiv.sum_comp σ (fun i => Budget.cost v i ^ 2)] at e p
 exact ⟨e,p⟩

#print axioms pentagon
end Direct

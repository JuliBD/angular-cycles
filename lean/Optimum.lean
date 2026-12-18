import Radii
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
open Filter Topology
def best (v : I → V) := ∀ u : I → V, Apart u → M (rad v) ≤ M (rad u)
lemma minimum (hv : Apart v) (bad : M (rad v) < 3.4) :
    ∃ u : I → V, Apart u ∧ best u ∧ M (rad u) < 3.4 := by
 have b : ∀ w : I → V, M (rad w) < 3.4 → w ∈ Metric.closedBall (0 : I → V) 2 := by
   intro w h
   rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
   intro i
   have hh : ‖w i‖ ^2 ≤ M (rad w) :=
     single_le_sum (f:=fun i => ‖w i‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
   nlinarith
 have hc : IsClosed {w : I → V | Apart w} := by
   unfold Apart
   simp only [Set.ofPred_forall]
   exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
     isClosed_le continuous_const (by fun_prop)
 have S := (isCompact_closedBall (0 : I → V) 2).inter_right hc
 obtain ⟨u,hu,low⟩ := S.exists_isMinOn ⟨v,b v bad,hv⟩
   (show ContinuousOn (fun w => M (rad w)) _ by unfold M rad;fun_prop)
 have a : M (rad u) < 3.4 := lt_of_le_of_lt (low (show v ∈ _ from ⟨b v bad,hv⟩)) bad
 refine ⟨u,hu.2,?_,a⟩
 intro w hw
 rcases lt_or_ge (M (rad w)) 3.4 with h|h
 · exact low (show w ∈ _ from ⟨b w h,hw⟩)
 · exact a.le.trans h

lemma centered (hv : Apart v) (h : best v) : ∑ i, v i = 0 := by
 let G := ∑ i, v i
 let w := fun i => v i - (1/5:ℝ) • G
 have hw : Apart w := by
   intro i j hij
   simpa [w,dist_eq_norm] using hv i j hij
 have l := h w hw
 unfold M rad at l
 simp only [w,Budget.dotD,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_inner,sum_const,
   card_univ,Fintype.card_fin,nsmul_eq_mul] at l
 change (∑ i, ‖v i‖^2) ≤ (∑ i, ‖v i‖^2) + (5:ℕ)*‖(1/5:ℝ) • G‖^2 - 2*⟪G,(1/5:ℝ) • G⟫ at l
 rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg (by norm_num)] at l
 norm_num at l
 change G = 0
 exact norm_eq_zero.mp (by nlinarith [norm_nonneg G])

lemma direction (hv : Apart v) (h : best v) (i : I) (z : V)
    (hz : ∀ j, i ≠ j → dist (v i) (v j) = 1 → 0 ≤ ⟪v i-v j,z⟫) :
    0 ≤ ⟪v i,z⟫ := by
 by_contra! hbad
 let p := fun t : ℝ => v i + t • z
 have e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, i ≠ j → 1 ≤ dist (p t) (v j) := by
   rw [eventually_all]
   intro j
   by_cases hj : i = j
   · exact Eventually.of_forall fun _ h => (h hj).elim
   rcases (hv i j hj).eq_or_lt with he|he
   · filter_upwards [self_mem_nhdsWithin] with t ht _
     have hp : 0 < t := ht
     have hh := hz j hj he.symm
     rw [dist_eq_norm] at he ⊢
     unfold p
     rw [add_sub_right_comm]
     have g := norm_add_sq_real (v i-v j) (t • z)
     rw [real_inner_smul_right,he.symm] at g
     nlinarith only [g,norm_nonneg (v i-v j+t • z),sq_nonneg ‖t • z‖,mul_nonneg hp.le hh]
   · have a : ∀ᶠ t in 𝓝 (0:ℝ), 1 < dist (p t) (v j) :=
       continuousAt_const.eventually_lt (by unfold p;fun_prop) (by simpa [p] using he)
     exact (a.filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht.le
 have l : ∀ᶠ t in 𝓝 (0:ℝ), t*‖z‖^2 < -2*⟪v i,z⟫ :=
   ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by linarith)
 obtain ⟨t,he,ht,hp⟩ := (e.and ((l.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin))).exists
 let u := fun j => if i=j then p t else v j
 have hu : Apart u := by
   intro j k hjk
   unfold u
   split_ifs with a b b
   · exact (hjk (a.symm.trans b)).elim
   · exact he k b
   · rw [dist_comm];exact he j a
   · exact hv j k hjk
 have g := h u hu
 unfold M rad at g
 rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => ‖u j‖^2) (mem_univ i)] at g
 have eq : ∑ j ∈ univ.erase i, ‖u j‖^2 = ∑ j ∈ univ.erase i, ‖v j‖^2 :=
   sum_congr rfl fun j hj => by rw [show u j = v j by exact if_neg (mem_erase.mp hj).1.symm]
 rw [eq,show u i=p t by simp [u]] at g
 unfold p at g
 rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hp.le] at g
 linarith only [g,mul_lt_mul_of_pos_left ht hp]
end Direct

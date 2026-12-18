import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Join
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
-- Adapted from JuliBD, PR 229618, commit cea8e689f75c71010e283b33b7035068d3970a1e
-- https://github.com/lefttosolve2/open-math-agents/pull/229618
-- Standalone version. Quadrilateral witnesses and auxiliary inequalities for total length budgets.
section Witnesses

namespace OMA.S_mo_481323

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def side {n : ℕ} (vertex : Fin n → Plane) (i : Fin n) : Set Plane :=
  segment ℝ (vertex i) (vertex (finRotate n i))

def endpoints {n : ℕ} (vertex : Fin n → Plane) (i : Fin n) : Set Plane :=
  {vertex i, vertex (finRotate n i)}

end OMA.S_mo_481323
open scoped BigOperators Topology
open Filter Metric Set Real Complex
namespace OMA.S_mo_481323.Proof
def toC (x : Plane) : ℂ := ⟨x 0,x 1⟩
private lemma toC_sub (x y : Plane) : toC (x - y) = toC x - toC y := by
 apply Complex.ext <;> simp [toC]
private lemma norm_toC (x : Plane) : ‖toC x‖ = ‖x‖ := by
 rw [EuclideanSpace.norm_eq,norm_def,normSq_apply]
 congr 1
 simp [toC,Fin.sum_univ_two,Real.norm_eq_abs,sq]
lemma dist_toC (x y : Plane) : dist (toC x) (toC y) = dist x y := by
 rw [dist_eq_norm,dist_eq_norm,← toC_sub,norm_toC]
private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
private def dart (s : ℝ) : Fin 4 → Plane :=
 ![pt 0 1,pt 1 0,pt 0 (-1),pt s 0]
private lemma dsq (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
 rw [← dist_toC, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
 rw [sq,sq]; rfl


private lemma one_end {s : ℝ} (hs : 0 < s) (ht : s < 1)
    (i j : Fin 4) (hij : i ≠ j) (z : Plane)
    (hi : z ∈ side (dart s) i) (hj : z ∈ side (dart s) j) :
    z ∈ endpoints (dart s) i := by
 obtain ⟨a,b,ha,hb,hab,hz⟩ := hi
 obtain ⟨c,d,hc,hd,hcd,hw⟩ := hj
 rcases ha.eq_or_lt with h | h
 · have hb1 : b = 1 := by linarith
   rw [← hz, ← h, hb1,zero_smul,one_smul,zero_add]
   exact Or.inr rfl
 rcases hb.eq_or_lt with g | g
 · have ha1 : a = 1 := by linarith
   rw [← hz, ← g, ha1,zero_smul,one_smul,add_zero]
   exact Or.inl rfl
 exfalso
 have hx := congrArg (fun w : Plane => w 0) (hz.trans hw.symm)
 have hy := congrArg (fun w : Plane => w 1) (hz.trans hw.symm)
 have hp := mul_pos h (sub_pos.mpr ht)
 have hq := mul_pos g (sub_pos.mpr ht)
 have hu := mul_pos h hs
 have hv := mul_pos g hs
 fin_cases i <;> fin_cases j <;> try exact hij rfl
 all_goals
  simp [dart,pt] at hx hy
  linarith [congrArg (fun t : ℝ => s*t) hy,
    congrArg (fun t : ℝ => s*t) hab, congrArg (fun t : ℝ => s*t) hcd]

/-- A quadrilateral violates any proposed coefficient strictly larger than two. -/
theorem sharp_energy (K : ℝ) (hK : 2 < K) :
    ∃ (v : Fin 4 → Plane) (o : Plane) (δ : ℝ),
      Function.Injective v ∧
      (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) ∧
      (∀ i, dist (v i) o ^ 2 + dist (v (finRotate 4 i)) o ^ 2 <
       dist (v i) (v (finRotate 4 i)) ^ 2) ∧
      (∀ i j, i ≠ j → δ ^ 2 ≤ dist (v i) (v j) ^ 2) ∧
      (∃ i j, i ≠ j ∧ δ ^ 2 = dist (v i) (v j) ^ 2) ∧
      0 < δ ∧ (∑ i, dist (v i) (v (finRotate 4 i)) ^ 2) < (4+K)*δ^2 ∧ ¬ Odd 4 := by
 let s := (K-2)/(4*(K+4))
 have hk : 0 < 4*(K+4) := by linarith
 have hs : 0 < s := div_pos (by linarith) hk
 have ht : s < 1 := (div_lt_iff₀ hk).mpr (by linarith)
 have eq : s * (4*(K+4)) = K-2 := div_mul_cancel₀ _ hk.ne'
 have hd : 0 < (1-s)^2 := pow_pos (by linarith) _
 have hs2 := mul_pos hs (sub_pos.mpr ht)
 have sep : ∀ i j, i ≠ j → (1-s)^2 ≤ dist (dart s i) (dart s j)^2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals simp [dsq,dart,pt] <;> nlinarith
 refine ⟨dart s,pt (s/2) 0,1-s,?_,?_,?_,sep,?_,sub_pos.mpr ht,?_,by decide⟩
 · intro i j h
   by_contra hij
   have h' := sep i j hij
   rw [h,dist_self] at h'
   linarith
 · intro i j hij z hz
   exact ⟨one_end hs ht i j hij z hz.1 hz.2,one_end hs ht j i hij.symm z hz.2 hz.1⟩
 · intro i
   fin_cases i <;> simp [dsq,dart,pt] <;> nlinarith
 · refine ⟨1,3,by decide,?_⟩
   rw [dsq]
   change (1-s)^2 = (1-s)^2 + ((0:ℝ)-0)^2
   ring
 · rw [Fin.sum_univ_four]
   simp only [dsq]
   have hh : 6+2*s^2 < (4+K)*(1-s)^2 := by
    linarith [mul_nonneg (show 0 ≤ K+2 by linarith) (sq_nonneg s)]
   convert hh using 1
   · change ((0:ℝ)-1)^2+(1-0)^2 + ((1-0)^2+(0-(-1))^2) + ((0-s)^2+(-1-0)^2) + ((s-0)^2+(0-1)^2) = 6+2*s^2
     ring

/-- A quadrilateral violates any proposed coefficient strictly larger than two. -/
theorem sharp_perimeter (K : ℝ) (hK : 2*(Real.sqrt 2-1) < K) :
    ∃ (v : Fin 4 → Plane) (o : Plane) (δ : ℝ),
      Function.Injective v ∧
      (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) ∧
      (∀ i, dist (v i) o ^ 2 + dist (v (finRotate 4 i)) o ^ 2 <
       dist (v i) (v (finRotate 4 i)) ^ 2) ∧
      (∀ i j, i ≠ j → δ ^ 2 ≤ dist (v i) (v j) ^ 2) ∧
      (∃ i j, i ≠ j ∧ δ ^ 2 = dist (v i) (v j) ^ 2) ∧
      0 < δ ∧ (∑ i, dist (v i) (v (finRotate 4 i))) < (4+K)*δ ∧ ¬ Odd 4 := by
 have hr : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
 have hK0 : 0 < K := by linarith
 let s := (K-2*(Real.sqrt 2-1))/(6+K)
 have hk : 0 < 6+K := by linarith
 have hs : 0 < s := div_pos (by linarith) hk
 have ht : s < 1 := (div_lt_iff₀ hk).mpr (by linarith)
 have eq : s * (6+K) = K-2*(Real.sqrt 2-1) := div_mul_cancel₀ _ hk.ne'
 have hd : 0 < (1-s)^2 := pow_pos (by linarith) _
 have hs2 := mul_pos hs (sub_pos.mpr ht)
 have sep : ∀ i j, i ≠ j → (1-s)^2 ≤ dist (dart s i) (dart s j)^2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals simp [dsq,dart,pt] <;> nlinarith
 refine ⟨dart s,pt (s/2) 0,1-s,?_,?_,?_,sep,?_,sub_pos.mpr ht,?_,by decide⟩
 · intro i j h
   by_contra hij
   have h' := sep i j hij
   rw [h,dist_self] at h'
   linarith
 · intro i j hij z hz
   exact ⟨one_end hs ht i j hij z hz.1 hz.2,one_end hs ht j i hij.symm z hz.2 hz.1⟩
 · intro i
   fin_cases i <;> simp [dsq,dart,pt] <;> nlinarith
 · refine ⟨1,3,by decide,?_⟩
   rw [dsq]
   change (1-s)^2 = (1-s)^2 + ((0:ℝ)-0)^2
   ring
 · have de : ∀ i : Fin 4, dist (dart s i) (dart s (finRotate 4 i)) =
       (if i.val < 2 then Real.sqrt 2 else Real.sqrt (1+s^2)) := by
    intro i
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (dart s i) (dart s (finRotate 4 i))), dsq]
    fin_cases i <;> simp [dart,pt] <;> congr 1 <;> ring
   have hshort : Real.sqrt (1+s^2) < 1+s := by
    apply (Real.sqrt_lt' (by linarith : 0 < 1+s)).mpr
    nlinarith
   simp_rw [de]
   rw [Fin.sum_univ_four]
   norm_num
   linarith

end OMA.S_mo_481323.Proof
end Witnesses
#print axioms OMA.S_mo_481323.Proof.sharp_energy
#print axioms OMA.S_mo_481323.Proof.sharp_perimeter

/- The planar moment bound via a positive definite cosine average. -/
open Real MeasureTheory
namespace Budget
set_option maxHeartbeats 3000000
private lemma rise (f g : ℝ → ℝ) (h : ∀ x, HasDerivAt f (g x) x)
    (hz : 0 ≤ f 0) (hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
 have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
   (convex_Ici _) (fun y _ => (h y).continuousAt.continuousWithinAt)
   (fun y _ => (h y).hasDerivWithinAt) (fun y hy => hg y (interior_subset hy))
 exact hz.trans (hm (show (0:ℝ) ∈ Set.Ici 0 by simp) hx hx)

private lemma step0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^0/1) + (-Real.cos x)) x := by
 intro x _; dsimp; linarith [Real.cos_le_one x]
private lemma step1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^1/1) + (-Real.sin x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^1/1) + (-Real.sin x)) (fun x : ℝ => ((1:ℝ)*x^0/1) + (-Real.cos x)) ?_ ?_ step0
 · intro x
   convert! ((((hasDerivAt_id' x).pow 1).const_mul (1:ℝ)).div_const 1).add (Real.hasDerivAt_sin x).neg using 1; norm_num
 · norm_num
private lemma step2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2) + (Real.cos x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2) + (Real.cos x)) (fun x : ℝ => ((1:ℝ)*x^1/1) + (-Real.sin x)) ?_ ?_ step1
 · intro x
   convert! (((((hasDerivAt_id' x).pow 0).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (1:ℝ)).div_const 2)).add (Real.hasDerivAt_cos x) using 1; norm_num
 · norm_num
private lemma step3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6) + (Real.sin x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6) + (Real.sin x)) (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2) + (Real.cos x)) ?_ ?_ step2
 · intro x
   convert! (((((hasDerivAt_id' x).pow 1).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (1:ℝ)).div_const 6)).add (Real.hasDerivAt_sin x) using 1; norm_num; ring
 · norm_num
private lemma step4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24) + (-Real.cos x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24) + (-Real.cos x)) (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6) + (Real.sin x)) ?_ ?_ step3
 · intro x
   convert! ((((((hasDerivAt_id' x).pow 0).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (1:ℝ)).div_const 24)).add (Real.hasDerivAt_cos x).neg using 1; norm_num; ring
 · norm_num
private lemma step5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120) + (-Real.sin x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120) + (-Real.sin x)) (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24) + (-Real.cos x)) ?_ ?_ step4
 · intro x
   convert! ((((((hasDerivAt_id' x).pow 1).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (1:ℝ)).div_const 120)).add (Real.hasDerivAt_sin x).neg using 1; norm_num; ring
 · norm_num
private lemma step6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720) + (Real.cos x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720) + (Real.cos x)) (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120) + (-Real.sin x)) ?_ ?_ step5
 · intro x
   convert! (((((((hasDerivAt_id' x).pow 0).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (-1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (1:ℝ)).div_const 720)).add (Real.hasDerivAt_cos x) using 1; norm_num; ring
 · norm_num
private lemma step7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040) + (Real.sin x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040) + (Real.sin x)) (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720) + (Real.cos x)) ?_ ?_ step6
 · intro x
   convert! (((((((hasDerivAt_id' x).pow 1).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (-1:ℝ)).div_const 120)).add ((((hasDerivAt_id' x).pow 7).const_mul (1:ℝ)).div_const 5040)).add (Real.hasDerivAt_sin x) using 1; norm_num; ring
 · norm_num
private lemma step8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320) + (-Real.cos x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320) + (-Real.cos x)) (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040) + (Real.sin x)) ?_ ?_ step7
 · intro x
   convert! ((((((((hasDerivAt_id' x).pow 0).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (-1:ℝ)).div_const 720)).add ((((hasDerivAt_id' x).pow 8).const_mul (1:ℝ)).div_const 40320)).add (Real.hasDerivAt_cos x).neg using 1; norm_num; ring
 · norm_num
private lemma step9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880) + (-Real.sin x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880) + (-Real.sin x)) (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320) + (-Real.cos x)) ?_ ?_ step8
 · intro x
   convert! ((((((((hasDerivAt_id' x).pow 1).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (1:ℝ)).div_const 120)).add ((((hasDerivAt_id' x).pow 7).const_mul (-1:ℝ)).div_const 5040)).add ((((hasDerivAt_id' x).pow 9).const_mul (1:ℝ)).div_const 362880)).add (Real.hasDerivAt_sin x).neg using 1; norm_num; ring
 · norm_num
private lemma step10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800) + (Real.cos x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800) + (Real.cos x)) (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880) + (-Real.sin x)) ?_ ?_ step9
 · intro x
   convert! (((((((((hasDerivAt_id' x).pow 0).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (-1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (1:ℝ)).div_const 720)).add ((((hasDerivAt_id' x).pow 8).const_mul (-1:ℝ)).div_const 40320)).add ((((hasDerivAt_id' x).pow 10).const_mul (1:ℝ)).div_const 3628800)).add (Real.hasDerivAt_cos x) using 1; norm_num; ring
 · norm_num
private lemma step11 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800) + (Real.sin x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800) + (Real.sin x)) (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800) + (Real.cos x)) ?_ ?_ step10
 · intro x
   convert! (((((((((hasDerivAt_id' x).pow 1).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (-1:ℝ)).div_const 120)).add ((((hasDerivAt_id' x).pow 7).const_mul (1:ℝ)).div_const 5040)).add ((((hasDerivAt_id' x).pow 9).const_mul (-1:ℝ)).div_const 362880)).add ((((hasDerivAt_id' x).pow 11).const_mul (1:ℝ)).div_const 39916800)).add (Real.hasDerivAt_sin x) using 1; norm_num; ring
 · norm_num
private lemma step12 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600) + (-Real.cos x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600) + (-Real.cos x)) (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800) + (Real.sin x)) ?_ ?_ step11
 · intro x
   convert! ((((((((((hasDerivAt_id' x).pow 0).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (-1:ℝ)).div_const 720)).add ((((hasDerivAt_id' x).pow 8).const_mul (1:ℝ)).div_const 40320)).add ((((hasDerivAt_id' x).pow 10).const_mul (-1:ℝ)).div_const 3628800)).add ((((hasDerivAt_id' x).pow 12).const_mul (1:ℝ)).div_const 479001600)).add (Real.hasDerivAt_cos x).neg using 1; norm_num; ring
 · norm_num
private lemma step13 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880 + (-1:ℝ)*x^11/39916800 + (1:ℝ)*x^13/6227020800) + (-Real.sin x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880 + (-1:ℝ)*x^11/39916800 + (1:ℝ)*x^13/6227020800) + (-Real.sin x)) (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600) + (-Real.cos x)) ?_ ?_ step12
 · intro x
   convert! ((((((((((hasDerivAt_id' x).pow 1).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (1:ℝ)).div_const 120)).add ((((hasDerivAt_id' x).pow 7).const_mul (-1:ℝ)).div_const 5040)).add ((((hasDerivAt_id' x).pow 9).const_mul (1:ℝ)).div_const 362880)).add ((((hasDerivAt_id' x).pow 11).const_mul (-1:ℝ)).div_const 39916800)).add ((((hasDerivAt_id' x).pow 13).const_mul (1:ℝ)).div_const 6227020800)).add (Real.hasDerivAt_sin x).neg using 1; norm_num; ring
 · norm_num
private lemma step14 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800 + (-1:ℝ)*x^12/479001600 + (1:ℝ)*x^14/87178291200) + (Real.cos x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800 + (-1:ℝ)*x^12/479001600 + (1:ℝ)*x^14/87178291200) + (Real.cos x)) (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880 + (-1:ℝ)*x^11/39916800 + (1:ℝ)*x^13/6227020800) + (-Real.sin x)) ?_ ?_ step13
 · intro x
   convert! (((((((((((hasDerivAt_id' x).pow 0).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (-1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (1:ℝ)).div_const 720)).add ((((hasDerivAt_id' x).pow 8).const_mul (-1:ℝ)).div_const 40320)).add ((((hasDerivAt_id' x).pow 10).const_mul (1:ℝ)).div_const 3628800)).add ((((hasDerivAt_id' x).pow 12).const_mul (-1:ℝ)).div_const 479001600)).add ((((hasDerivAt_id' x).pow 14).const_mul (1:ℝ)).div_const 87178291200)).add (Real.hasDerivAt_cos x) using 1; norm_num; ring
 · norm_num
private lemma step15 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800 + (-1:ℝ)*x^13/6227020800 + (1:ℝ)*x^15/1307674368000) + (Real.sin x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800 + (-1:ℝ)*x^13/6227020800 + (1:ℝ)*x^15/1307674368000) + (Real.sin x)) (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800 + (-1:ℝ)*x^12/479001600 + (1:ℝ)*x^14/87178291200) + (Real.cos x)) ?_ ?_ step14
 · intro x
   convert! (((((((((((hasDerivAt_id' x).pow 1).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (-1:ℝ)).div_const 120)).add ((((hasDerivAt_id' x).pow 7).const_mul (1:ℝ)).div_const 5040)).add ((((hasDerivAt_id' x).pow 9).const_mul (-1:ℝ)).div_const 362880)).add ((((hasDerivAt_id' x).pow 11).const_mul (1:ℝ)).div_const 39916800)).add ((((hasDerivAt_id' x).pow 13).const_mul (-1:ℝ)).div_const 6227020800)).add ((((hasDerivAt_id' x).pow 15).const_mul (1:ℝ)).div_const 1307674368000)).add (Real.hasDerivAt_sin x) using 1; norm_num; ring
 · norm_num
private lemma step16 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600 + (-1:ℝ)*x^14/87178291200 + (1:ℝ)*x^16/20922789888000) + (-Real.cos x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600 + (-1:ℝ)*x^14/87178291200 + (1:ℝ)*x^16/20922789888000) + (-Real.cos x)) (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800 + (-1:ℝ)*x^13/6227020800 + (1:ℝ)*x^15/1307674368000) + (Real.sin x)) ?_ ?_ step15
 · intro x
   convert! ((((((((((((hasDerivAt_id' x).pow 0).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (-1:ℝ)).div_const 720)).add ((((hasDerivAt_id' x).pow 8).const_mul (1:ℝ)).div_const 40320)).add ((((hasDerivAt_id' x).pow 10).const_mul (-1:ℝ)).div_const 3628800)).add ((((hasDerivAt_id' x).pow 12).const_mul (1:ℝ)).div_const 479001600)).add ((((hasDerivAt_id' x).pow 14).const_mul (-1:ℝ)).div_const 87178291200)).add ((((hasDerivAt_id' x).pow 16).const_mul (1:ℝ)).div_const 20922789888000)).add (Real.hasDerivAt_cos x).neg using 1; norm_num; ring
 · norm_num
private lemma step17 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880 + (-1:ℝ)*x^11/39916800 + (1:ℝ)*x^13/6227020800 + (-1:ℝ)*x^15/1307674368000 + (1:ℝ)*x^17/355687428096000) + (-Real.sin x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880 + (-1:ℝ)*x^11/39916800 + (1:ℝ)*x^13/6227020800 + (-1:ℝ)*x^15/1307674368000 + (1:ℝ)*x^17/355687428096000) + (-Real.sin x)) (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600 + (-1:ℝ)*x^14/87178291200 + (1:ℝ)*x^16/20922789888000) + (-Real.cos x)) ?_ ?_ step16
 · intro x
   convert! ((((((((((((hasDerivAt_id' x).pow 1).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (-1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (1:ℝ)).div_const 120)).add ((((hasDerivAt_id' x).pow 7).const_mul (-1:ℝ)).div_const 5040)).add ((((hasDerivAt_id' x).pow 9).const_mul (1:ℝ)).div_const 362880)).add ((((hasDerivAt_id' x).pow 11).const_mul (-1:ℝ)).div_const 39916800)).add ((((hasDerivAt_id' x).pow 13).const_mul (1:ℝ)).div_const 6227020800)).add ((((hasDerivAt_id' x).pow 15).const_mul (-1:ℝ)).div_const 1307674368000)).add ((((hasDerivAt_id' x).pow 17).const_mul (1:ℝ)).div_const 355687428096000)).add (Real.hasDerivAt_sin x).neg using 1; norm_num; ring
 · norm_num
private lemma step18 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800 + (-1:ℝ)*x^12/479001600 + (1:ℝ)*x^14/87178291200 + (-1:ℝ)*x^16/20922789888000 + (1:ℝ)*x^18/6402373705728000) + (Real.cos x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800 + (-1:ℝ)*x^12/479001600 + (1:ℝ)*x^14/87178291200 + (-1:ℝ)*x^16/20922789888000 + (1:ℝ)*x^18/6402373705728000) + (Real.cos x)) (fun x : ℝ => ((1:ℝ)*x^1/1 + (-1:ℝ)*x^3/6 + (1:ℝ)*x^5/120 + (-1:ℝ)*x^7/5040 + (1:ℝ)*x^9/362880 + (-1:ℝ)*x^11/39916800 + (1:ℝ)*x^13/6227020800 + (-1:ℝ)*x^15/1307674368000 + (1:ℝ)*x^17/355687428096000) + (-Real.sin x)) ?_ ?_ step17
 · intro x
   convert! (((((((((((((hasDerivAt_id' x).pow 0).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (-1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (1:ℝ)).div_const 720)).add ((((hasDerivAt_id' x).pow 8).const_mul (-1:ℝ)).div_const 40320)).add ((((hasDerivAt_id' x).pow 10).const_mul (1:ℝ)).div_const 3628800)).add ((((hasDerivAt_id' x).pow 12).const_mul (-1:ℝ)).div_const 479001600)).add ((((hasDerivAt_id' x).pow 14).const_mul (1:ℝ)).div_const 87178291200)).add ((((hasDerivAt_id' x).pow 16).const_mul (-1:ℝ)).div_const 20922789888000)).add ((((hasDerivAt_id' x).pow 18).const_mul (1:ℝ)).div_const 6402373705728000)).add (Real.hasDerivAt_cos x) using 1; norm_num; ring
 · norm_num
private lemma step19 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800 + (-1:ℝ)*x^13/6227020800 + (1:ℝ)*x^15/1307674368000 + (-1:ℝ)*x^17/355687428096000 + (1:ℝ)*x^19/121645100408832000) + (Real.sin x)) x := by
 refine rise (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800 + (-1:ℝ)*x^13/6227020800 + (1:ℝ)*x^15/1307674368000 + (-1:ℝ)*x^17/355687428096000 + (1:ℝ)*x^19/121645100408832000) + (Real.sin x)) (fun x : ℝ => ((-1:ℝ)*x^0/1 + (1:ℝ)*x^2/2 + (-1:ℝ)*x^4/24 + (1:ℝ)*x^6/720 + (-1:ℝ)*x^8/40320 + (1:ℝ)*x^10/3628800 + (-1:ℝ)*x^12/479001600 + (1:ℝ)*x^14/87178291200 + (-1:ℝ)*x^16/20922789888000 + (1:ℝ)*x^18/6402373705728000) + (Real.cos x)) ?_ ?_ step18
 · intro x
   convert! (((((((((((((hasDerivAt_id' x).pow 1).const_mul (-1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 3).const_mul (1:ℝ)).div_const 6)).add ((((hasDerivAt_id' x).pow 5).const_mul (-1:ℝ)).div_const 120)).add ((((hasDerivAt_id' x).pow 7).const_mul (1:ℝ)).div_const 5040)).add ((((hasDerivAt_id' x).pow 9).const_mul (-1:ℝ)).div_const 362880)).add ((((hasDerivAt_id' x).pow 11).const_mul (1:ℝ)).div_const 39916800)).add ((((hasDerivAt_id' x).pow 13).const_mul (-1:ℝ)).div_const 6227020800)).add ((((hasDerivAt_id' x).pow 15).const_mul (1:ℝ)).div_const 1307674368000)).add ((((hasDerivAt_id' x).pow 17).const_mul (-1:ℝ)).div_const 355687428096000)).add ((((hasDerivAt_id' x).pow 19).const_mul (1:ℝ)).div_const 121645100408832000)).add (Real.hasDerivAt_sin x) using 1; norm_num; ring
 · norm_num
private lemma step20 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600 + (-1:ℝ)*x^14/87178291200 + (1:ℝ)*x^16/20922789888000 + (-1:ℝ)*x^18/6402373705728000 + (1:ℝ)*x^20/2432902008176640000) + (-Real.cos x)) x := by
 refine rise (fun x : ℝ => ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600 + (-1:ℝ)*x^14/87178291200 + (1:ℝ)*x^16/20922789888000 + (-1:ℝ)*x^18/6402373705728000 + (1:ℝ)*x^20/2432902008176640000) + (-Real.cos x)) (fun x : ℝ => ((-1:ℝ)*x^1/1 + (1:ℝ)*x^3/6 + (-1:ℝ)*x^5/120 + (1:ℝ)*x^7/5040 + (-1:ℝ)*x^9/362880 + (1:ℝ)*x^11/39916800 + (-1:ℝ)*x^13/6227020800 + (1:ℝ)*x^15/1307674368000 + (-1:ℝ)*x^17/355687428096000 + (1:ℝ)*x^19/121645100408832000) + (Real.sin x)) ?_ ?_ step19
 · intro x
   convert! ((((((((((((((hasDerivAt_id' x).pow 0).const_mul (1:ℝ)).div_const 1).add ((((hasDerivAt_id' x).pow 2).const_mul (-1:ℝ)).div_const 2)).add ((((hasDerivAt_id' x).pow 4).const_mul (1:ℝ)).div_const 24)).add ((((hasDerivAt_id' x).pow 6).const_mul (-1:ℝ)).div_const 720)).add ((((hasDerivAt_id' x).pow 8).const_mul (1:ℝ)).div_const 40320)).add ((((hasDerivAt_id' x).pow 10).const_mul (-1:ℝ)).div_const 3628800)).add ((((hasDerivAt_id' x).pow 12).const_mul (1:ℝ)).div_const 479001600)).add ((((hasDerivAt_id' x).pow 14).const_mul (-1:ℝ)).div_const 87178291200)).add ((((hasDerivAt_id' x).pow 16).const_mul (1:ℝ)).div_const 20922789888000)).add ((((hasDerivAt_id' x).pow 18).const_mul (-1:ℝ)).div_const 6402373705728000)).add ((((hasDerivAt_id' x).pow 20).const_mul (1:ℝ)).div_const 2432902008176640000)).add (Real.hasDerivAt_cos x).neg using 1; norm_num; ring
 · norm_num
lemma cosine (x : ℝ) : Real.cos x ≤ ((1:ℝ)*x^0/1 + (-1:ℝ)*x^2/2 + (1:ℝ)*x^4/24 + (-1:ℝ)*x^6/720 + (1:ℝ)*x^8/40320 + (-1:ℝ)*x^10/3628800 + (1:ℝ)*x^12/479001600 + (-1:ℝ)*x^14/87178291200 + (1:ℝ)*x^16/20922789888000 + (-1:ℝ)*x^18/6402373705728000 + (1:ℝ)*x^20/2432902008176640000) := by
 rcases le_total 0 x with h|h
 · have H := step20 x h
   dsimp at H
   linarith
 · have H := step20 (-x) (by linarith)
   simp only [Real.cos_neg] at H
   linarith
end Budget
open Real MeasureTheory
namespace Budget
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
noncomputable def poly (x : ℝ) : ℝ := ((1 / 1 : ℝ)*x^0 + (-3 / 1 : ℝ)*x^1 + (9 / 4 : ℝ)*x^2 + (-3 / 4 : ℝ)*x^3 + (9 / 64 : ℝ)*x^4 + (-27 / 1600 : ℝ)*x^5 + (9 / 6400 : ℝ)*x^6 + (-27 / 313600 : ℝ)*x^7 + (81 / 20070400 : ℝ)*x^8 + (-3 / 20070400 : ℝ)*x^9 + (9 / 2007040000 : ℝ)*x^10)
lemma polynomial (x : ℝ) (hx : 1 ≤ x) (hu : x ≤ 7) : 59 + 95 * poly x ≤ 25 * x := by
 apply sub_nonneg.mp
 rcases le_total x 3 with h|h
 · have ha : 0 ≤ x - 1 := by linarith
   have hb : 0 ≤ 3 - x := by linarith
   rw [show 25*x - (59+95*poly x) =
    (649464429 / 411041792000 : ℝ)*(x-1)^0*(3-x)^10 +
    (4670037067 / 41104179200 : ℝ)*(x-1)^1*(3-x)^9 +
    (57031618149 / 82208358400 : ℝ)*(x-1)^2*(3-x)^8 +
    (19473556209 / 10276044800 : ℝ)*(x-1)^3*(3-x)^7 +
    (17272848807 / 5872025600 : ℝ)*(x-1)^4*(3-x)^6 +
    (41333176323 / 14680064000 : ℝ)*(x-1)^5*(3-x)^5 +
    (9967376343 / 5872025600 : ℝ)*(x-1)^6*(3-x)^4 +
    (6520740369 / 10276044800 : ℝ)*(x-1)^7*(3-x)^3 +
    (11661757461 / 82208358400 : ℝ)*(x-1)^8*(3-x)^2 +
    (780825867 / 41104179200 : ℝ)*(x-1)^9*(3-x)^1 +
    (677151421 / 411041792000 : ℝ)*(x-1)^10*(3-x)^0 by unfold poly; ring]
   positivity
 · have ha : 0 ≤ x - 3 := by linarith
   have hb : 0 ≤ 7 - x := by linarith
   rw [show 25*x - (59+95*poly x) =
    (677151421 / 420906795008000 : ℝ)*(x-3)^0*(7-x)^10 +
    (67114647 / 6012954214400 : ℝ)*(x-3)^1*(7-x)^9 +
    (17167101309 / 84181359001600 : ℝ)*(x-3)^2*(7-x)^8 +
    (16130641227 / 10522669875200 : ℝ)*(x-3)^3*(7-x)^7 +
    (4529445249 / 858993459200 : ℝ)*(x-3)^4*(7-x)^6 +
    (21779681823 / 2147483648000 : ℝ)*(x-3)^5*(7-x)^5 +
    (10248505209 / 858993459200 : ℝ)*(x-3)^6*(7-x)^4 +
    (1894096203 / 214748364800 : ℝ)*(x-3)^7*(7-x)^3 +
    (6873048981 / 1717986918400 : ℝ)*(x-3)^8*(7-x)^2 +
    (866944081 / 858993459200 : ℝ)*(x-3)^9*(7-x)^1 +
    (901791429 / 8589934592000 : ℝ)*(x-3)^10*(7-x)^0 by unfold poly; ring]
   positivity

noncomputable def avg (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..2*π, f t) / (2*π)
lemma av_const (a : ℝ) : avg (fun _ => a) = a := by
 unfold avg
 rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
 field_simp
lemma av_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun t => f t + g t) = avg f + avg g := by
 unfold avg
 rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]
lemma av_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun t => c*f t) = c*avg f := by
 unfold avg
 rw [intervalIntegral.integral_const_mul,mul_div_assoc]
lemma av_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≤ g t) : avg f ≤ avg g := by
 unfold avg
 exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by positivity)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun t _ => h t)) (by positivity)
lemma av_sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    avg (fun t => ∑ i, f i t) = ∑ i, avg (f i) := by
 unfold avg
 rw [intervalIntegral.integral_finsetSum (f:=f) (fun i _ => (hf i).intervalIntegrable _ _), Finset.sum_div]
lemma av_sin (a : ℝ) (n : ℕ) :
    avg (fun t => Real.sin (t+a) ^ (n+2)) =
     ((n:ℝ)+1)/(n+2) * avg (fun t => Real.sin (t+a)^n) := by
 unfold avg
 rw [intervalIntegral.integral_comp_add_right (fun x => Real.sin x ^ (n+2)),
     intervalIntegral.integral_comp_add_right (fun x => Real.sin x ^ n),
     integral_sin_pow,zero_add,add_comm (2*π) a, Real.sin_add_two_pi, Real.cos_add_two_pi]
 ring
lemma am0 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 0) = (1 / 1 : ℝ) := by
 simp only [pow_zero,av_const];norm_num
lemma am1 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 2) = (1 / 2 : ℝ) := by
 rw [av_sin a 0, am0];norm_num
lemma am2 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 4) = (3 / 8 : ℝ) := by
 rw [av_sin a 2, am1];norm_num
lemma am3 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 6) = (5 / 16 : ℝ) := by
 rw [av_sin a 4, am2];norm_num
lemma am4 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 8) = (35 / 128 : ℝ) := by
 rw [av_sin a 6, am3];norm_num
lemma am5 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 10) = (63 / 256 : ℝ) := by
 rw [av_sin a 8, am4];norm_num
lemma am6 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 12) = (231 / 1024 : ℝ) := by
 rw [av_sin a 10, am5];norm_num
lemma am7 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 14) = (429 / 2048 : ℝ) := by
 rw [av_sin a 12, am6];norm_num
lemma am8 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 16) = (6435 / 32768 : ℝ) := by
 rw [av_sin a 14, am7];norm_num
lemma am9 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 18) = (12155 / 65536 : ℝ) := by
 rw [av_sin a 16, am8];norm_num
lemma am10 (a : ℝ) : avg (fun t => Real.sin (t+a) ^ 20) = (46189 / 262144 : ℝ) := by
 rw [av_sin a 18, am9];norm_num
end Budget
open Real MeasureTheory
namespace Budget
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
def wave (z : ℂ) (t : ℝ) : ℝ := Real.sqrt 12 * (z.re * Real.sin t + z.im * Real.cos t)
lemma cw (z : ℂ) : Continuous (wave z) := by unfold wave;fun_prop
lemma proj (z : ℂ) (t : ℝ) : wave z t = (Real.sqrt 12 * ‖z‖) * Real.sin (t+z.arg) := by
 rw [Real.sin_add]
 unfold wave
 linear_combination -Real.sqrt 12 * Real.sin t * (Complex.norm_mul_cos_arg z) -
     Real.sqrt 12 * Real.cos t * (Complex.norm_mul_sin_arg z)

lemma kernel (z : ℂ) (h : 1 ≤ ‖z‖ ^ 2) :
    59 + 95 * avg (fun t => Real.cos (wave z t)) ≤ 25 * ‖z‖ ^ 2 := by
 by_cases hu : ‖z‖ ^ 2 ≤ 7
 · let a := z.arg
   let b := Real.sqrt 12 * ‖z‖
   let f := fun t => (((1:ℝ)/1)*b^0) * Real.sin (t+a)^0 +
    (((-1:ℝ)/2)*b^2) * Real.sin (t+a)^2 +
    (((1:ℝ)/24)*b^4) * Real.sin (t+a)^4 +
    (((-1:ℝ)/720)*b^6) * Real.sin (t+a)^6 +
    (((1:ℝ)/40320)*b^8) * Real.sin (t+a)^8 +
    (((-1:ℝ)/3628800)*b^10) * Real.sin (t+a)^10 +
    (((1:ℝ)/479001600)*b^12) * Real.sin (t+a)^12 +
    (((-1:ℝ)/87178291200)*b^14) * Real.sin (t+a)^14 +
    (((1:ℝ)/20922789888000)*b^16) * Real.sin (t+a)^16 +
    (((-1:ℝ)/6402373705728000)*b^18) * Real.sin (t+a)^18 +
    (((1:ℝ)/2432902008176640000)*b^20) * Real.sin (t+a)^20
   have hf : Continuous f := by unfold f; fun_prop
   have le : avg (fun t => Real.cos (wave z t)) ≤ avg f := by
    refine av_mono (Real.continuous_cos.comp (cw z)) hf fun t => ?_
    apply (cosine (wave z t)).trans
    rw [proj]
    dsimp only [f,a,b]
    exact le_of_eq (by ring)
   have H : avg f = poly (b^2 / 12) := by
    unfold f
    simp (disch := fun_prop) only [av_add, av_mul, am0,am1,am2,am3,am4,am5,am6,am7,am8,am9,am10]
    unfold poly
    ring
   have B : b^2 / 12 = ‖z‖^2 := by
    unfold b
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    ring
   rw [B] at H
   linarith [polynomial _ h hu]
 · have le := av_mono (Real.continuous_cos.comp (cw z)) (continuous_const (y:=(1:ℝ))) (fun t => Real.cos_le_one (wave z t))
   rw [av_const] at le
   change avg (fun t => Real.cos (wave z t)) ≤ 1 at le
   linarith

lemma pos_wave {n : ℕ} (z : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, avg (fun t => Real.cos (wave (z i - z j) t)) := by
 let f := fun i j t => Real.cos (wave (z i - z j) t)
 have cf : ∀ i j, Continuous (f i j) := fun i j => Real.continuous_cos.comp (cw (z i - z j))
 have cs : ∀ i, Continuous (fun t => ∑ j, f i j t) :=
   fun i => continuous_finsetSum _ (fun j _ => cf i j)
 have c : Continuous (fun t => ∑ i, ∑ j, f i j t) :=
   continuous_finsetSum _ (fun i _ => cs i)
 have p : ∀ t, 0 ≤ ∑ i, ∑ j, f i j t := by
  intro t
  have H : ∀ i j, f i j t = Real.cos (wave (z i) t) * Real.cos (wave (z j) t) +
      Real.sin (wave (z i) t) * Real.sin (wave (z j) t) := by
   intro i j
   unfold f
   rw [← Real.cos_sub]
   congr 1
   simp only [wave,Complex.sub_re,Complex.sub_im]
   ring
  simp only [H,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
 have ht := av_mono (continuous_const (y:=(0:ℝ))) c p
 rw [av_const,av_sum (fun i t => ∑ j, f i j t) cs] at ht
 simp_rw [fun i => av_sum (f i) (cf i)] at ht
 exact ht
end
end Budget
open Real MeasureTheory
namespace Budget
set_option maxHeartbeats 1500000
lemma moment_linear {n : ℕ} (hn : 6 ≤ n) (z : Fin n → ℂ)
   (sep : ∀ i j, i ≠ j → 1 ≤ ‖z i - z j‖ ^ 2) :
   (59*(n:ℝ)-154)/50 ≤ ∑ i, ‖z i‖ ^ 2 := by
 classical
 have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
 have pair : ∀ i j, 59 + 95 * avg (fun t => Real.cos (wave (z i - z j) t)) ≤
       25 * ‖z i - z j‖ ^ 2 + if i=j then 154 else 0 := by
  intro i j
  by_cases he : i=j
  · subst j
    simp [wave,av_const]
    norm_num
  · rw [if_neg he,add_zero]
    exact kernel _ (sep i j he)
 have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pair i j))
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at H
 have hsum : ∑ i, ∑ j, ‖z i - z j‖ ^ 2 ≤ 2*n*∑ i, ‖z i‖ ^ 2 := by
  have he : ∀ i j, ‖z i - z j‖ ^ 2 = ‖z i‖ ^ 2 + ‖z j‖ ^ 2 -
      2*((z i).re*(z j).re+(z i).im*(z j).im) := by
   intro i j
   simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]; ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [sq_nonneg (∑ i, (z i).re),sq_nonneg (∑ i, (z i).im)]
 apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
 linarith [pos_wave z]
lemma moment {n : ℕ} (hn : 6 ≤ n) (z : Fin n → ℂ)
   (sep : ∀ i j, i ≠ j → 1 ≤ ‖z i - z j‖ ^ 2) :
   (n:ℝ)/2 + 1 ≤ ∑ i, ‖z i‖ ^ 2 := by
 have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
 linarith [moment_linear hn z sep]
end Budget
/- Four vertices: convex hull, inner products and the two long sides. -/
open Real Set
open scoped RealInnerProductSpace
namespace Budget
set_option maxHeartbeats 1500000
abbrev V := EuclideanSpace ℝ (Fin 2)
lemma dotD (x y : V) : ‖x - y‖ ^ 2 = ‖x‖^2 + ‖y‖^2 - 2*⟪x,y⟫ := by
 rw [norm_sub_sq_real]; ring

lemma polar (x : V) (hx : 1 ≤ ‖x‖) : ∃ u : V, ‖u‖ = 1 ∧ ‖x‖ • u = x := by
 have hp : 0 < ‖x‖ := by linarith
 refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
 · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
 · rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

lemma balanced {u v w z : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uz : 0 < ⟪u,z⟫) (vz : 0 < ⟪v,z⟫)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c)
    (rel : a • u + b • v + c • w = 0) :
    ⟪w,z⟫ < 0 ∧ ⟪u,w⟫ + ⟪v,w⟫ < 0 ∧ ‖u+v‖^2 ≤ -2*(⟪u,w⟫ + ⟪v,w⟫) := by
 have h := congrArg (fun x : V => ⟪x,z⟫) rel
 simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at h
 have hab : 0 < a+b := by
  by_contra! hle
  have ha0 : a=0 := by linarith
  have hb0 : b=0 := by linarith
  rw [ha0,hb0,zero_smul,zero_smul,zero_add,zero_add] at rel
  have he := congrArg norm rel
  rw [norm_smul,Real.norm_of_nonneg hc,hw,norm_zero] at he
  linarith
 have hneg : c * ⟪w,z⟫ < 0 := by
  rcases lt_or_ge 0 a with ha'|ha'
  · linarith [mul_pos ha' uz,mul_nonneg hb vz.le]
  · linarith [mul_pos (by linarith : 0 < b) vz,mul_nonneg ha uz.le]
 have hc' : 0 < c := lt_of_le_of_ne hc (by rintro rfl; simp at hneg)
 have wz : ⟪w,z⟫ < 0 := by by_contra! H; exact hneg.not_ge (mul_nonneg hc H)
 have cs : c ≤ a+b := by
  have hnorm := norm_add_le (a • u) (b • v)
  rw [eq_neg_of_add_eq_zero_left rel, norm_neg,norm_smul,norm_smul,norm_smul,
       Real.norm_of_nonneg hc,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hu,hv,hw] at hnorm
  linarith
 have huv : 0 < ‖u+v‖^2 := by
  have hn : u+v ≠ 0 := by
   intro he
   have h' := congrArg (fun x : V => ⟪x,z⟫) he
   simp only [inner_add_left,inner_zero_left] at h'
   linarith
  exact pow_pos (norm_pos_iff.mpr hn) _
 have hs := congrArg (fun x : V => ⟪u+v,x⟫) rel
 simp only [inner_add_right,real_inner_smul_right,inner_add_left,inner_zero_right,
   real_inner_self_eq_norm_sq,hu,hv,real_inner_comm u v] at hs
 have he : ‖u+v‖^2 = 2+2*⟪u,v⟫ := by rw [norm_add_sq_real,hu,hv];ring
 have main : ‖u+v‖^2 ≤ -2*(⟪u,w⟫ + ⟪v,w⟫) := by
  apply le_of_mul_le_mul_left _ hc'
  have ee : (a+b)*‖u+v‖^2 = -2*c*(⟪u,w⟫ + ⟪v,w⟫) := by rw [he];linarith
  linarith [mul_le_mul_of_nonneg_right cs huv.le]
 exact ⟨wz,by linarith,main⟩
theorem projection_finish (a b t k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (hk : k ≤ 1) (hs : 2*t < k-t)
    (ha2 : 2*(1-t) ≤ a^2) (hb2 : 2*(1+k) ≤ b^2) :
    2*Real.sqrt 2 < a+b := by
 have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
 have h1 : Real.sqrt 2 * (1-t) < a := by
  have h : (Real.sqrt 2 * (1-t))^2 < a^2 := by
   rw [mul_pow,hr]
   nlinarith [mul_pos ht (by linarith : 0 < 1-t)]
  nlinarith
 have h2 : Real.sqrt 2 * (1+t) < b := by
  have h : (Real.sqrt 2 * (1+t))^2 < b^2 := by
   rw [mul_pow,hr]
   nlinarith [mul_pos ht (by linarith : 0 < 1-t)]
  nlinarith
 linarith
lemma forceProj {u v w z : V} {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hp2 : p < 2) (hq2 : q < 2)
    (_hu : ‖z‖^2 < p*⟪u,z⟫) (hv : ‖z‖^2 < q*⟪v,z⟫)
    (hw : ⟪w,z⟫ < 0) (h : ‖u+v‖^2 ≤ -2*(⟪u,w⟫+⟪v,w⟫))
    (ha : p*r*⟪u,w⟫ - p*⟪u,z⟫ - r*⟪w,z⟫ + ‖z‖^2 < 0)
    (ht : 0 < ⟪u,w⟫) : 2*⟪u,w⟫ < -⟪v,w⟫-⟪u,w⟫ := by
 have hp' : 0 < p := by linarith
 have hv' : 0 < ⟪v,z⟫ := pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) hv) (by linarith : 0 ≤ q)
 have s : 2*⟪u,w⟫ < 2*⟪u,z⟫ - ‖z‖^2 := by
  apply lt_of_mul_lt_mul_left _ hp'.le
  linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r) hw.le,
   mul_le_mul_of_nonneg_right (show p ≤ p*r by nlinarith) ht.le,
   mul_le_mul_of_nonneg_right hp2.le (sq_nonneg ‖z‖)]
 have hsq := sq_nonneg ‖u+v-(2:ℝ) • z‖
 rw [norm_sub_sq_real,inner_add_left,real_inner_smul_right,real_inner_smul_right,
     norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hsq
 linarith [mul_lt_mul_of_pos_right hq2 hv']

lemma edge_est {p r t a : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (ht : t ≤ 1)
    (he : a^2 = p^2 + r^2 - 2*(p*r*t)) : 2*(1-t) ≤ a^2 := by
 have hpr : 1 ≤ p*r := by nlinarith
 linarith [sq_nonneg (p-r),mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr ht)]

lemma rawPair {A B C D o : V}
 (hA : 1 ≤ dist A D) (hB : 1 ≤ dist B D) (hC : 1 ≤ dist C D)
 (pa : dist A D < 2) (pc : dist C D < 2)
 (ha : ⟪A-o,D-o⟫ < 0) (hc : ⟪C-o,D-o⟫ < 0)
 (hab : ⟪A-o,B-o⟫ < 0) (hcb : ⟪C-o,B-o⟫ < 0)
 (hd : D ∈ convexHull ℝ ({A,B,C} : Set V)) :
 2*Real.sqrt 2 < dist A B + dist C B := by
 rw [convexHull_insert (Set.insert_nonempty _ _),convexHull_pair,convexJoin_singleton_left] at hd
 obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hd
 obtain ⟨hy',hd'⟩ := Set.mem_iUnion.mp hy
 obtain ⟨a,b,ha',hb',hs,hD⟩ := hd'
 obtain ⟨c,d,hc',hd'',hs',hy''⟩ := hy'
 rw [← hy''] at hD
 simp only [dist_eq_norm] at hA hB hC pa pc ⊢
 let p := ‖A-D‖
 let q := ‖C-D‖
 let r := ‖B-D‖
 let z := o-D
 obtain ⟨u,nu,eu⟩ := polar _ hA
 obtain ⟨v,nv,ev⟩ := polar _ hC
 obtain ⟨w,nw,ew⟩ := polar _ hB
 have e1 : A-o = p • u - z := by dsimp only [p,z];rw [eu];abel
 have e2 : C-o = q • v - z := by dsimp only [q,z];rw [ev];abel
 have e3 : B-o = r • w - z := by dsimp only [r,z];rw [ew];abel
 have e4 : D-o = -z := by dsimp only [z];abel
 simp only [e1,e2,e3,e4,inner_neg_right,inner_sub_left,inner_sub_right,
   real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm w z] at ha hc hab hcb
 have hu : ‖z‖^2 < p*⟪u,z⟫ := by linarith
 have hv : ‖z‖^2 < q*⟪v,z⟫ := by linarith
 have rel : (a*p) • u + (b*d*q) • v + (b*c*r) • w = 0 := by
  dsimp only [p,q,r]
  rw [mul_smul a,mul_smul (b*d),mul_smul (b*c),eu,ev,ew]
  have sum : a+b*d+b*c = 1 := by linarith [congrArg (fun x : ℝ => b*x) hs']
  calc
   _ = a • A + b • (c • B + d • C) - (a+b*d+b*c) • D := by module
   _ = 0 := by rw [hD,sum,one_smul,sub_self]
 have hpr : 1 ≤ p := hA
 have hqr : 1 ≤ q := hC
 have hrr : 1 ≤ r := hB
 have hh : 0 < a*p+b*d*q+b*c*r := by
  linarith [mul_le_mul_of_nonneg_left hpr ha',mul_le_mul_of_nonneg_left hqr (mul_nonneg hb' hd''),
    mul_le_mul_of_nonneg_left hrr (mul_nonneg hb' hc'),congrArg (fun x : ℝ => b*x) hs']
 obtain ⟨hw,hsum,hbound⟩ := balanced (z:=z) nu nv nw
    (pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) hu) (by linarith : 0 ≤ p))
    (pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) hv) (by linarith : 0 ≤ q))
    (by positivity) (by positivity) (by positivity) hh rel
 have bound : ∀ x : V, ‖x‖ = 1 → ⟪x,w⟫ ≤ 1 ∧ -⟪x,w⟫ ≤ 1 := by
  intro x hx
  have a1 := sq_nonneg ‖x-w‖
  have a2 := sq_nonneg ‖x+w‖
  rw [norm_sub_sq_real,hx,nw] at a1
  rw [norm_add_sq_real,hx,nw] at a2
  constructor <;> linarith
 have le1 : 2*(1-⟪u,w⟫) ≤ ‖A-B‖^2 := by
  apply edge_est hpr hrr (bound u nu).1
  rw [show A-B = p • u - r • w by dsimp only [p,r];rw [eu,ew];abel,
    dotD,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,nu,nw,
    Real.norm_of_nonneg (by linarith : 0 ≤ p),Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  ring
 have le2 : 2*(1-⟪v,w⟫) ≤ ‖C-B‖^2 := by
  apply edge_est hqr hrr (bound v nv).1
  rw [show C-B = q • v - r • w by dsimp only [q,r];rw [ev,ew];abel,
    dotD,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,nv,nw,
    Real.norm_of_nonneg (by linarith : 0 ≤ q),Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  ring
 by_cases ht : 0 < ⟪u,w⟫
 · exact projection_finish _ _ _ _ (norm_nonneg _) (norm_nonneg _) ht (bound v nv).2
    (forceProj hpr hqr hrr pa pc hu hv hw hbound (by linarith) ht) le1 (by linarith)
 by_cases ht' : 0 < ⟪v,w⟫
 · rw [add_comm]
   rw [add_comm u v] at hbound
   exact projection_finish _ _ _ _ (norm_nonneg _) (norm_nonneg _) ht' (bound u nu).2
    (forceProj hqr hpr hrr pc pa hv hu hw (by linarith) (by linarith) ht') le2 (by linarith)
 have h1 : Real.sqrt 2 ≤ ‖A-B‖ := (Real.sqrt_le_iff).mpr ⟨norm_nonneg _,by linarith⟩
 have h2 : Real.sqrt 2 ≤ ‖C-B‖ := (Real.sqrt_le_iff).mpr ⟨norm_nonneg _,by linarith⟩
 by_contra! h
 rw [show ‖A-B‖ = Real.sqrt 2 by linarith,Real.sq_sqrt (by norm_num)] at le1
 rw [show ‖C-B‖ = Real.sqrt 2 by linarith,Real.sq_sqrt (by norm_num)] at le2
 linarith
end Budget
open Set Real
open scoped RealInnerProductSpace
namespace Budget
set_option maxHeartbeats 3000000
lemma negseg {A B C D : V} (hab : ⟪A,B⟫ < 0) (hbc : ⟪B,C⟫ < 0)
    (hcd : ⟪C,D⟫ < 0) (hda : ⟪D,A⟫ < 0)
    {x : V} (h : x ∈ segment ℝ A C) (k : x ∈ segment ℝ B D) : False := by
 obtain ⟨a,b,ha,hb,hs,hx⟩ := h
 obtain ⟨c,d,hc,hd,hs',hy⟩ := k
 have neg : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 → c<0 → d<0 → a*c+b*d<0 := by
  intro i j m n hi hj he hm hn
  rcases hi.eq_or_lt with hz|hz
  · rw [← hz,show j=1 by linarith];linarith
  · linarith [mul_neg_of_pos_of_neg hz hm,mul_nonpos_of_nonneg_of_nonpos hj hn.le]
 have hh : ⟪x,x⟫ < 0 := by
  conv_lhs => lhs;rw [← hx]
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,← hy,
      inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right]
  rw [real_inner_comm B C,real_inner_comm D A]
  exact neg _ _ _ _ ha hb hs (neg _ _ _ _ hc hd hs' hab hda) (neg _ _ _ _ hc hd hs' hbc hcd)
 rw [real_inner_self_eq_norm_sq] at hh
 exact (sq_nonneg _).not_gt hh

lemma inside (A B C D : V)
 (h1 : ∀ x, x ∈ segment ℝ A B → x ∈ segment ℝ C D → False)
 (h2 : ∀ x, x ∈ segment ℝ B C → x ∈ segment ℝ D A → False)
 (h3 : ∀ x, x ∈ segment ℝ A C → x ∈ segment ℝ B D → False) :
 D ∈ convexHull ℝ ({A,B,C} : Set V) ∨ A ∈ convexHull ℝ ({B,C,D} : Set V) ∨
 B ∈ convexHull ℝ ({C,D,A} : Set V) ∨ C ∈ convexHull ℝ ({D,A,B} : Set V) := by
 let f : Fin 4 → V := ![A,B,C,D]
 have hn : ¬ AffineIndependent ℝ f := by
  intro h
  have hc := h.card_le_finrank_succ.trans (Nat.add_le_add_right (vectorSpan ℝ (Set.range f)).finrank_le 1)
  norm_num [V] at hc
 obtain ⟨I,x,hx,hy⟩ := Convex.radon_partition hn
 classical
 have split : I = (∅ : Set (Fin 4)) ∨
    I = ({0} : Set (Fin 4)) ∨
    I = ({1} : Set (Fin 4)) ∨
    I = ({2} : Set (Fin 4)) ∨
    I = ({3} : Set (Fin 4)) ∨
    I = ({0,1} : Set (Fin 4)) ∨
    I = ({0,2} : Set (Fin 4)) ∨
    I = ({0,3} : Set (Fin 4)) ∨
    I = ({1,2} : Set (Fin 4)) ∨
    I = ({1,3} : Set (Fin 4)) ∨
    I = ({2,3} : Set (Fin 4)) ∨
    I = ({0,1,2} : Set (Fin 4)) ∨
    I = ({0,1,3} : Set (Fin 4)) ∨
    I = ({0,2,3} : Set (Fin 4)) ∨
    I = ({1,2,3} : Set (Fin 4)) ∨
    I = ({0,1,2,3} : Set (Fin 4)) := by
  have ex : ∀ J : Finset (Fin 4), J = (∅ : Finset (Fin 4)) ∨
    J = ({0} : Finset (Fin 4)) ∨
    J = ({1} : Finset (Fin 4)) ∨
    J = ({2} : Finset (Fin 4)) ∨
    J = ({3} : Finset (Fin 4)) ∨
    J = ({0,1} : Finset (Fin 4)) ∨
    J = ({0,2} : Finset (Fin 4)) ∨
    J = ({0,3} : Finset (Fin 4)) ∨
    J = ({1,2} : Finset (Fin 4)) ∨
    J = ({1,3} : Finset (Fin 4)) ∨
    J = ({2,3} : Finset (Fin 4)) ∨
    J = ({0,1,2} : Finset (Fin 4)) ∨
    J = ({0,1,3} : Finset (Fin 4)) ∨
    J = ({0,2,3} : Finset (Fin 4)) ∨
    J = ({1,2,3} : Finset (Fin 4)) ∨
    J = ({0,1,2,3} : Finset (Fin 4)) := by decide
  simp only [← Set.toFinset_inj,Set.toFinset_insert,Set.toFinset_singleton,Set.toFinset_empty]
  exact ex I.toFinset
 rcases split with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
 · rw [h] at hx hy
   rw [show (∅ : Set (Fin 4))ᶜ = ({0,1,2,3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_empty,convexHull_empty,Set.notMem_empty] at hx
 · rw [h] at hx hy
   rw [show ({0} : Set (Fin 4))ᶜ = ({1,2,3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   right;left
   rw [hx] at hy
   exact hy
 · rw [h] at hx hy
   rw [show ({1} : Set (Fin 4))ᶜ = ({0,2,3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   right;right;left
   rw [hx] at hy
   rw [show ({C,D,A} : Set V) = {A,C,D} by ext z; simp; tauto]
   exact hy
 · rw [h] at hx hy
   rw [show ({2} : Set (Fin 4))ᶜ = ({0,1,3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   right;right;right
   rw [hx] at hy
   rw [show ({D,A,B} : Set V) = {A,B,D} by ext z; simp; tauto]
   exact hy
 · rw [h] at hx hy
   rw [show ({3} : Set (Fin 4))ᶜ = ({0,1,2} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   left
   rw [hx] at hy
   exact hy
 · rw [h] at hx hy
   rw [show ({0,1} : Set (Fin 4))ᶜ = ({2,3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_pair] at hx hy
   exact False.elim (h1 x hx hy)
 · rw [h] at hx hy
   rw [show ({0,2} : Set (Fin 4))ᶜ = ({1,3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_pair] at hx hy
   exact False.elim (h3 x hx hy)
 · rw [h] at hx hy
   rw [show ({0,3} : Set (Fin 4))ᶜ = ({1,2} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_pair] at hx hy
   exact False.elim (h2 x hy (by rw [segment_symm];exact hx))
 · rw [h] at hx hy
   rw [show ({1,2} : Set (Fin 4))ᶜ = ({0,3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_pair] at hx hy
   exact False.elim (h2 x hx (by rw [segment_symm];exact hy))
 · rw [h] at hx hy
   rw [show ({1,3} : Set (Fin 4))ᶜ = ({0,2} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_pair] at hx hy
   exact False.elim (h3 x hy hx)
 · rw [h] at hx hy
   rw [show ({2,3} : Set (Fin 4))ᶜ = ({0,1} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_pair] at hx hy
   exact False.elim (h1 x hy hx)
 · rw [h] at hx hy
   rw [show ({0,1,2} : Set (Fin 4))ᶜ = ({3} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   left
   rw [hy] at hx
   exact hx
 · rw [h] at hx hy
   rw [show ({0,1,3} : Set (Fin 4))ᶜ = ({2} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   right;right;right
   rw [hy] at hx
   rw [show ({D,A,B} : Set V) = {A,B,D} by ext z; simp; tauto]
   exact hx
 · rw [h] at hx hy
   rw [show ({0,2,3} : Set (Fin 4))ᶜ = ({1} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   right;right;left
   rw [hy] at hx
   rw [show ({C,D,A} : Set V) = {A,C,D} by ext z; simp; tauto]
   exact hx
 · rw [h] at hx hy
   rw [show ({1,2,3} : Set (Fin 4))ᶜ = ({0} : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_insert_eq,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hx hy
   right;left
   rw [hy] at hx
   exact hx
 · rw [h] at hx hy
   rw [show ({0,1,2,3} : Set (Fin 4))ᶜ = (∅ : Set (Fin 4)) by ext i;fin_cases i <;> simp] at hy
   simp only [Set.image_empty,convexHull_empty,Set.notMem_empty] at hy
end Budget
open Set Real
open scoped RealInnerProductSpace
namespace Budget
set_option maxHeartbeats 3000000
def dual (a b c d : ℝ) : Prop :=
  6 < a^2+b^2+c^2+d^2 ∧ 2+2*Real.sqrt 2 < a+b+c+d

lemma corner {A B C D : V}
 (hA : 1 ≤ dist A D) (hB : 1 ≤ dist B D) (hC : 1 ≤ dist C D)
 (hAB : 1 ≤ dist A B) (hBC : 1 ≤ dist B C)
 (ha : ⟪D,A⟫ < 0) (hc : ⟪C,D⟫ < 0)
 (hab : ⟪A,B⟫ < 0) (hcb : ⟪B,C⟫ < 0)
 (hd : D ∈ convexHull ℝ ({A,B,C} : Set V)) :
 dual (dist A B) (dist B C) (dist C D) (dist D A) := by
 unfold dual
 rw [dist_comm D A]
 have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
 by_cases h : dist A D < 2 ∧ dist C D < 2
 · have he := rawPair (o:=0) hA hB hC h.1 h.2
     (by simpa only [sub_zero, real_inner_comm A D] using ha)
     (by simpa only [sub_zero] using hc)
     (by simpa only [sub_zero] using hab)
     (by simpa only [sub_zero, real_inner_comm C B] using hcb) hd
   rw [dist_comm C B] at he
   have hsq := pow_lt_pow_left₀ he (by positivity) (show (2:ℕ) ≠ 0 by decide)
   constructor
   · nlinarith [sq_nonneg (dist A B-dist B C)]
   · linarith
 · have hr : Real.sqrt 2 < 3/2 := by nlinarith
   push Not at h
   rcases lt_or_ge (dist A D) 2 with h'|h'
   · specialize h h'
     constructor <;> nlinarith
   · constructor <;> nlinarith

lemma quad (A B C D : V)
 (ab : 1 ≤ dist A B) (bc : 1 ≤ dist B C) (cd : 1 ≤ dist C D)
 (da : 1 ≤ dist D A) (ac : 1 ≤ dist A C) (bd : 1 ≤ dist B D)
 (ha : ⟪A,B⟫ < 0) (hb : ⟪B,C⟫ < 0) (hc : ⟪C,D⟫ < 0) (hd : ⟪D,A⟫ < 0)
 (h1 : ∀ x, x ∈ segment ℝ A B → x ∈ segment ℝ C D → False)
 (h2 : ∀ x, x ∈ segment ℝ B C → x ∈ segment ℝ D A → False) :
 dual (dist A B) (dist B C) (dist C D) (dist D A) := by
 have ad : 1 ≤ dist A D := by rw [dist_comm];exact da
 have ba : 1 ≤ dist B A := by rw [dist_comm];exact ab
 have cb : 1 ≤ dist C B := by rw [dist_comm];exact bc
 have dc : 1 ≤ dist D C := by rw [dist_comm];exact cd
 have ca : 1 ≤ dist C A := by rw [dist_comm];exact ac
 have db : 1 ≤ dist D B := by rw [dist_comm];exact bd
 rcases inside A B C D h1 h2 (fun _ => negseg ha hb hc hd) with h|h|h|h
 · exact corner ad bd cd ab bc hd hc ha hb h
 · have H := corner ba ca da bc cd ha hd hb hc h
   unfold dual at H ⊢
   constructor <;> linarith [H.1,H.2]
 · have H := corner cb db ab cd da hb ha hc hd h
   unfold dual at H ⊢
   constructor <;> linarith [H.1,H.2]
 · have H := corner dc ac bc da ab hc hb hd ha h
   unfold dual at H ⊢
   constructor <;> linarith [H.1,H.2]
end Budget
/- Alternating matchings and the passage back to arbitrary scale. -/
open Real Set
open scoped RealInnerProductSpace
namespace Budget
set_option maxHeartbeats 2000000
private lemma excess {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, 1 ≤ f i) (hs : (s.card:ℝ) + 1 < ∑ i ∈ s, f i ^ 2) :
    (s.card:ℝ) + (Real.sqrt 2 - 1) < ∑ i ∈ s, f i := by
 let x := fun i => f i - 1
 have hx : ∀ i, 0 ≤ x i := fun i => sub_nonneg.mpr (hf i)
 let X := ∑ i ∈ s, x i
 have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hx i
 have hh : ∑ i ∈ s, x i ^ 2 ≤ X ^ 2 := by
  calc
   _ ≤ ∑ i ∈ s, x i * X := Finset.sum_le_sum fun i hi => by
     rw [sq]
     exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=x) (fun j _ => hx j) hi) (hx i)
   _ = _ := by rw [← Finset.sum_mul, sq]
 have e : (∑ i ∈ s, f i ^ 2) = (s.card:ℝ) + 2 * X + ∑ i ∈ s, x i ^ 2 := by
  calc
   _ = ∑ i ∈ s, ((1:ℝ) + 2 * x i + x i ^ 2) := Finset.sum_congr rfl fun i _ => by
    dsimp [x]; ring
   _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,X]
 have ee : X = (∑ i ∈ s, f i) - s.card := by simp [X,x,Finset.sum_sub_distrib]
 have h : Real.sqrt 2 < 1+X := (Real.sqrt_lt' (by linarith : 0 < 1+X)).mpr (by linarith)
 linarith

private lemma val_rot {n : ℕ} (i : Fin n) :
  (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
 cases n with
 | zero => exact Fin.elim0 i
 | succ m =>
  by_cases h : i.val + 1 = m + 1
  · have hi : i = Fin.last m := Fin.ext (by simp [Fin.val_last];omega)
    rw [if_pos h,hi,finRotate_last];rfl
  · rw [if_neg h]
    have hlt : i.val < m := by omega
    have hrot := finRotate_of_lt hlt
    simp [hrot]
lemma alternating {n : ℕ} (hn : 6 ≤ n) (he : Even n) (f g : Fin n → ℝ)
    (hf : ∀ i, 1 ≤ f i) (h : ∀ i, g i + g (finRotate n i) < f i ^ 2)
    (hm : (n:ℝ)/2 + 1 ≤ ∑ i, g i) :
    (n:ℝ)+2 < ∑ i, f i ^ 2 ∧ (n:ℝ)+2*(Real.sqrt 2-1) < ∑ i, f i := by
 let S := Finset.univ.filter (fun i : Fin n => i.val % 2 = 0)
 let T := Finset.univ.filter (fun i : Fin n => ¬ i.val % 2 = 0)
 have hp : ∀ i : Fin n, i ∈ S ↔ finRotate n i ∈ T := by
  intro i
  simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and,val_rot]
  obtain ⟨k,hk⟩ := he
  split_ifs <;> omega
 have hq : ∀ i : Fin n, i ∈ T ↔ finRotate n i ∈ S := by
  intro i
  have hh := hp i
  simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hh ⊢
  tauto
 have turn : ∀ (s t : Finset (Fin n)), (∀ i, i ∈ s ↔ finRotate n i ∈ t) →
    ∀ a : Fin n → ℝ, (∑ i ∈ s, a (finRotate n i)) = ∑ j ∈ t, a j := by
  intro s t H a
  refine Finset.sum_bij (fun i _ => finRotate n i) (fun i hi => (H i).mp hi)
    (fun _ _ _ _ hij => (finRotate n).injective hij) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i,rfl⟩ := (finRotate n).surjective j
  exact ⟨i,(H i).mpr hj,rfl⟩
 have split : ∀ a : Fin n → ℝ, (∑ i ∈ S, a i) + (∑ i ∈ T, a i) = ∑ i, a i :=
   fun a => Finset.sum_filter_add_sum_filter_not _ _ a
 have hc := turn S T hp (fun _ => 1)
 have hd := split (fun _ => 1)
 simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at hc hd
 have hnn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
 have hS : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ)< S.card by linarith))
 have hT : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ)< T.card by linarith))
 have eS := Finset.sum_lt_sum_of_nonempty hS (fun i _ => h i)
 have eT := Finset.sum_lt_sum_of_nonempty hT (fun i _ => h i)
 rw [Finset.sum_add_distrib,turn S T hp g,split g] at eS
 rw [Finset.sum_add_distrib,turn T S hq g,add_comm,split g] at eT
 constructor
 · linarith [split (fun i => f i ^ 2)]
 · linarith [split f,excess S f hf (by linarith),excess T f hf (by linarith)]

noncomputable def cost {n : ℕ} (v : Fin n → V) (i : Fin n) := dist (v i) (v (finRotate n i))
def clean {n : ℕ} (v : Fin n → V) : Prop :=
 ∀ i j, i ≠ j → finRotate n i ≠ j → i ≠ finRotate n j →
    ∀ x, x ∈ segment ℝ (v i) (v (finRotate n i)) →
      x ∈ segment ℝ (v j) (v (finRotate n j)) → False
noncomputable def coord (x : V) : ℂ := ⟨x 0,x 1⟩
lemma coord_norm (x : V) : ‖coord x‖ = ‖x‖ := by
 rw [EuclideanSpace.norm_eq,Complex.norm_def,Complex.normSq_apply]
 congr 1
 simp [coord,Fin.sum_univ_two,Real.norm_eq_abs,sq]

lemma total_excess {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, 1 ≤ f i) (B : ℝ) (hs : B < ∑ i ∈ s, f i ^ 2) :
    (s.card:ℝ) + (Real.sqrt (B - s.card + 1) - 1) < ∑ i ∈ s, f i := by
 let x := fun i => f i - 1
 have hx : ∀ i, 0 ≤ x i := fun i => sub_nonneg.mpr (hf i)
 let X := ∑ i ∈ s, x i
 have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hx i
 have hh : ∑ i ∈ s, x i ^ 2 ≤ X ^ 2 := by
  calc
   _ ≤ ∑ i ∈ s, x i * X := Finset.sum_le_sum fun i hi => by
     rw [sq]
     exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=x) (fun j _ => hx j) hi) (hx i)
   _ = _ := by rw [← Finset.sum_mul, sq]
 have e : (∑ i ∈ s, f i ^ 2) = (s.card:ℝ) + 2 * X + ∑ i ∈ s, x i ^ 2 := by
  calc
   _ = ∑ i ∈ s, ((1:ℝ) + 2 * x i + x i ^ 2) := Finset.sum_congr rfl fun i _ => by
    dsimp [x]; ring
   _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,X]
 have ee : X = (∑ i ∈ s, f i) - s.card := by simp [X,x,Finset.sum_sub_distrib]
 have h : Real.sqrt (B - s.card + 1) < 1+X := (Real.sqrt_lt' (by linarith : 0 < 1+X)).mpr (by linarith)
 linarith


/-- For at least seven points we retain the full moment estimate.
This part uses neither simplicity nor parity. -/
lemma large_unit {n : ℕ} (hn : 7 ≤ n) (v : Fin n → V)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j))
    (ha : ∀ i, ‖v i‖ ^ 2 + ‖v (finRotate n i)‖ ^ 2 < cost v i ^ 2) :
    (59*(n:ℝ)-154)/25 < ∑ i, cost v i ^ 2 ∧
    (n:ℝ)-1+Real.sqrt ((34*(n:ℝ)-129)/25) < ∑ i, cost v i := by
 have hn' : 6 ≤ n := by omega
 let _ : NeZero n := ⟨by omega⟩
 have hm := moment_linear hn' (fun i => coord (v i)) (by
  intro i j hij
  have H : coord (v i) - coord (v j) = coord (v i - v j) := by
    apply Complex.ext <;> simp [coord]
  rw [H,coord_norm,← dist_eq_norm]
  nlinarith [hsep i j hij])
 simp only [coord_norm] at hm
 have hf : ∀ i, 1 ≤ cost v i := by
   intro i
   apply hsep
   intro h
   have hv := congrArg Fin.val h
   rw [val_rot] at hv
   have := i.isLt
   split_ifs at hv <;> omega
 have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ha i)
 rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) (fun i => ‖v i‖ ^ 2)] at h
 have hE : (59*(n:ℝ)-154)/25 < ∑ i, cost v i ^ 2 := by linarith
 have hP := total_excess Finset.univ (cost v) hf _ hE
 simp only [Finset.card_univ,Fintype.card_fin] at hP
 rw [show (59*(n:ℝ)-154)/25 - n + 1 = (34*(n:ℝ)-129)/25 by ring] at hP
 exact ⟨hE,by linarith⟩

theorem large_bounds {n : ℕ} (hn : 7 ≤ n) (v : Fin n → V)
    (O : V) (δ : ℝ) (hd : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : ∀ i, dist (v i) O ^ 2 + dist (v (finRotate n i)) O ^ 2 < cost v i ^ 2) :
    ((59*(n:ℝ)-154)/25)*δ^2 < ∑ i, cost v i ^ 2 ∧
    ((n:ℝ)-1+Real.sqrt ((34*(n:ℝ)-129)/25))*δ < ∑ i, cost v i := by
 let F : V → V := fun x => δ⁻¹ • (x-O)
 have hf : ∀ a b, dist (F a) (F b) = δ⁻¹ * dist a b := by
  intro a b
  simp only [F,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)]
 have edge : ∀ i, cost (fun i => F (v i)) i = δ⁻¹ * cost v i := fun i => hf _ _
 have r : ∀ i, ‖F (v i)‖ = δ⁻¹ * dist (v i) O := by
  intro i
  simp only [F,dist_eq_norm,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)]
 have hh := large_unit hn (fun i => F (v i)) (by
    intro i j hij
    rw [hf]
    simpa [hd.ne'] using mul_le_mul_of_nonneg_left (hsep i j hij) (show 0 ≤ δ⁻¹ by positivity))
    (by
     intro i
     rw [edge,r,r,mul_pow,mul_pow,mul_pow,← mul_add]
     exact mul_lt_mul_of_pos_left (ha i) (by positivity))
 simp only [edge,mul_pow,← Finset.mul_sum] at hh
 constructor
 · have H := hh.1
   rw [inv_pow,inv_mul_eq_div] at H
   exact (lt_div_iff₀ (by positivity : 0 < δ^2)).mp H
 · have H := hh.2
   rw [inv_mul_eq_div] at H
   exact (lt_div_iff₀ hd).mp H
lemma normalized {n : ℕ} (hn : 3 ≤ n) (he : Even n) (v : Fin n → V)
    (hs : n = 4 → clean v)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j))
    (ha : ∀ i, ‖v i‖ ^ 2 + ‖v (finRotate n i)‖ ^ 2 < cost v i ^ 2) :
    (n:ℝ)+2 < ∑ i, cost v i ^ 2 ∧ (n:ℝ)+2*(Real.sqrt 2-1) < ∑ i, cost v i := by
 by_cases hn' : 6 ≤ n
 · have hm := moment hn' (fun i => coord (v i)) (by
    intro i j hij
    have H : coord (v i) - coord (v j) = coord (v i - v j) := by
      apply Complex.ext <;> simp [coord]
    rw [H,coord_norm,← dist_eq_norm]
    nlinarith [hsep i j hij])
   simp only [coord_norm] at hm
   apply alternating hn' he _ (fun i => ‖v i‖ ^ 2) _ ha hm
   intro i
   apply hsep
   intro h
   have hv := congrArg Fin.val h
   rw [val_rot] at hv
   have := i.isLt
   split_ifs at hv <;> omega
 have h4 : n = 4 := by obtain ⟨k,hk⟩ := he;omega
 subst n
 specialize hs rfl
 have H : ∀ i, ⟪v i,v (finRotate 4 i)⟫ < 0 := by
  intro i
  have hh := ha i
  rw [cost,dist_eq_norm,dotD] at hh
  linarith
 have he4 := quad (v 0) (v 1) (v 2) (v 3)
    (hsep 0 1 (by decide)) (hsep 1 2 (by decide)) (hsep 2 3 (by decide))
    (hsep 3 0 (by decide)) (hsep 0 2 (by decide)) (hsep 1 3 (by decide))
    (H 0) (H 1) (H 2) (H 3)
    (hs 0 2 (by decide) (by decide) (by decide)) (hs 1 3 (by decide) (by decide) (by decide))
 rw [Fin.sum_univ_four,Fin.sum_univ_four]
 unfold dual at he4
 norm_num only [Nat.cast_ofNat]
 change (6:ℝ) < dist (v 0) (v 1)^2 + dist (v 1) (v 2)^2 + dist (v 2) (v 3)^2 +
   dist (v 3) (v 0)^2 ∧ 4+2*(Real.sqrt 2-1) <
   dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 2) (v 3) + dist (v 3) (v 0)
 constructor <;> linarith [he4.1,he4.2]

theorem totals {n : ℕ} (hn : 3 ≤ n) (he : Even n) (v : Fin n → V)
    (hs : n = 4 → clean v) (O : V) (δ : ℝ) (hd : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : ∀ i, dist (v i) O ^ 2 + dist (v (finRotate n i)) O ^ 2 < cost v i ^ 2) :
    ((n:ℝ)+2)*δ^2 < ∑ i, cost v i ^ 2 ∧
    ((n:ℝ)+2*Real.sqrt 2-2)*δ < ∑ i, cost v i := by
 let F : V → V := fun x => δ⁻¹ • (x-O)
 have hf : ∀ a b, dist (F a) (F b) = δ⁻¹ * dist a b := by
  intro a b
  simp only [F,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)]
 have fi : Function.Injective F := by
  intro a b h
  have hh := hf a b
  rw [h,dist_self] at hh
  exact dist_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by positivity))
 have seg : ∀ a b x, x ∈ segment ℝ (F a) (F b) → ∃ y ∈ segment ℝ a b, F y = x := by
  rintro a b x ⟨u,w,hu,hw,hh,rfl⟩
  refine ⟨u • a+w • b,⟨u,w,hu,hw,hh,rfl⟩,?_⟩
  dsimp only [F]
  calc
   _ = δ⁻¹ • (u • a + w • b - (u+w) • O) := by rw [hh,one_smul]
   _ = _ := by module
 have hclean : n = 4 → clean (fun i => F (v i)) := by
  intro h4 i j h1 h2 h3 x hx hy
  obtain ⟨p,hp,rfl⟩ := seg _ _ _ hx
  obtain ⟨q,hq,h⟩ := seg _ _ _ hy
  rw [fi h] at hq
  exact hs h4 i j h1 h2 h3 p hp hq
 have edge : ∀ i, cost (fun i => F (v i)) i = δ⁻¹ * cost v i := fun i => hf _ _
 have r : ∀ i, ‖F (v i)‖ = δ⁻¹ * dist (v i) O := by
  intro i
  simp only [F,dist_eq_norm,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)]
 have hh := normalized hn he _ hclean (by
    intro i j hij
    rw [hf]
    simpa [hd.ne'] using mul_le_mul_of_nonneg_left (hsep i j hij) (show 0 ≤ δ⁻¹ by positivity))
    (by
     intro i
     rw [edge,r,r,mul_pow,mul_pow,mul_pow,← mul_add]
     exact mul_lt_mul_of_pos_left (ha i) (by positivity))
 simp only [edge,mul_pow,← Finset.mul_sum] at hh
 constructor
 · have H := hh.1
   rw [inv_pow,inv_mul_eq_div] at H
   exact (lt_div_iff₀ (by positivity : 0 < δ^2)).mp H
 · have H := hh.2
   rw [inv_mul_eq_div] at H
   rw [show (n:ℝ)+2*Real.sqrt 2-2 = n+2*(Real.sqrt 2-1) by ring]
   exact (lt_div_iff₀ hd).mp H
end Budget
#print axioms Budget.totals
namespace Budget
open OMA.S_mo_481323
/-- Both optimal strict lower bounds for every even simple polygon.
δ can be any positive lower bound on all pairwise distances. -/
theorem even_polygon_bounds {n : ℕ} (hn : 3 ≤ n) (he : Even n) (v : Fin n → Plane)
    (hi : Function.Injective v)
    (hs : ∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j)
    (O : Plane) (δ : ℝ) (hd : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : ∀ i, dist (v i) O ^ 2 + dist (v (finRotate n i)) O ^ 2 <
      dist (v i) (v (finRotate n i)) ^ 2) :
    ((n:ℝ)+2)*δ^2 < ∑ i, dist (v i) (v (finRotate n i)) ^ 2 ∧
    ((n:ℝ)+2*Real.sqrt 2-2)*δ < ∑ i, dist (v i) (v (finRotate n i)) := by
 refine totals hn he v ?_ O δ hd hsep ha
 intro _ i j hij hr hl x hx hy
 have h := hs i j hij ⟨hx,hy⟩
 simp only [endpoints,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at h
 rcases h with ⟨h|h,k|k⟩
 · exact hij (hi (h.symm.trans k))
 · exact hl (hi (h.symm.trans k))
 · exact hr (hi (h.symm.trans k))
 · exact hij ((finRotate n).injective (hi (h.symm.trans k)))

/-- Either total budget forces odd parity, including at the threshold. -/
theorem odd_of_either_budget {n : ℕ} (hn : 3 ≤ n) (v : Fin n → Plane)
    (hi : Function.Injective v)
    (hs : ∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j)
    (O : Plane) (δ : ℝ) (hd : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : ∀ i, dist (v i) O ^ 2 + dist (v (finRotate n i)) O ^ 2 <
      dist (v i) (v (finRotate n i)) ^ 2)
    (hbudget : (∑ i, dist (v i) (v (finRotate n i)) ^ 2) ≤ ((n:ℝ)+2)*δ^2 ∨
      (∑ i, dist (v i) (v (finRotate n i))) ≤ ((n:ℝ)+2*Real.sqrt 2-2)*δ) : Odd n := by
 rcases Nat.even_or_odd n with he | ho
 · obtain ⟨h₁,h₂⟩ := even_polygon_bounds hn he v hi hs O δ hd hsep ha
   exact (hbudget.elim h₁.not_ge h₂.not_ge).elim
 · exact ho
end Budget
#print axioms Budget.moment
#print axioms Budget.quad
#print axioms Budget.even_polygon_bounds
#print axioms Budget.odd_of_either_budget


namespace Budget
open OMA.S_mo_481323
/-- From six vertices onward the bounds hold for any cyclic order, even with crossings. -/
theorem six_or_more {n : ℕ} (hn : 6 ≤ n) (v : Fin n → Plane)
    (O : Plane) (δ : ℝ) (hd : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : ∀ i, dist (v i) O ^ 2 + dist (v (finRotate n i)) O ^ 2 <
      dist (v i) (v (finRotate n i)) ^ 2) :
    ((n:ℝ)+2)*δ^2 < ∑ i, dist (v i) (v (finRotate n i)) ^ 2 ∧
    ((n:ℝ)+2*Real.sqrt 2-2)*δ < ∑ i, dist (v i) (v (finRotate n i)) := by
 by_cases h6 : n = 6
 · exact totals (by omega) (by exact ⟨3,by omega⟩) v (by intro h; omega) O δ hd hsep ha
 have h7 : 7 ≤ n := by omega
 have h7' : 7 ≤ (n:ℝ) := by exact_mod_cast h7
 obtain ⟨hE,hP⟩ := large_bounds h7 v O δ hd hsep ha
 have hr : 2 ≤ Real.sqrt ((34*(n:ℝ)-129)/25) :=
   (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
 have hs2 : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
 constructor
 · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)) hE
 · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hd.le) hP

/-- The two budgets exclude every size except three and five. -/
theorem triangle_or_pentagon {n : ℕ} (hn : 3 ≤ n) (v : Fin n → Plane)
    (hi : Function.Injective v)
    (hs : ∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j)
    (O : Plane) (δ : ℝ) (hd : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : ∀ i, dist (v i) O ^ 2 + dist (v (finRotate n i)) O ^ 2 <
      dist (v i) (v (finRotate n i)) ^ 2)
    (hbudget : (∑ i, dist (v i) (v (finRotate n i)) ^ 2) ≤ ((n:ℝ)+2)*δ^2 ∨
      (∑ i, dist (v i) (v (finRotate n i))) ≤ ((n:ℝ)+2*Real.sqrt 2-2)*δ) : n = 3 ∨ n = 5 := by
 have ho := odd_of_either_budget hn v hi hs O δ hd hsep ha hbudget
 by_contra! h
 obtain ⟨k,hk⟩ := ho
 obtain ⟨hE,hP⟩ := six_or_more (by omega) v O δ hd hsep ha
 exact hbudget.elim hE.not_ge hP.not_ge
end Budget
#print axioms Budget.large_bounds
#print axioms Budget.six_or_more
#print axioms Budget.triangle_or_pentagon



namespace Budget
open Finset
set_option maxHeartbeats 1500000
/-- Each ordered distinct pair survives exactly m-2 deletions. -/
lemma erase_pairs {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ)
    (diag : ∀ i, f i i = 0) :
    (∑ k ∈ s, ∑ i ∈ s.erase k, ∑ j ∈ s.erase k, f i j) =
    ((s.card:ℝ)-2)*(∑ i ∈ s, ∑ j ∈ s, f i j) := by
 have rem : ∀ (k : Fin n), k ∈ s → ∀ g : Fin n → ℝ,
     (∑ i ∈ s.erase k, g i) = (∑ i ∈ s, g i) - g k := by
   intro k hk g
   exact eq_sub_of_add_eq (sum_erase_add _ _ hk)
 have one : ∀ k ∈ s, (∑ i ∈ s.erase k, ∑ j ∈ s.erase k, f i j) =
      (∑ i ∈ s, ∑ j ∈ s, f i j) - (∑ i ∈ s, f i k) - ∑ j ∈ s, f k j := by
   intro k hk
   rw [rem k hk]
   simp only [rem k hk,sum_sub_distrib,diag,sub_zero]
 rw [sum_congr rfl one,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    sum_comm (s:=s) (t:=s) (f:=fun k i => f i k)]
 ring

/-- Graham–Sloane's five-point inequality is an explicit hypothesis
in this alternative argument. The main classification does not require it. -/
lemma lift_five {n : ℕ} (f : Fin n → Fin n → ℝ) (diag : ∀ i, f i i = 0)
    (five : ∀ t : Finset (Fin n), t.card = 5 → 34 ≤ ∑ i ∈ t, ∑ j ∈ t, f i j)
    (s : Finset (Fin n)) (hs : 5 ≤ s.card) :
    17/10 * (s.card:ℝ) * (s.card-1:ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, f i j := by
 induction s using Finset.strongInductionOn
 rename_i s ih
 by_cases he : s.card = 5
 · have h := five s he
   rw [he]; norm_num; linarith
 have h6 : 6 ≤ (s.card:ℝ) := by exact_mod_cast (show 6 ≤ s.card by omega)
 have hl : ∀ k ∈ s, 17/10 * ((s.card:ℝ)-1) * (s.card-2:ℝ) ≤
      ∑ i ∈ s.erase k, ∑ j ∈ s.erase k, f i j := by
   intro k hk
   have hc := Finset.card_erase_add_one hk
   have ht := ih (s.erase k) (Finset.erase_ssubset hk) (by omega)
   have hh : ((s.erase k).card:ℝ) + 1 = s.card := by exact_mod_cast hc
   rw [show ((s.erase k).card:ℝ) = s.card-1 by linarith,
     show (s.card:ℝ)-1-1 = s.card-2 by ring] at ht
   exact ht
 have h := sum_le_sum hl
 rw [erase_pairs s f diag,sum_const,nsmul_eq_mul] at h
 apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.card-2 by linarith)
 linarith

open scoped RealInnerProductSpace
/-- A local five-point certificate suffices. Distances are counted in both directions. -/
theorem bounds_of_five {n : ℕ} (hn : 5 ≤ n) (v : Fin n → V)
    (five : ∀ t : Finset (Fin n), t.card = 5 →
       34 ≤ ∑ i ∈ t, ∑ j ∈ t, dist (v i) (v j) ^ 2)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j))
    (ha : ∀ i, ‖v i‖ ^ 2 + ‖v (finRotate n i)‖ ^ 2 < cost v i ^ 2) :
    17*((n:ℝ)-1)/10 < ∑ i, cost v i ^ 2 ∧
    (n:ℝ)-1+Real.sqrt (7*((n:ℝ)-1)/10) < ∑ i, cost v i := by
 let _ : NeZero n := ⟨by omega⟩
 have lo := lift_five (fun i j => dist (v i) (v j)^2) (by simp) five univ (by simpa)
 simp only [card_univ,Fintype.card_fin] at lo
 have hi : ∑ i, ∑ j, dist (v i) (v j) ^ 2 ≤ 2*n*∑ i, ‖v i‖ ^ 2 := by
   simp only [dist_eq_norm,dotD,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
     ← inner_sum,← sum_inner,real_inner_self_eq_norm_sq,
     sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   linarith [sq_nonneg ‖∑ i, v i‖]
 have hm : 17*((n:ℝ)-1)/10 ≤ 2*∑ i, ‖v i‖ ^ 2 := by
   apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
   linarith
 have hf : ∀ i, 1 ≤ cost v i := by
   intro i
   apply hsep
   intro h
   have hv := congrArg Fin.val h
   rw [val_rot] at hv
   have := i.isLt
   split_ifs at hv <;> omega
 have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ha i)
 rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) (fun i => ‖v i‖ ^ 2)] at h
 have hE : 17*((n:ℝ)-1)/10 < ∑ i, cost v i ^ 2 := by linarith
 have hP := total_excess Finset.univ (cost v) hf _ hE
 simp only [Finset.card_univ,Fintype.card_fin] at hP
 rw [show 17*((n:ℝ)-1)/10 - n + 1 = 7*((n:ℝ)-1)/10 by ring] at hP
 exact ⟨hE,by linarith⟩


end Budget
#print axioms Budget.lift_five
#print axioms Budget.bounds_of_five

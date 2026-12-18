import Many
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
abbrev I := Fin 5
abbrev N := finRotate 5
variable {φ s : ℝ} {v : I → V}
def arg (x : V) := Complex.arg (Budget.coord x)
def turn (x y : V) := arg x - arg y - π

lemma cosine {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    cos (turn x y) * (‖x‖*‖y‖) = -⟪x,y⟫ := by
 have nz : ∀ z : V, z ≠ 0 → Budget.coord z ≠ 0 := by
   intro z hz h
   have e := Budget.coord_norm z
   rw [h,norm_zero] at e
   exact hz (norm_eq_zero.mp e.symm)
 unfold turn arg
 rw [Real.cos_sub_pi,Real.cos_sub,Complex.cos_arg (nz _ hx),Complex.cos_arg (nz _ hy),
   Complex.sin_arg,Complex.sin_arg,Budget.coord_norm,Budget.coord_norm]
 rw [EuclideanSpace.inner_eq_star_dotProduct]
 simp [dotProduct,Fin.sum_univ_two,Budget.coord]
 field_simp [norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hy]

lemma wrap (x : ℝ) (hp : 0 < φ) (hu : φ ≤ π/2) (h : cos φ < cos x) :
    ∃ t : ℝ, |t| < φ ∧ cos t = cos x ∧ ∃ k : ℤ, t = x + k*(2*π) := by
 let a := Real.arccos (cos x)
 have e : cos a = cos x := Real.cos_arccos (neg_one_le_cos _) (cos_le_one _)
 have ha : a < φ := by
   by_contra! hh
   exact h.not_ge (e ▸ (Real.cos_le_cos_of_nonneg_of_le_pi hp.le (arccos_le_pi _) hh) : cos x ≤ cos φ)
 have h0 : 0 ≤ a := arccos_nonneg _
 obtain ⟨k,hk|hk⟩ := Real.cos_eq_cos_iff.mp e.symm
 · exact ⟨a,by rwa [abs_of_nonneg h0],e,k,by linarith⟩
 · exact ⟨-a,by rwa [abs_neg,abs_of_nonneg h0],by rwa [cos_neg],-k,by push_cast;linarith⟩
lemma costSlide (hu : φ ≤ π/2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ φ) :
    cos (φ-(a+b)) - cos φ ≤ cos (φ-a)-cos φ + (cos (φ-b)-cos φ) := by
 have l := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((b-a)/2))
    (show (a+b)/2 ≤ π by linarith [pi_pos])
    (by rw [abs_le];constructor <;> linarith)
 rw [cos_abs] at l
 have z := mul_le_mul_of_nonneg_left l
   (show 0 ≤ 2*cos (φ-(a+b)/2) from mul_nonneg (by norm_num)
    (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩))
 have t : cos (φ-(a+b)) + cos φ ≤ cos (φ-a) + cos (φ-b) := by
   rw [cos_add_cos,cos_add_cos,show (φ-(a+b)+φ)/2 = φ-(a+b)/2 by ring,
     show (φ-(a+b)-φ)/2 = -((a+b)/2) by ring,cos_neg,
     show (φ-a+(φ-b))/2 = φ-(a+b)/2 by ring,show (φ-a-(φ-b))/2 = (b-a)/2 by ring]
   exact z
 linarith

lemma slideSum (hu : φ ≤ π/2) (t : I → ℝ) (ht : ∀ i, |t i| ≤ φ)
   (F : Finset I) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ φ)
   (hs : a ≤ ∑ i ∈ F, (φ-|t i|)) :
   cos (φ-a)-cos φ ≤ ∑ i ∈ F, (cos (t i)-cos φ) := by
 induction F using Finset.induction_on generalizing a with
 | empty => simp at hs; rw [le_antisymm hs ha,sub_zero,sub_self,sum_empty]
 | @insert i F hi ih =>
   rw [sum_insert hi] at hs ⊢
   let b := min a (φ-|t i|)
   have hb : 0 ≤ b := le_min ha (sub_nonneg.mpr (ht i))
   have hb' : b ≤ a := min_le_left _ _
   have hm : b ≤ φ-|t i| := min_le_right _ _
   have h := ih (a-b) (by linarith) (by linarith) (by
     have hn := sum_nonneg (s:=F) (fun j _ => sub_nonneg.mpr (ht j)); dsimp only [b]; rcases le_total a (φ-|t i|) with h|h; rw [min_eq_left h];linarith; rw [min_eq_right h];linarith
     )
   have h1 := costSlide hu hb (sub_nonneg.mpr hb') (by linarith : b+(a-b) ≤ φ)
   rw [show b+(a-b)=a by ring] at h1
   have h2 := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t i))
      (show φ-b ≤ π by linarith [pi_pos]) (by linarith)
   rw [cos_abs] at h2
   linarith

lemma ends (t : I → ℝ) (ht : ∀ i, |t i| ≤ φ) (F : Finset I) :
   ∃ k : ℤ, |(∑ i ∈ F, t i) - ((F.card:ℝ)-2*k)*φ| ≤ ∑ i ∈ F, (φ-|t i|) := by
 induction F using Finset.induction_on with
 | empty => exact ⟨0,by simp⟩
 | @insert i F hi ih =>
   obtain ⟨k,hk⟩ := ih
   rw [abs_le] at hk
   rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi]
   rcases le_total 0 (t i) with h|h
   · refine ⟨k,?_⟩
     have hi' := ht i
     rw [abs_of_nonneg h] at hi' ⊢
     push_cast
     rw [abs_le];constructor <;> linarith
   · refine ⟨k+1,?_⟩
     have hi' := ht i
     rw [abs_of_nonpos h] at hi' ⊢
     push_cast
     rw [abs_le];constructor <;> linarith

lemma gap (hu : φ ≤ π/2) (hl : π/3 ≤ φ) (k j : ℤ)
    (hj : |π + j*(2*π)| ≤ 5*φ) :
    3*φ-π ≤ |π + j*(2*π) - (5-2*k)*φ| := by
 have hp := Real.pi_pos
 rw [abs_le] at hj
 have h : j = 0 ∨ j = -1 := by
   by_contra! h
   have ee : j ≤ -2 ∨ 1 ≤ j := by omega
   rcases ee with he|he
   · have hh : (j:ℝ) ≤ -2 := by exact_mod_cast he
     nlinarith
   · have hh : (1:ℝ) ≤ j := by exact_mod_cast he
     nlinarith
 rw [le_abs]
 rcases h with rfl|rfl
 · norm_num
   rcases le_or_gt k 1 with h|h
   · right; have hh : (k:ℝ) ≤ 1 := by exact_mod_cast h
     nlinarith
   · left; have hh : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
     nlinarith
 · norm_num
   rcases le_or_gt k 3 with h|h
   · right; have hh : (k:ℝ) ≤ 3 := by exact_mod_cast h
     nlinarith
   · left; have hh : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
     nlinarith

def w (v : I → V) (i : I) := cos (turn (v i) (v (N i)))
lemma oddCost (hu : φ ≤ π/2) (hl : π/3 ≤ φ) (hw : ∀ i, cos φ < w v i) :
    4*cos φ+1-2*cos φ^2 ≤ ∑ i, w v i := by
 let x := fun i => turn (v i) (v (N i))
 choose t ht hc h using fun i => wrap (x i) (by linarith [pi_pos] : 0 < φ) hu (hw i)
 choose k hk using h
 have e : (∑ i, t i) = π + ((∑ i, k i)-3:ℤ)*(2*π) := by
   simp only [hk,x,turn,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp N (fun i => arg (v i)),← sum_mul,
     sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   push_cast
   ring
 have hj : |∑ i, t i| ≤ 5*φ := by
   apply (abs_sum_le_sum_abs _ _).trans
   simpa [I] using sum_le_sum (s:=univ) (fun i _ => (ht i).le)
 obtain ⟨m,hm⟩ := ends t (fun i => (ht i).le) univ
 rw [e] at hj hm
 simp only [card_univ,Fintype.card_fin,I,Nat.cast_ofNat] at hm
 have g := gap hu hl m _ hj
 have l := slideSum hu t (fun i => (ht i).le) univ (3*φ-π) (by linarith) (by linarith) (g.trans hm)
 rw [show φ-(3*φ-π)=π-2*φ by ring,cos_pi_sub,cos_two_mul,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
 simp only [hc] at l
 unfold w
 dsimp only [x,I] at l
 norm_num at l ⊢
 linarith
def A (r : I → ℝ) := ∑ i, r i*r (N i)
def M (r : I → ℝ) := ∑ i, (r i)^2
def W (r w : I → ℝ) := ∑ i, r i*r (N i)*w i
def rad (v : I → V) (i : I) := ‖v i‖
lemma watts (hu : φ ≤ π/2) (ha : View φ v) (i : I) :
   cos φ < w v i ∧ Budget.cost v i ^ 2 =
    rad v i ^2 + rad v (N i)^2 + 2*(rad v i*rad v (N i)*w v i) := by
 have h := cosine (ha.nz hu i) (ha.nz hu (N i))
 have g : ‖v i‖^2+‖v (N i)‖^2+2*cos φ*(‖v i‖*‖v (N i)‖) < dist (v i) (v (N i)) ^ 2 :=
   edgeAngle hu (ha i)
 unfold w rad Budget.cost
 rw [dist_eq_norm,Budget.dotD] at g ⊢
 constructor
 · apply lt_of_mul_lt_mul_right _ (show 0 ≤ ‖v i‖*‖v (N i)‖ by positivity)
   linarith
 · change ‖v i‖^2+‖v (N i)‖^2-2*⟪v i,v (N i)⟫ = _
   linarith

end Direct

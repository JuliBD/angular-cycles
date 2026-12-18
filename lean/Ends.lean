import Optimal
open InnerProductGeometry Real OMA.S_mo_481323
open scoped RealInnerProductSpace
noncomputable section
namespace Sweep
open Budget (cost)
set_option maxHeartbeats 3000000

theorem impossible {n : ℕ} (hn : 0 < n) (v : Fin n → V) (O : V) {θ : ℝ} (h : π ≤ θ) :
 ¬Viewed v O θ := fun hv => (hv ⟨0,hn⟩).not_ge ((angle_le_pi _ _).trans h)

def tri : Fin 3 → V := ![pt 1 0,pt (-1/2) (√3/2),pt (-1/2) (-√3/2)]
def square : Fin 4 → V := ![pt 1 0,pt 0 1,pt (-1) 0,pt 0 (-1)]

lemma pointInner (x y u v : ℝ) : ⟪pt x y,pt u v⟫=x*u+y*v := by
 simp [pt,PiLp.inner_apply,Fin.sum_univ_two]
 <;> ring

lemma eqAngle {x y : V} {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ π)
 (hx : ‖x‖^2=1) (hy : ‖y‖^2=1) (h : ⟪x,y⟫=cos a) : angle x y = a := by
 have ax : ‖x‖=1 := by nlinarith [norm_nonneg x]
 have ay : ‖y‖=1 := by nlinarith [norm_nonneg y]
 unfold angle
 rw [ax,ay,h,one_mul,div_one,arccos_cos ha hu]

lemma simpleTri : ∀ i j, i ≠ j → side tri i ∩ side tri j ⊆ endpoints tri i ∩ endpoints tri j := by
 suffices h : ∀ i j, i ≠ j → ∀ z, z ∈ side tri i → z ∈ side tri j → z ∈ endpoints tri i by
   exact fun i j ne _ m => ⟨h i j ne _ m.1 m.2,h j i ne.symm _ m.2 m.1⟩
 rintro i j ne z ⟨a,b,ha,hb,ab,hz⟩ ⟨c,d,hc,hd,cd,hw⟩
 have hx := congrArg (fun w : V => w 0) (hz.trans hw.symm)
 have hy := congrArg (fun w : V => w 1) (hz.trans hw.symm)
 suffices a = 0 ∨ b = 0 by
   rcases this with h|h
   · rw [←hz,h,show b=1 by linarith,zero_smul,one_smul,zero_add];exact Or.inr rfl
   · rw [←hz,h,show a=1 by linarith,zero_smul,one_smul,add_zero];exact Or.inl rfl
 have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
 fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
 all_goals
   simp [tri,pt] at hx hy
   have y := congrArg (fun t => t*√3) hy
   ring_nf at y
   rw [sq] at y
   first | left;linarith | right;linarith

theorem triangle_attains {θ : ℝ} (ht : π/2 ≤ θ) (hu : θ < 2*π/3) :
 Function.Injective tri ∧
 (∀ i j, i ≠ j → side tri i ∩ side tri j ⊆ endpoints tri i ∩ endpoints tri j) ∧
 Viewed tri 0 θ ∧ (∀ i j, i ≠ j → dist (tri i) (tri j) = √3) ∧
 (∑ i, cost tri i^2) ≤ (3+CE (cos (π-θ)))*(√3)^2 ∧
 (∑ i, cost tri i) ≤ (3+CP (cos (π-θ)))*√3 := by
 have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
 have distT : ∀ i j, i ≠ j → dist (tri i) (tri j) = √3 := by
   intro i j h
   rw [←Real.sqrt_sq (dist_nonneg (x:=tri i) (y:=tri j))]
   congr 1
   fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
   all_goals simp [tri,ds] <;> linarith
 have pos : 0 < √3 := by positivity
 have sides : ∀ i, cost tri i = √3 := by intro i;apply distT;fin_cases i <;>decide
 have nn : ∀ i, ‖tri i‖^2=1 := by intro i;fin_cases i <;>simp [tri,normpt] <;>linarith
 have hs := cos_nonneg_of_mem_Icc (show π-θ ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])
 have hi := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/3)
    (by linarith [pi_pos] : π-θ ≤ π) (by linarith)
 rw [cos_pi_div_three] at hi
 obtain ⟨p,e⟩ := small hs (by nlinarith)
 refine ⟨?_,simpleTri,?_,distT,?_,?_⟩
 · intro i j h
   by_contra ne
   have eq := distT i j ne
   rw [h,dist_self] at eq
   linarith
 · intro i
   simp only [sub_zero]
   apply lt_of_lt_of_eq hu
   symm
   apply eqAngle (by positivity) (by linarith [pi_pos]) (nn _) (nn _)
   rw [show 2*π/3=π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
   fin_cases i <;>simp [tri,pointInner] <;>linarith
 · simp only [sides,Fin.sum_univ_three,e,sq]
   linarith
 · simp only [sides,Fin.sum_univ_three,p]
   linarith only [mul_nonneg (show 0 ≤ 4*K (cos (π-θ))-2 by linarith [klow hs (cos_le_one _)]) pos.le]
end Sweep
namespace Sweep
open Budget (cost)
set_option maxHeartbeats 2000000
lemma simpleSq : ∀ i j, i ≠ j → side square i ∩ side square j ⊆ endpoints square i ∩ endpoints square j := by
 suffices h : ∀ i j, i ≠ j → ∀ z, z ∈ side square i → z ∈ side square j → z ∈ endpoints square i by
   exact fun i j ne _ m => ⟨h i j ne _ m.1 m.2,h j i ne.symm _ m.2 m.1⟩
 rintro i j ne z ⟨a,b,ha,hb,ab,hz⟩ ⟨c,d,hc,hd,cd,hw⟩
 have hx := congrArg (fun w : V => w 0) (hz.trans hw.symm)
 have hy := congrArg (fun w : V => w 1) (hz.trans hw.symm)
 suffices a = 0 ∨ b = 0 by
   rcases this with h|h
   · rw [←hz,h,show b=1 by linarith,zero_smul,one_smul,zero_add];exact Or.inr rfl
   · rw [←hz,h,show a=1 by linarith,zero_smul,one_smul,add_zero];exact Or.inl rfl
 fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
 all_goals
   simp [square,pt] at hx hy
   first | left;linarith | right;linarith

theorem square_attains {θ : ℝ} (ht : θ < π/2) :
 Function.Injective square ∧
 (∀ i j, i ≠ j → side square i ∩ side square j ⊆ endpoints square i ∩ endpoints square j) ∧
 Viewed square 0 θ ∧ (∀ i j, i ≠ j → √2 ≤ dist (square i) (square j)) ∧
 (∑ i, cost square i^2) = 4*(√2)^2 ∧ (∑ i, cost square i) = 4*√2 := by
 have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
 have sep : ∀ i j, i ≠ j → √2 ≤ dist (square i) (square j) := by
   intro i j h
   apply le_of_sq_le_sq _ dist_nonneg
   rw [sq]
   fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
   all_goals norm_num [square,ds]
 have len : ∀ i, cost square i = √2 := by
   intro i
   rw [←Real.sqrt_sq (show 0 ≤ cost square i from dist_nonneg)]
   congr 1
   fin_cases i <;> simp [cost,square,ds] <;> norm_num
 have nn : ∀ i, ‖square i‖^2=1 := by intro i;fin_cases i <;>norm_num [square,normpt]
 refine ⟨?_,simpleSq,?_,sep,?_,?_⟩
 · intro i j h
   by_contra ne
   have eq := sep i j ne
   rw [h,dist_self] at eq
   linarith [show 0 < √2 by positivity]
 · intro i
   simp only [sub_zero]
   apply lt_of_lt_of_eq ht
   symm
   apply eqAngle (by positivity) (by linarith [pi_pos]) (nn _) (nn _)
   rw [cos_pi_div_two]
   fin_cases i <;>simp [square,pointInner]
 · rw [Fin.sum_univ_four];simp only [len];ring
 · rw [Fin.sum_univ_four];simp only [len];ring
end Sweep
#print axioms Sweep.triangle_attains
#print axioms Sweep.square_attains

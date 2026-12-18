import Degree
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma axes (A C : V) (h : 1 ≤ dist A C) :
    ∃ x y : V → ℝ, x A=0 ∧ y A=0 ∧ x C=dist A C ∧ y C=0 ∧
     ∀ P Q, dist P Q ^2 = (x P-x Q)^2+(y P-y Q)^2 := by
 obtain ⟨u,hu,eu⟩ := Budget.polar (C-A) (by rw [← dist_eq_norm,dist_comm];exact h)
 refine ⟨fun P => X u (P-A),fun P => Y u (P-A),?_,?_,?_,?_,?_⟩
 · simp [X]
 · simp [Y]
 · have g := congrArg (X u) eu
   simp only [X,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at g
   unfold X
   dsimp only
   rw [← g,← dist_eq_norm,dist_comm];ring
 · have g := congrArg (Y u) eu
   unfold Y at *
   simp only [PiLp.smul_apply,smul_eq_mul] at g
   linarith only [g]
 · intro P Q
   rw [← diff u hu]
   simp [dist_eq_norm]

lemma twice (x y d : ℝ) (hd : 1 ≤ d) (a : (0-x)^2+(0-y)^2=1)
    (b : (d-x)^2+(0-y)^2=1) : x=d/2 ∧ y^2=1-d^2/4 := by
 have g : x=d/2 := by
   apply mul_left_cancel₀ (show d ≠ 0 by linarith)
   linarith
 subst x;constructor <;> linarith
lemma wing {h x y : ℝ} (hh : h^2=0.75) (n : x^2+y^2=1)
    (l : 1 ≤ (1-x)^2+(0-y)^2) (u : 1 ≤ (0.5-x)^2+(h-y)^2) :
    1.5*x+h*y ≤ 0 := by
 have b : 0 ≤ 1-2*x := by linarith
 have c : 0 ≤ 1-x-2*h*y := by linarith
 have f : 1.5*x+h*y ≤ 1 := by linarith
 have e : (1.5*x+h*y)^2+3*(0.5*x-h*y)^2=3 := by
   linarith only [congrArg (fun z : ℝ => z*y^2) hh,n]
 by_contra! hp
 linarith only [mul_nonneg b c,e,mul_nonneg hp.le (sub_nonneg.mpr f),hp]

lemma gram (a b x y u z : ℝ) (hh : a^2+b^2=3)
    (n : x^2+y^2=1) (m : u^2+z^2=1) (q : x*u+y*z=0.5) :
    (a*x+b*y)^2+(a*u+b*z)^2-(a*x+b*y)*(a*u+b*z)=2.25 := by
 have id : (a*x+b*y)^2*(u^2+z^2)+(a*u+b*z)^2*(x^2+y^2)-
    2*(x*u+y*z)*(a*x+b*y)*(a*u+b*z) =
    (a^2+b^2)*((x^2+y^2)*(u^2+z^2)-(x*u+y*z)^2) := by ring
 rw [n,m,q,hh] at id
 linarith
end Direct

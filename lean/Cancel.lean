import angular
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
lemma project (a b c d : ℝ) (x y : ℝ) (hx : x = -cos (a-b)) (hy : y = -cos (b-c))
    (h : 0 ≤ x) (g : 0 ≤ y) (u : x ≤ 2/7) (t : y ≤ 2/7)
    (sep : cos (a-c) < 0.8) :
    -(1.05*(x+y)) ≤ cos (a-d)+cos (c-d) := by
 have l : cos (a-c) = x*y-sin (a-b)*sin (b-c) := by
   rw [show a-c = (a-b)+(b-c) by ring,cos_add,hx,hy];ring
 have j : 0.95 ≤ |sin (a-b)| := by
   nlinarith [sq_abs (sin (a-b)),abs_nonneg (sin (a-b)),sin_sq_add_cos_sq (a-b),
     mul_self_le_mul_self h u,show x^2=cos (a-b)^2 by rw [hx];ring]
 have k : 0.95 ≤ |sin (b-c)| := by
   nlinarith [sq_abs (sin (b-c)),abs_nonneg (sin (b-c)),sin_sq_add_cos_sq (b-c),
     mul_self_le_mul_self g t,show y^2=cos (b-c)^2 by rw [hy];ring]
 have z := mul_le_mul j k (by norm_num) (abs_nonneg _)
 rw [← abs_mul,le_abs] at z
 have hc : cos (a-c) ≤ -0.82 := by
   rcases z with z|z <;> linarith [mul_le_mul u t g (by norm_num),mul_nonneg h g]
 have bnd : |sin (a-c)| ≤ x+y := by
   rw [show a-c=(a-b)+(b-c) by ring,sin_add,abs_le]
   rw [show cos (a-b) = -x by linarith, show cos (b-c) = -y by linarith]
   constructor <;> nlinarith [sin_le_one (a-b),neg_one_le_sin (a-b),sin_le_one (b-c),neg_one_le_sin (b-c)]
 have e := mul_self_le_mul_self (abs_nonneg _) bnd
 rw [← sq,sq_abs] at e
 have f : (cos (a-d)+cos (c-d))^2 ≤ 2*(1+cos (a-c)) := by
   have w : cos (a-c) = cos (a-d)*cos (c-d)+sin (a-d)*sin (c-d) := by
     rw [← cos_sub];ring_nf
   nlinarith only [w,sin_sq_add_cos_sq (a-d),sin_sq_add_cos_sq (c-d),sq_nonneg (sin (a-d)+sin (c-d))]
 have q := mul_nonneg (show 0 ≤ -0.82-cos (a-c) by linarith) (show 0 ≤ 1+cos (a-c) by linarith [neg_one_le_cos (a-c)])
 have eq : (cos (a-d)+cos (c-d))^2 ≤ (1.05*(x+y))^2 := by
   linarith only [f,e,q,sin_sq_add_cos_sq (a-c),sq_nonneg (x+y)]
 by_contra! hbad
 have gg := pow_lt_pow_left₀ (show 1.05*(x+y) < -(cos (a-d)+cos (c-d)) by linarith) (by positivity) (show (2:ℕ) ≠ 0 by decide)
 linarith
lemma outside {a c x : ℝ} (ha : 0.8 ≤ a) (hc : 0.8 ≤ c) (ua : a ≤ 1.3) (uc : c ≤ 1.3)
    (sep : 1 ≤ a^2+c^2-2*a*c*x) : x < 0.8 := by
 by_contra! h
 have j : (a-c)^2 ≤ 0.25 := by
   nlinarith [mul_nonneg (show 0 ≤ 0.5-(a-c) by linarith) (show 0 ≤ 0.5+(a-c) by linarith)]
 linarith only [sep,j,mul_le_mul ua uc (by linarith) (by norm_num),
   mul_nonneg (show 0 ≤ a*c by exact mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr h)]

lemma nearRad {a m x : ℝ} (ha : 0.8 ≤ a) (h : 0 < m) (hm : m < 0.2)
    (hl : -1 ≤ x) (hx : x ≤ 1) (sep : 1 ≤ a^2+m^2-2*a*m*x) :
    1-m^2+2*m*√(1-m^2)*x ≤ a^2 := by
 have hp : 0 ≤ 1-m^2 := by nlinarith
 have j := Real.sq_sqrt hp
 have k : √(1-m^2) ≤ a-m*x := by
   apply Real.sqrt_le_iff.mpr
   constructor
   · nlinarith
   · linarith only [sep,sq_nonneg (m*x)]
 linarith only [sep,mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ a+m*x+√(1-m^2) by nlinarith [Real.sqrt_nonneg (1-m^2)]),sq_nonneg (m*x),j]

lemma distArg (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (h : 1 ≤ dist x y) :
    1 ≤ ‖x‖^2+‖y‖^2-2*‖x‖*‖y‖*cos (arg x-arg y) := by
 have a := cosine hx hy
 unfold turn at a
 rw [cos_sub_pi] at a
 have g := one_le_pow₀ h (n:=2)
 rw [dist_eq_norm,Budget.dotD] at g
 linarith
end Direct

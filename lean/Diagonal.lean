import Degree
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma vertical {d b p y : ℝ} (hd : 1 ≤ d) (hu : d ≤ 1.55)
    (hb : b^2=1-d^2/4) (hp : -0.5 ≤ p) (e : p^2+y^2=1) (hy : 0.75 ≤ y^2)
    (h : d^2 ≤ (d/2-p)^2+(y-b)^2) :
    1.5-0.75*(d-1) ≤ |2*b*y| := by
 have l : (1.5-0.75*(d-1))^2 ≤ (2*b*y)^2 := by
   linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg b),hb,
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu),sub_nonneg.mpr hd]
 by_contra! hbad
 linarith only [l,sq_abs (2*b*y),pow_lt_pow_left₀ hbad (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)]

lemma gapC {d p q y z : ℝ} (hd : 1 ≤ d) (hu : d ≤ 1.55)
    (hp : p ≤ 0.5) (hq : q ≤ 0.5)
    (h1 : p^2+y^2=1) (h2 : q^2+z^2=1)
    (hy : 0.75 ≤ y^2) (hz : 0.75 ≤ z^2) (s : 0 ≤ y*z)
    (he : (d-p-q)^2+(y-z)^2=1) :
    3+1.5*(d-1) ≤ 3*d*(d-p-q) := by
 let L := d-p-q
 have el : L^2+(y-z)^2=1 := he
 have l : L ≤ 1 := by nlinarith only [el,sq_nonneg (y-z)]
 have g : 0 ≤ L := by unfold L;linarith
 have j : 0.75 ≤ y*z := by
   by_contra! h
   linarith only [mul_le_mul hy hz (by norm_num) (sq_nonneg y),
     pow_lt_pow_left₀ h s (by decide : (2:ℕ) ≠ 0)]
 have k : (y-z)^2 ≤ 0.14^2 := by
   have m : (|y|-|z|)^2 ≤ 0.14^2 := by
     rw [← sq_abs]
     apply pow_le_pow_left₀ (abs_nonneg _)
     have ly : 0.86 ≤ |y| := by nlinarith only [hy,abs_nonneg y,sq_abs y]
     have lz : 0.86 ≤ |z| := by nlinarith only [hz,abs_nonneg z,sq_abs z]
     have uy : |y| ≤ 1 := by nlinarith only [h1,sq_abs y,sq_nonneg p]
     have uz : |z| ≤ 1 := by nlinarith only [h2,sq_abs z,sq_nonneg q]
     rw [abs_le];constructor <;> linarith
   linarith only [m,sq_abs y,sq_abs z,show |y| * |z|=y*z by rw [← abs_mul,abs_of_nonneg s]]
 have ll : 0.98 ≤ L := by nlinarith only [el,g,k]
 have diff : (y-z)^2*3 ≤ (d-L)^2 := by
   have b : (p-q)^2 ≤ 1 := by
     have hh : 0 ≤ p+q := by unfold L at l; linarith
     linarith only [show 0 ≤ (1-(p-q))*(1+(p-q)) from mul_nonneg (by linarith) (by linarith)]
   have eq : (y-z)*(y+z) = (q-p)*(d-L) := by unfold L;linarith only [h1,h2]
   have ll' : 3 ≤ (y+z)^2 := by linarith
   linarith only [congrArg (fun x : ℝ => x^2) eq,
     mul_le_mul_of_nonneg_left ll' (sq_nonneg (y-z)),mul_le_mul_of_nonneg_right b (sq_nonneg (d-L))]
 have a : 1-L ≤ 0.25*(d-1) := by
   linarith only [diff,el,mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ L by linarith),
     mul_nonneg (show 0 ≤ d-L by linarith) (show 0 ≤ 0.6-(d-L) by linarith)]
 change _ ≤ 3*d*L
 linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ d by linarith),
   mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2-d by linarith)]
lemma cycleNumbers {d x b p q y z : ℝ} (hd : 1 ≤ d) (hu : d^2 ≤ 2.4)
    (ab : x^2+b^2=1) (bc : (d-x)^2+b^2=1)
    (cd : p^2+y^2=1) (de : (d-p-q)^2+(y-z)^2=1) (ea : q^2+z^2=1)
    (ad : d^2 ≤ (d-p)^2+y^2) (ce : d^2 ≤ (d-q)^2+z^2)
    (bd : d^2 ≤ (d-p-x)^2+(y-b)^2) (be : d^2 ≤ (x-q)^2+(z-b)^2) :
    12 ≤ d^2+((d-p)^2+y^2)+((d-q)^2+z^2)+((d-p-x)^2+(y-b)^2)+((x-q)^2+(z-b)^2) := by
 have du : d ≤ 1.55 := by nlinarith only [hu]
 have ex : x=d/2 := by
   apply mul_left_cancel₀ (show d ≠ 0 by linarith)
   linarith
 subst x
 rw [show d-p-d/2=d/2-p by ring] at bd ⊢
 have hp : p ≤ 0.5 := by by_contra! h;linarith only [ad,cd,mul_le_mul_of_nonneg_right hd (show 0 ≤ p by linarith),h]
 have hq : q ≤ 0.5 := by by_contra! h;linarith only [ce,ea,mul_le_mul_of_nonneg_right hd (show 0 ≤ q by linarith),h]
 have g : d-p-q ≤ 1 := by nlinarith only [de,sq_nonneg (y-z)]
 have lp : -0.5 ≤ p := by linarith
 have lq : -0.5 ≤ q := by linarith
 have hy : 0.75 ≤ y^2 := by nlinarith only [lp,hp,cd]
 have hz : 0.75 ≤ z^2 := by nlinarith only [lq,hq,ea]
 have hb : b^2=1-d^2/4 := by linarith
 have s : 0 ≤ y*z := by linarith only [de,sq_nonneg (d-p-q),hy,hz]
 have u := vertical hd du hb lp cd hy bd
 have v := vertical hd du hb lq ea hz be
 have w := gapC hd du hp hq cd ea hy hz s de
 have r : 2*b*y+2*b*z < 2*(1.5-0.75*(d-1)) := by
   linarith only [bd,be,hb,cd,ea,sq_nonneg (d-1),hd,
     mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ p+q by linarith)]
 have t : 0 ≤ (2*b*y)*(2*b*z) := by
   linarith only [mul_nonneg (sq_nonneg b) s]
 have fin : 2*(1.5-0.75*(d-1)) ≤ -(2*b*y+2*b*z) := by
   rw [le_abs] at u v
   have o : 0 < 1.5-0.75*(d-1) := by linarith
   rcases u with u|u <;> rcases v with v|v
   · linarith only [u,v,r]
   · exact (not_lt.mpr t (mul_neg_of_pos_of_neg (o.trans_le u) (by linarith only [o,v]))).elim
   · exact (not_lt.mpr t (mul_neg_of_neg_of_pos (by linarith only [o,u]) (o.trans_le v))).elim
   · linarith only [u,v]
 linarith only [fin,w,hb,cd,ea]
end Direct

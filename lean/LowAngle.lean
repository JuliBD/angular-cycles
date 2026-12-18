import Many
open Real
namespace Sweep
set_option maxHeartbeats 2000000
lemma pivot {f v : ℝ} (hf : 0 < f) (hu : f ≤ π/2) (hv : 0 ≤ v) (hw : v ≤ f/3) :
  2*cos (f/2) ≤ cos ((f+v)/2)+cos ((f-2*v)/2) := by
 let x := f/6
 have hx : 0 ≤ cos x := cos_nonneg_of_mem_Icc (by unfold x;constructor <;> linarith)
 have h1 := cos_le_one x
 have m : 2*cos (f/2) ≤ cos (2*f/3)+cos (f/6) := by
   rw [show f/2=3*x by unfold x;ring,show 2*f/3=2*(2*x) by unfold x;ring,
    cos_three_mul,cos_two_mul,cos_two_mul]
   change _ ≤ _ + cos x
   have h3 : cos x ^ 3 ≤ cos x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr (show cos x ^ 2 ≤ 1 by nlinarith))]
   linarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+8*cos x-8*cos x^3 by linarith)]
 let a := 3*v/f
 have ha : 0 ≤ a := by unfold a;positivity
 have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_iff₀ hf).mpr (by linarith))
 have hh : f/2 ∈ Set.Icc (-(π/2)) (π/2) := by constructor <;> linarith
 have hA := strictConcaveOn_cos_Icc.concaveOn.2
    (show 2*f/3 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith) hh ha hb (by ring)
 have hB := strictConcaveOn_cos_Icc.concaveOn.2
    (show f/6 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith) hh ha hb (by ring)
 simp only [smul_eq_mul] at hA hB
 rw [show a*(2*f/3)+(1-a)*(f/2)=(f+v)/2 by unfold a;field_simp;ring] at hA
 rw [show a*(f/6)+(1-a)*(f/2)=(f-2*v)/2 by unfold a;field_simp;ring] at hB
 linarith only [hA,hB,mul_le_mul_of_nonneg_left m ha]

lemma lag {f b l q : ℝ} (hf : 0 < f) (hu : f ≤ π/2) (hb : 0 ≤ b) (hl : 0 ≤ l)
 (ht : b+l < f) (hq : 1 ≤ q)
 (h : sin l * sin f ≤ q * (sin (f-(b+l)) * sin b)) :
 l ≤ min ((b+l)/2) (f/3) + (q-1)/2 := by
 let v := min ((b+l)/2) (f/3)
 have vn : 0 ≤ v := le_min (by linarith) (by linarith)
 have vl : v ≤ (b+l)/2 := min_le_left _ _
 have sf := sin_pos_of_pos_of_lt_pi hf (by linarith)
 have sn := sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
 have sl := sin_nonneg_of_nonneg_of_le_pi hl (by linarith)
 have cl := cos_pos_of_mem_Ioo (show l ∈ Set.Ioo (-(π/2)) (π/2) by constructor <;> linarith)
 have cb := cos_nonneg_of_mem_Icc (show b ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith)
 have ht' : sin (f-(b+l)) ≤ sin f * cos (b+l) := by
   rw [sin_sub]; exact sub_le_self _ (mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith,hu⟩)
     (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
 change l ≤ v+_
 by_cases hvl : l ≤ v
 · linarith
 have first : sin (f-(b+l))*sin b ≤ sin v*sin f := by
   rcases le_total ((b+l)/2) (f/3) with e|e
   · have ev : v = (b+l)/2 := min_eq_left e
     have r := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ b) (by linarith : v ≤ π/2) (by linarith)
     nlinarith only [mul_le_mul_of_nonneg_right (ht'.trans (mul_le_of_le_one_right sf.le (cos_le_one _))) sn,
       mul_le_mul_of_nonneg_right r sf.le]
   · have ev : v = f/3 := min_eq_right e
     apply mul_le_mul (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu (by linarith)) sn
     exact sin_nonneg_of_nonneg_of_le_pi vn (by linarith)
 have extra : sin (f-(b+l))*sin b ≤ sin f*cos l/2 := by
   have h2 := sin_le_one (2*b)
   rw [sin_two_mul] at h2
   have e : cos (b+l)*sin b ≤ cos l/2 := by
     rw [cos_add]
     linarith only [mul_le_mul_of_nonneg_right h2 cl.le,mul_nonneg (sq_nonneg (sin b)) sl]
   linarith only [mul_le_mul_of_nonneg_left e sf.le,mul_le_mul_of_nonneg_right ht' sn]
 have der : (l-v)*cos l ≤ sin l-sin v := by
   obtain ⟨c,⟨cv,clt⟩,eq⟩ := exists_hasDerivAt_eq_slope sin cos (lt_of_not_ge hvl) continuous_sin.continuousOn (fun x _ => hasDerivAt_sin x)
   rw [eq_div_iff (by linarith : l-v≠0)] at eq
   have le := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ c) (by linarith : l ≤ π) clt.le
   linarith only [eq,mul_le_mul_of_nonneg_left le (show 0 ≤ l-v by linarith)]
 apply le_of_mul_le_mul_left _ (mul_pos cl sf)
 linarith only [h, first,mul_le_mul_of_nonneg_left extra (sub_nonneg.mpr hq),mul_le_mul_of_nonneg_right der sf.le]
end Sweep
namespace Sweep
open Real
set_option maxHeartbeats 2000000
def Four (f p q L R : ℝ) :=
 4+CE (cos f) < p^2+q^2+L^2+R^2 ∧ 4+CP (cos f) < p+q+L+R

structure Corner (f b l a c p q r L R : ℝ) : Prop where
 hf : 0 < f
 hu : f ≤ π/2
 hb : 0 ≤ b
 hl : 0 ≤ l
 ha : 0 ≤ a
 hc : 0 ≤ c
 ia : a < f+l
 ic : c+(b+l) < f
 hp : 1 ≤ p
 hq : 1 ≤ q
 hr : 1 ≤ r
 hL : 1 ≤ L
 hR : 1 ≤ R
 sl : sin l * sin f ≤ q*(sin (f-(b+l))*sin b)
 ea : L^2=p^2+r^2+2*p*r*cos a
 ec : R^2=q^2+r^2+2*q*r*cos c
 sep : 1 ≤ p^2+q^2-2*p*q*cos (a+c)

lemma halfSide {L p r a : ℝ} (hL : 1 ≤ L) (ea : L^2=p^2+r^2+2*p*r*cos a) :
 (p+r)*cos (a/2) ≤ L := by
 apply le_of_sq_le_sq _ (by linarith)
 have h := cos_two_mul (a/2)
 rw [show 2*(a/2)=a by ring] at h
 rw [mul_pow]
 have hh : cos (a/2)^2=(1+cos a)/2 := by linarith
 rw [hh]
 linarith only [ea,mul_nonneg (sq_nonneg (p-r)) (sub_nonneg.mpr (cos_le_one a))]

lemma low {f b l a c p q r L R : ℝ} (d : Corner f b l a c p q r L R)
 (hq' : 4*cos f^2-2 ≤ 1) : Four f p q L R := by
 obtain ⟨hf,hu,hb,hl,ha,hc,ia,ic,hp,hq,hr,hL,hR,sl,ea,ec,_⟩ := d
 have hs := cos_nonneg_of_mem_Icc (show f ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith)
 have k : cos (f/2) = K (cos f) := Real.cos_half (by linarith) (by linarith)
 have hk := klow hs (cos_le_one _)
 let v := min ((b+l)/2) (f/3)
 have vn : 0 ≤ v := le_min (by linarith) (by linarith)
 have vl : v ≤ (b+l)/2 := min_le_left _ _
 have hw : v ≤ f/3 := min_le_right _ _
 have h := pivot hf hu vn hw
 have he : l ≤ v+(q-1)/2 := lag hf hu hb hl (by linarith) hq sl
 have hA := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ a/2)
   (by linarith : (f+l)/2 ≤ π) (by linarith)
 have hB := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ c/2)
   (by linarith : (f-2*v)/2 ≤ π) (by linarith)
 have hC := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ c/2)
   (by linarith : f/2 ≤ π) (by linarith)
 have hD : cos ((f+v)/2)-cos ((f+l)/2) ≤ (q-1)/4 := by
   rcases le_total l v with e|e
   · linarith [cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ (f+l)/2) (by linarith : (f+v)/2 ≤ π) (by linarith)]
   have hh := abs_cos_sub_cos_le ((f+v)/2) ((f+l)/2)
   rw [abs_of_nonpos (by linarith : (f+v)/2-(f+l)/2 ≤ 0)] at hh
   linarith [(abs_le.mp hh).2]
 have pos := cos_nonneg_of_mem_Icc (show a/2 ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith)
 have sum : 4*K (cos f) < L+R := by
   linarith only [k,h,hA,hB,hD,halfSide hL ea,halfSide hR ec,
    mul_nonneg (show 0 ≤ p+r-2 by linarith) pos,
    mul_nonneg (show 0 ≤ q+r-2 by linarith) (show 0 ≤ cos (c/2)-1/2 by linarith),hr]
 unfold Four
 rw [(small hs hq').1,(small hs hq').2]
 constructor
 · nlinarith only [sq_nonneg (L-R),pow_lt_pow_left₀ sum (by linarith) (show (2:ℕ)≠0 by decide),
     ksq hs,show 1 ≤ p^2 by nlinarith,show 1 ≤ q^2 by nlinarith]
 · linarith
end Sweep

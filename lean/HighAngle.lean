import LowAngle
open Real
namespace Sweep
set_option maxHeartbeats 2500000
lemma trigAux {x f : ℝ} (hx : 0 ≤ x) (h : x ≤ f) (hu : f ≤ π/2) :
 sin f*(1-cos x) ≤ sin x*(1-cos f) := by
 have a := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
 have b := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ f-x by linarith) (by linarith)
 have hh : sin f ≤ sin x+sin (f-x) := by
   calc
    _ = sin x*cos (f-x)+cos x*sin (f-x) := by rw [←sin_add]; ring_nf
    _ ≤ _ := by linarith only [mul_le_of_le_one_right a (cos_le_one (f-x)),mul_le_of_le_one_left b (cos_le_one x)]
 rw [sin_sub] at hh
 linarith

lemma loss {f a b l q : ℝ} (hf : 0 < f) (hu : f ≤ π/2) (hb : 0 ≤ b) (hl : 0 ≤ l)
 (ht : b+l < f) (hq : 1 ≤ q) (ha : 0 ≤ a) (ia : a < f+l)
 (sl : sin l * sin f ≤ q*(sin (f-(b+l))*sin b)) (hz : 1 ≤ 2*cos (2*f)) :
 cos f - cos a ≤ q*(cos (2*f-b)-cos (2*f)) := by
 have sf := sin_pos_of_pos_of_lt_pi hf (by linarith)
 have cf := cos_nonneg_of_mem_Icc (show f ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith)
 have sb := sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
 have e : sin l ≤ q*sin b := by
   apply le_of_mul_le_mul_right _ sf
   have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ f-(b+l)) hu (by linarith)
   linarith only [sl,mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith : 0 ≤ q) sb)]
 have ma := cos_le_cos_of_nonneg_of_le_pi ha (by linarith : f+l ≤ π) ia.le
 have mb := cos_le_cos_of_nonneg_of_le_pi hf.le (by linarith : 2*f ≤ π) (by linarith)
 have h1 : sin f*(cos f-cos (f+l)) ≤ sin l*(cos f-cos (2*f)) := by
   rw [cos_add,cos_two_mul]
   linarith only [mul_le_mul_of_nonneg_left (trigAux hl (by linarith : l ≤ f) hu) cf,
     congrArg (fun z => z*sin l) (sin_sq_add_cos_sq f)]
 have h2 : sin b*(cos f-cos (2*f)) ≤ sin f*(cos (2*f-b)-cos (2*f)) := by
   rw [cos_sub]
   have hh := trigAux hb (by linarith : b ≤ f) hu
   have eq : cos f = cos (2*f)*cos f+sin (2*f)*sin f := by rw [←cos_sub];ring_nf
   linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ cos (2*f)),congrArg (fun z => z*sin b) eq]
 apply le_of_mul_le_mul_left _ sf
 linarith only [h1,mul_le_mul_of_nonneg_left ma sf.le,mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ q),
   mul_le_mul_of_nonneg_right e (sub_nonneg.mpr mb)]

lemma arms {p q z u : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hz : 1 ≤ z) (hu : z < 2*u)
 (h : 1 ≤ p^2+q^2-2*p*q*u) :
 z ≤ p*q ∧ 1+z+2*(u-z/2) ≤ p+q ∧ 1+z^2+2*p*q*(u-z/2) ≤ p^2+q^2 := by
 have h1 : 0 ≤ (p^2-1)*(q^2-1) := mul_nonneg (by nlinarith) (by nlinarith)
 have h2 : 2*u ≤ p*q := by
   apply le_of_mul_le_mul_left _ (show 0 < p*q by nlinarith)
   linarith only [h,h1]
 have h3 : 1+2*u ≤ p+q := by
   apply le_of_sq_le_sq _ (by linarith)
   linarith only [h,mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2*u+2)]
 exact ⟨by linarith,by linarith,by linarith only [h,mul_le_mul_of_nonneg_left (hu.le.trans h2) (by linarith : 0 ≤ z)]⟩
end Sweep
namespace Sweep
open Real
set_option maxHeartbeats 3000000
lemma gpair {p q z s A B C D : ℝ} (hs : 0 ≤ s) (hz : 1 ≤ z) (hp : 1 ≤ p) (hq : 1 ≤ q)
 (h1 : z ≤ p*q) (h2 : 1+z ≤ p+q) (h3 : 1+z^2 ≤ p^2+q^2)
 (ha : A^2=p^2+1+2*s*p) (hb : B^2=q^2+1+2*s*q)
 (hc : C^2=2+2*s) (hd : D^2=z^2+1+2*s*z) (na : 0 ≤ A) (nb : 0 ≤ B) :
 C+D ≤ A+B := by
 have prod : C*D ≤ A*B := by
   apply le_of_sq_le_sq _ (mul_nonneg na nb)
   rw [mul_pow,mul_pow,ha,hb,hc,hd]
   linarith only [h3,pow_le_pow_left₀ (by linarith) h1 2,
    mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add_left h1 1) h2 (by linarith) (by linarith))
      (show 0 ≤ 2*s by positivity),mul_le_mul_of_nonneg_left h1 (sq_nonneg (2*s))]
 apply le_of_sq_le_sq _ (add_nonneg na nb)
 linarith only [ha,hb,hc,hd,h3,prod,mul_le_mul_of_nonneg_left h2 hs]

lemma side85 {p r L a : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hL : 1 ≤ L)
 (ea : L^2=p^2+r^2+2*p*r*cos a) (ca : 1 ≤ 2*cos a) :
 17/20*(p+1) ≤ L ∧ p^2+1+2*p*cos a ≤ L^2 := by
 have h : p^2+1+2*p*cos a ≤ L^2 := by
   linarith only [ea,show 1 ≤ r^2 by nlinarith,
     mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ cos a))]
 refine ⟨le_of_sq_le_sq ?_ (by linarith),h⟩
 linarith only [h,mul_le_mul_of_nonneg_left ca (by linarith : 0 ≤ p),sq_nonneg (p-1),sq_nonneg (p+1)]
end Sweep
namespace Sweep
open Real
set_option maxHeartbeats 4000000
lemma tall {f b l a c p q r L R : ℝ} (d : Corner f b l a c p q r L R)
 (hz : 1 ≤ 4*cos f^2-2) : Four f p q L R := by
 obtain ⟨hf,hu,hb,hl,ha,hc,ia,ic,hp,hq,hr,hL,hR,sl,ea,ec,sep⟩ := d
 have hs := cos_nonneg_of_mem_Icc (show f ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith)
 let z := 4*cos f^2-2
 have ez : z = 2*cos (2*f) := by unfold z;rw [cos_two_mul]; ring
 change 1 ≤ z at hz
 have hu' := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ a+c) (by linarith : 2*f-b ≤ π) (by linarith)
 have hu'' := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*f-b) (by linarith : 2*f ≤ π) (by linarith)
 have hu3 : z < 2*cos (a+c) := by linarith
 obtain ⟨pq,sum,sq'⟩ := arms hp hq hz hu3 sep
 have e := loss hf hu hb hl (by linarith) hq ha ia sl (by linarith)
 let w := cos (a+c)-z/2
 have hw : 0 < w := by unfold w;linarith
 have e' : cos f-cos a ≤ q*w := by
   unfold w
   linarith only [e,mul_le_mul_of_nonneg_left (show cos (2*f-b)-cos (2*f) ≤ cos (a+c)-z/2 by linarith) (by linarith : 0 ≤ q)]
 have ca := cos_le_cos_of_nonneg_of_le_pi ha (by linarith : 2*f ≤ π) (by linarith)
 have cc := cos_le_cos_of_nonneg_of_le_pi hc (by linarith : 2*f ≤ π) (by linarith)
 have cf := cos_le_cos_of_nonneg_of_le_pi hc (by linarith : f ≤ π) (by linarith)
 obtain ⟨l1,l2⟩ := side85 hp hr hL ea (by linarith)
 obtain ⟨r1,r2⟩ := side85 hq hr hR ec (by linarith)
 have s1 : 1+z < p+q := by linarith
 have s2 : 1+z^2 < p^2+q^2 := by
   linarith only [sq',mul_pos (by linarith : 0 < p*q) (show 0 < cos (a+c)-z/2 from hw)]
 have l3 : p^2+1+2*cos f*p ≤ L^2+2*p*q*w := by
   linarith only [l2,mul_le_mul_of_nonneg_left e' (by linarith : 0 ≤ p)]
 have r3 : q^2+1+2*cos f*q ≤ R^2 := by
   linarith only [r2,mul_le_mul_of_nonneg_left cf (by linarith : 0 ≤ q)]
 have eq : Q (cos f)=z := max_eq_right hz
 unfold Four
 constructor
 · unfold CE
   rw [eq]
   unfold w at l3
   linarith only [l3,r3,s2,sq',mul_le_mul_of_nonneg_left s1.le hs]
 · by_cases h : 8 < p+q+L+R
   · have k := (highConstants hs (cos_le_one _) hz).2.1
     have h' : z ≤ 2 := by rw [ez];linarith [cos_le_one (2*f)]
     change CP (cos f) ≤ 2*z at k
     linarith
   have ub : p*q < 31/10 := by
     have e1 : p+q ≤ 7/2 := by linarith
     linarith only [pow_le_pow_left₀ (by linarith) e1 2,sq_nonneg (p-q)]
   let A := √(p^2+1+2*cos f*p)
   have pn : 0 ≤ p := by linarith
   have qn : 0 ≤ q := by linarith
   have zn : 0 ≤ z := by linarith
   have aa : A^2=p^2+1+2*cos f*p := Real.sq_sqrt (by positivity)
   have an : 0 ≤ A := Real.sqrt_nonneg _
   have al : 17/10 ≤ A := by
     apply le_of_sq_le_sq _ an
     have cs : 1/2 ≤ cos f := by unfold z at hz;nlinarith
     linarith only [aa,show 1 ≤ p^2 by nlinarith,mul_le_mul cs hp (by norm_num) hs]
   have dl : A-L < 2*w := by
     apply lt_of_mul_lt_mul_right _ (show 0 ≤ A+L by linarith)
     linarith only [aa,l3,mul_lt_mul_of_pos_right (show p*q < A+L by linarith) hw]
   have rr : √(q^2+1+2*cos f*q) ≤ R := (Real.sqrt_le_iff).mpr ⟨by linarith,r3⟩
   have gp := gpair (C:=2*K (cos f)) (D:=√(1+z^2+2*z*cos f)) hs hz hp hq pq s1.le s2.le aa
     (Real.sq_sqrt (by positivity : 0 ≤ q^2+1+2*cos f*q)) (by linarith [ksq hs])
     (by rw [Real.sq_sqrt (by positivity)];ring) an (Real.sqrt_nonneg _)
   unfold CP
   rw [eq]
   unfold w at dl
   linarith only [gp,rr,dl,sum]
end Sweep

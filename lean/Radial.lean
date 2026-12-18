import PolygonSizes
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Sweep
set_option maxHeartbeats 3000000
abbrev V := Budget.V
def Q (s : ℝ) := max 1 (4*s^2-2)
def K (s : ℝ) := √((1+s)/2)
def CP (s : ℝ) := Q s - 3 + 2*K s + √(1+Q s ^2+2*Q s*s)
def CE (s : ℝ) := 2*Q s ^2 + 2*s*(1+Q s)
def Bound {n : ℕ} (s : ℝ) (f : Fin n → ℝ) :=
  (n:ℝ)+CE s < ∑ i, f i^2 ∧ (n:ℝ)+CP s < ∑ i, f i

structure Data {n : ℕ} (s : ℝ) (r f : Fin n → ℝ) : Prop where
  nn : ∀ i, 0 ≤ r i
  sep : ∀ i j, i ≠ j → 1 ≤ r i + r j
  unit : ∀ i, 1 ≤ f i
  edge : ∀ i, r i^2+r (finRotate n i)^2 + 2*s*(r i*r (finRotate n i)) < f i^2
  step : ∀ i, 1 ≤ r i^2+r (finRotate n (finRotate n i))^2 -
      (4*s^2-2)*r i*r (finRotate n (finRotate n i))
  mom : 6 ≤ n → (59*(n:ℝ)-154)/50 ≤ ∑ i, r i ^ 2

variable {n : ℕ} {s : ℝ} {r f : Fin n → ℝ}

lemma sqSum (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∑ i, y i ^ 2 ≤ (∑ i, y i)^2 := by
 rw [sq,Finset.sum_mul]
 exact sum_le_sum fun i hi => by
   rw [sq]
   exact mul_le_mul_of_nonneg_left (single_le_sum (f:=y) (fun j _ => hy j) hi) (hy i)

lemma baseline (hn : 3 ≤ n) (d : Data s r f) :
    ∃ (m b : ℝ) (z : Fin n → ℝ), 0 ≤ m ∧ m ≤ 1/2 ∧ b = 1-m ∧
    (∀ i, 0 ≤ z i) ∧ (∀ i, m ≤ b-z i) ∧ (∀ i, b-z i ≤ r i) ∧
    (∑ i, z i) = b-m ∧ (∑ i, z i ^ 2) = (b-m)^2 := by
 let _ : NeZero n := ⟨by omega⟩
 obtain ⟨a,_,ha⟩ := exists_min_image univ r univ_nonempty
 let m := min (r a) (1/2)
 let b := 1-m
 have hm : 0 ≤ m := le_min (d.nn _) (by norm_num)
 have hb : m ≤ 1/2 := min_le_right _ _
 refine ⟨m,b,fun i => if a=i then b-m else 0,hm,hb,rfl,?_,?_,?_,?_,?_⟩
 · intro i; dsimp only [b]; split <;> linarith
 · intro i; dsimp only [b]; split <;> linarith
 · intro i
   dsimp only; split
   · exact (by linarith [show m ≤ r i from (min_le_left _ _).trans (ha i (mem_univ i))])
   · rename_i h
     dsimp only [b,m]
     rcases le_total (r a) (1/2) with h'|h'
     · rw [min_eq_left h']; linarith [d.sep a i h]
     · rw [min_eq_right h']; linarith [ha i (mem_univ i)]
 · simp
 · simp [ite_pow]

lemma radiusCredit (hn : 6 ≤ n) (d : Data s r f) :
    ∃ t : Fin n → ℝ, (∀ i j, t i+t j ≤ r i*r j) ∧
     (n = 6 → 1 ≤ ∑ i, t i) ∧ (n = 7 → 6/5 ≤ ∑ i, t i) ∧
     (n:ℝ)/8 ≤ ∑ i, t i := by
 obtain ⟨m,b,z,hm,hm',hb,hz,hl,hr,ez,ez2⟩ := baseline (by omega) d
 let y := fun i => r i - (b-z i)
 have hy : ∀ i, 0 ≤ y i := fun i => sub_nonneg.mpr (hr i)
 let X := ∑ i, y i
 have hX : 0 ≤ X := sum_nonneg fun i _ => hy i
 let t := fun i => b^2/2-b*z i+m*y i
 have et : ∑ i, t i = (n:ℝ)*(b^2/2)-b*(b-m)+m*X := by
   simp only [t,X,sum_add_distrib,sum_sub_distrib,← mul_sum,ez,sum_const,card_univ,
     Fintype.card_fin,nsmul_eq_mul]
 have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
 have mom : (59*(n:ℝ)-154)/50 ≤ n*b^2-2*b*(b-m)+(b-m)^2+2*b*X+X^2 := by
   have h := Finset.sum_le_sum (s:=univ) (fun i _ =>
     show r i^2 ≤ b^2-2*b*z i+z i^2+2*b*y i+y i^2 by
       have h := mul_nonneg (hz i) (hy i)
       dsimp only [y] at h ⊢
       linarith)
   simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,ez,ez2,sum_const,card_univ,
     Fintype.card_fin,nsmul_eq_mul] at h
   unfold X
   linarith [sqSum y hy,d.mom hn]
 have mx := mul_nonneg hm hX
 refine ⟨t,?_,?_,?_,?_⟩
 · intro i j
   have h1 := mul_nonneg (hz i) (hz j)
   have h2 := mul_nonneg (hy i) (sub_nonneg.mpr (hl j))
   have h3 := mul_nonneg (hy j) (sub_nonneg.mpr (hl i))
   have h4 := mul_nonneg (hy i) (hy j)
   dsimp only [t,y] at h2 h3 h4 ⊢
   linarith
 · intro h
   have e : (n:ℝ)=6 := by exact_mod_cast h
   rw [e] at mom et
   rw [et]; by_contra! h
   have hb' : b ≤ 5/8 := by nlinarith
   have hx : X ≤ 1/2 := by by_contra! hh; nlinarith
   have he : b^2 ≤ (5/8:ℝ)^2 := by nlinarith
   nlinarith [mul_le_mul hb' hx hX (by norm_num : (0:ℝ) ≤ 5/8)]
 · intro h
   have e : (n:ℝ)=7 := by exact_mod_cast h
   rw [e] at mom et
   rw [et]; by_contra! h
   have hb' : b ≤ 5/8 := by nlinarith
   have hx : X ≤ 9/10 := by by_contra! hh; nlinarith
   have he : b^2 ≤ (5/8:ℝ)^2 := by nlinarith
   nlinarith [mul_le_mul hb' hx hX (by norm_num : (0:ℝ) ≤ 5/8)]
 · rw [et]
   have hh : 0 ≤ b^2-1/4 := by nlinarith
   nlinarith [mul_nonneg (sub_nonneg.mpr hn') hh]
lemma ksq (hs : 0 ≤ s) : K s ^2 = (1+s)/2 := Real.sq_sqrt (by positivity)
lemma klow (hs : 0 ≤ s) (hu : s ≤ 1) : (2+s)/3 ≤ K s := by
 apply (Real.le_sqrt (by positivity) (by positivity)).mpr
 nlinarith
lemma small (hs : 0 ≤ s) (hq : 4*s^2-2 ≤ 1) :
    CP s = 4*K s-2 ∧ CE s = 2+4*s := by
 have h : √(1+(1:ℝ)^2+2*1*s) = 2*K s := by
   rw [show 1+(1:ℝ)^2+2*1*s = (2*K s)^2 by rw [mul_pow,ksq hs];ring,
      Real.sqrt_sq (by unfold K; positivity)]
 unfold CP CE Q
 rw [max_eq_left hq,h]
 constructor <;> ring

lemma fromEnergy (hs : 0 ≤ s) (hu : s ≤ 1) (hq : 4*s^2-2 ≤ 1)
    (hf : ∀ i, 1 ≤ f i) (h : (n:ℝ)+8+8*s-8*K s < ∑ i, f i^2) : Bound s f := by
 have ht := Budget.total_excess univ f hf _ h
 rw [card_univ,Fintype.card_fin,show (n:ℝ)+8+8*s-8*K s-n+1=(4*K s-1)^2 by
    linarith [ksq hs] ,Real.sqrt_sq (by linarith [klow hs hu])] at ht
 unfold Bound
 rw [(small hs hq).1,(small hs hq).2]
 constructor
 · linarith [sq_nonneg (2*K s-1),ksq hs]
 · linarith

lemma credit_edge (hs : 0 ≤ s) (d : Data s r f) (t : Fin n → ℝ)
    (h : ∀ i j, t i+t j ≤ r i*r j) (i : Fin n) :
    (r i^2+2*s*t i)+(r (finRotate n i)^2+2*s*t (finRotate n i)) < f i^2 := by
 linarith only [d.edge i,mul_le_mul_of_nonneg_left (h i (finRotate n i)) (by positivity : 0 ≤ 2*s)]

lemma lowBig (hn : 7 ≤ n) (hs : 0 ≤ s) (hu : s ≤ 1) (hq : 4*s^2-2 ≤ 1)
    (d : Data s r f) : Bound s f := by
 let _ : NeZero n := ⟨by omega⟩
 obtain ⟨t,ht,_,h7,h8⟩ := radiusCredit (by omega) d
 have h := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => credit_edge hs d t ht i)
 rw [sum_add_distrib,Equiv.sum_comp (finRotate n) (fun i => r i^2+2*s*t i),
    sum_add_distrib,← mul_sum] at h
 apply fromEnergy hs hu hq d.unit
 have hm := d.mom (by omega)
 have hk := klow hs hu
 by_cases he : n = 7
 · have he' : (n:ℝ) = 7 := by exact_mod_cast he
   linarith [mul_le_mul_of_nonneg_left (h7 he) hs]
 · have h8' : 8 ≤ (n:ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
   linarith [mul_le_mul_of_nonneg_left ((show (1:ℝ) ≤ n/8 by linarith).trans h8) hs]

lemma sixSum (f : Fin 6 → ℝ) :
   ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5 := by
 simp only [Fin.sum_univ_succ]
 norm_num [Fin.succ]
 simp only [add_assoc]
 rfl
lemma three {a b c : ℝ} (hs : 0 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
 (h : 4+2*s < a^2+b^2+c^2) : 2+2*K s < a+b+c := by
 have t := ksq hs
 have h' : (2*K s)^2 < (a+b+c-2)^2 := by
   nlinarith only [h,t,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
 nlinarith only [ha,hb,hc,h',show 0 ≤ K s from Real.sqrt_nonneg _]

lemma lowSix {r f : Fin 6 → ℝ} (hs : 0 ≤ s) (hq : 4*s^2-2 ≤ 1)
    (d : Data s r f) : Bound s f := by
 obtain ⟨t,ht,h6,_,_⟩ := radiusCredit le_rfl d
 have hc := credit_edge hs d t ht
 let g := fun i => r i^2+2*s*t i
 have hg : 4+2*s ≤ ∑ i, g i := by
   unfold g
   rw [sum_add_distrib,← mul_sum]
   have hm := d.mom le_rfl
   norm_num at hm
   linarith [mul_le_mul_of_nonneg_left (h6 rfl) hs]
 rw [sixSum] at hg
 have e0 : g 0 + g 1 < f 0 ^ 2 := hc 0
 have e1 : g 1 + g 2 < f 1 ^ 2 := hc 1
 have e2 : g 2 + g 3 < f 2 ^ 2 := hc 2
 have e3 : g 3 + g 4 < f 3 ^ 2 := hc 3
 have e4 : g 4 + g 5 < f 4 ^ 2 := hc 4
 have e5 : g 5 + g 0 < f 5 ^ 2 := hc 5
 have x : 4+2*s < f 0^2+f 2^2+f 4^2 := by linarith
 have y : 4+2*s < f 1^2+f 3^2+f 5^2 := by linarith
 unfold Bound
 rw [sixSum,sixSum,(small hs hq).1,(small hs hq).2]
 norm_num only [Nat.cast_ofNat]
 constructor
 · linarith
 · linarith [three hs (d.unit 0) (d.unit 2) (d.unit 4) x,
     three hs (d.unit 1) (d.unit 3) (d.unit 5) y]
lemma convexStep {a b c q : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (he : 1 ≤ b^2+c^2-q*b*c) :
    1 ≤ a^2+c^2-q*a*c ∨ 1 ≤ (2-q)*c^2 := by
 rcases le_total (q*c) (b+c) with h|h
 · right; linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
 · left; linarith [mul_nonneg (sub_nonneg.mpr ha)
     (sub_nonneg.mpr (show a+b ≤ q*c by linarith))]

lemma forceLarge {a b m q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
 (ha : m ≤ a) (hb : a ≤ b) (hq : 1 ≤ q) (hq' : q ≤ 2)
 (he : 1 ≤ a^2+b^2-q*a*b) : 1+(q-1)*m ≤ b := by
 let F := 1+(q-1)*m
 have hf : 1 ≤ F := by unfold F; nlinarith
 have hf' : F ≤ (1+q)/2 := by unfold F; nlinarith
 have hF : m^2+F^2-q*m*F ≤ 1 := by
   unfold F
   linarith [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ m-m^2 by nlinarith)]
 have hF' : (2-q)*F^2 ≤ 1 := by
   have h := mul_le_mul_of_nonneg_left (show F^2 ≤ ((1+q)/2)^2 by nlinarith)
     (sub_nonneg.mpr hq')
   linarith [mul_nonneg (sq_nonneg (q-1)) (show 0 ≤ q+2 by linarith)]
 change F ≤ b
 by_contra! h
 rcases convexStep ha hb he with x|x
 · have hp : 0 < F+b-q*m := by nlinarith
   linarith [mul_pos (sub_pos.mpr h) hp]
 · have hq2 : q < 2 := by by_contra! hh; rw [show q=2 by linarith] at x; linarith
   linarith [mul_pos (sub_pos.mpr hq2) (show 0 < F^2-b^2 by nlinarith)]

lemma tripleLarge {a b c q : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hq : 1 ≤ q) (hq' : q ≤ 2)
    (e : 1 ≤ a^2+b^2-q*a*b) (e' : 1 ≤ b^2+c^2-q*b*c) :
    1+9/10*q ≤ b+c := by
 have b1 : 1 ≤ b := by simpa using forceLarge (m:=0) le_rfl (by norm_num) ha hb hq hq' e
 rcases convexStep b1 hc e' with h|h
 · have : q ≤ c := by nlinarith
   linarith
 · have hx : (2-q)*(9/10*q)^2 ≤ 1 := by
     linarith [mul_nonneg (sq_nonneg (q-4/3)) (show 0 ≤ q+2/3 by linarith)]
   by_contra! hh
   have hq2 : q < 2 := by by_contra! he; rw [show q=2 by linarith] at h; linarith
   linarith [mul_pos (sub_pos.mpr hq2) (show 0 < (9/10*q)^2-c^2 by nlinarith)]

lemma tripleMin {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : 1 ≤ q) (hq' : q ≤ 2)
    (e : 1 ≤ a^2+b^2-q*a*b) (e' : 1 ≤ b^2+c^2-q*b*c) (e'' : 1 ≤ c^2+a^2-q*c*a) :
    min a (min b c) + 1+9/10*q ≤ a+b+c := by
 have l := min_le_left a (min b c)
 have m := (min_le_right a (min b c)).trans (min_le_left b c)
 have n := (min_le_right a (min b c)).trans (min_le_right b c)
 by_cases habc : a ≤ b ∧ b ≤ c
 · linarith [tripleLarge ha habc.1 habc.2 hq hq' (by linarith) (by linarith)]
 by_cases hacb : a ≤ c ∧ c ≤ b
 · linarith [tripleLarge ha hacb.1 hacb.2 hq hq' (by linarith) (by linarith)]
 by_cases hbac : b ≤ a ∧ a ≤ c
 · linarith [tripleLarge hb hbac.1 hbac.2 hq hq' (by linarith) (by linarith)]
 by_cases hbca : b ≤ c ∧ c ≤ a
 · linarith [tripleLarge hb hbca.1 hbca.2 hq hq' (by linarith) (by linarith)]
 by_cases hcab : c ≤ a ∧ a ≤ b
 · linarith [tripleLarge hc hcab.1 hcab.2 hq hq' (by linarith) (by linarith)]
 by_cases hcba : c ≤ b ∧ b ≤ a
 · linarith [tripleLarge hc hcba.1 hcba.2 hq hq' (by linarith) (by linarith)]
 grind
lemma sixRad {r f : Fin 6 → ℝ} (hq : 1 ≤ 4*s^2-2) (hq' : 4*s^2-2 ≤ 2)
   (d : Data s r f) : 3+18/10*(4*s^2-2) ≤ ∑ i, r i := by
 let q := 4*s^2-2
 have e0 : 1 ≤ r 0 ^2+r 2 ^2-q*r 0*r 2 := d.step 0
 have e1 : 1 ≤ r 1 ^2+r 3 ^2-q*r 1*r 3 := d.step 1
 have e2 : 1 ≤ r 2 ^2+r 4 ^2-q*r 2*r 4 := d.step 2
 have e3 : 1 ≤ r 3 ^2+r 5 ^2-q*r 3*r 5 := d.step 3
 have e4 : 1 ≤ r 4 ^2+r 0 ^2-q*r 4*r 0 := d.step 4
 have e5 : 1 ≤ r 5 ^2+r 1 ^2-q*r 5*r 1 := d.step 5
 have t1 := tripleMin (d.nn 0) (d.nn 2) (d.nn 4) hq hq' e0 e2 e4
 have t2 := tripleMin (d.nn 1) (d.nn 3) (d.nn 5) hq hq' e1 e3 e5
 have h : 1 ≤ min (r 0) (min (r 2) (r 4)) + min (r 1) (min (r 3) (r 5)) := by
   simp only [min_def]
   split_ifs <;> apply d.sep <;> decide
 rw [sixSum]
 linarith only [t1,t2,h]
end Sweep

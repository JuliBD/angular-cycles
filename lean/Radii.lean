import angular
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
/-- The moment estimates, presented for subsets of this configuration. -/
def Packing (r : I → ℝ) : Prop :=
 ∀ F : Finset I, (if F.card = 5 then 3.4 else if F.card = 4 then 2 else
   if F.card = 3 then 1 else if F.card = 2 then 0.5 else 0 : ℝ) ≤ ∑ i ∈ F, r i ^ 2

lemma trunc {r : I → ℝ} (p : Packing r) (t : ℝ)
    (ht : t = 0.5 ∨ t = 1 ∨ t = 1.4) :
    (if t = 0.5 then 2 else if t = 1 then 3 else 3.4 : ℝ) ≤ ∑ i, min (r i ^2) t := by
 let F := univ.filter (fun i => r i ^2 ≤ t)
 have h : (∑ i, min (r i ^2) t) = (∑ i ∈ F, r i^2) + (5-(F.card:ℝ))*t := by
   rw [← sum_add_sum_compl F]
   congr 1
   · exact sum_congr rfl fun i hi => min_eq_left (mem_filter.mp hi).2
   · calc
      _ = ∑ _i ∈ Fᶜ, t := sum_congr rfl fun i hi => min_eq_right (by
        have hn := mem_compl.mp hi
        simp [F] at hn
        exact hn.le)
      _ = _ := by
        have h := card_le_univ F
        rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub h]
        simp [I]
 rw [h]
 have g := p F
 have hF : F.card ≤ 5 := by simpa [I] using card_le_univ F
 interval_cases hc : F.card <;> rcases ht with rfl|rfl|rfl <;>
   norm_num at g ⊢ <;> linarith

lemma lowerRadius (x : ℝ) (hx : 0 ≤ x) :
    0.828*min (x^2) 0.5 + 0.128*min (x^2) 1 + 0.458*min (x^2) 1.4 ≤ x := by
 by_cases h : x^2 ≤ 0.5
 · rw [min_eq_left h,min_eq_left (by linarith : x^2 ≤ 1),min_eq_left (by linarith : x^2 ≤ 1.4)]
   have : x ≤ 0.7072 := by nlinarith
   nlinarith
 rw [min_eq_right (le_of_not_ge h)]
 by_cases j : x^2 ≤ 1
 · rw [min_eq_left j,min_eq_left (by linarith : x^2 ≤ 1.4)]
   have : 0.707 ≤ x := by nlinarith
   have : x ≤ 1 := by nlinarith
   nlinarith [mul_nonneg (show 0 ≤ x-0.707 by linarith) (show 0 ≤ 1-x by linarith)]
 rw [min_eq_right (le_of_not_ge j)]
 have hx' : 1 ≤ x := by nlinarith
 rcases le_total (x^2) 1.4 with l|l
 · rw [min_eq_left l]
   have : x ≤ 1.1833 := by nlinarith
   nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1.1833-x by linarith)]
 · rw [min_eq_right l]
   nlinarith
lemma sumRadius {r : I → ℝ} (p : Packing r) (hn : ∀ i, 0 ≤ r i) : 3.59 < ∑ i, r i := by
 have l := sum_le_sum (s:=univ) (fun i _ => lowerRadius _ (hn i))
 simp only [sum_add_distrib,← mul_sum] at l
 have a := trunc p 0.5 (by simp)
 have b := trunc p 1 (by simp)
 have c := trunc p 1.4 (by simp)
 norm_num at a b c
 linarith
variable {r : I → ℝ} {m : ℝ}
structure Base (r : I → ℝ) (m : ℝ) : Prop where
 lo : 0 < m
 hi : m ≤ 1/2
 first : m ≤ r 0
 rest : ∀ i, i ≠ 0 → 1-m ≤ r i
 pack : Packing r

lemma Base.all (d : Base r m) (i : I) : m ≤ r i := by
 by_cases h : i = 0
 · rw [h];exact d.first
 · linarith [d.hi,d.rest i h]

lemma Base.sum (d : Base r m) : 3.59 < ∑ i, r i :=
 sumRadius d.pack fun i => d.lo.le.trans (d.all i)

lemma Base.moment (d : Base r m) : 3.4 ≤ M r := by
 simpa [M,I] using d.pack univ

lemma Base.prod (d : Base r m) : (∑ i, r i)-1-m*(1-m) ≤ A r := by
 have b := d.first
 have c := d.rest 1 (by decide)
 have e := d.rest 2 (by decide)
 have f := d.rest 3 (by decide)
 have g := d.rest 4 (by decide)
 have t : 0 ≤ 1-2*m := by linarith [d.hi]
 change _ ≤ ∑ i : Fin 5, r i*r (N i)
 simp [I,Fin.sum_univ_succ]
 linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c),
   mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr e),
   mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f),
   mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr g),
   mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr b),
   mul_nonneg t (sub_nonneg.mpr b),mul_nonneg t (sub_nonneg.mpr e),mul_nonneg t (sub_nonneg.mpr f)]

lemma Base.edge (d : Base r m) (i : I) :
   m*(1-m) ≤ r i*r (N i) := by
 by_cases h : i = 0
 · subst i
   exact mul_le_mul d.first (d.rest 1 (by decide)) (by linarith [d.hi]) (d.lo.le.trans d.first)
 · rw [mul_comm m]
   exact mul_le_mul (d.rest i h) (d.all _) d.lo.le (d.lo.le.trans (d.all _))

lemma Base.path (d : Base r m) (i : I) :
   1.3 < A r - r i*r (N i) := by
 have e := d.lo
 have h := mul_lt_mul_of_pos_left d.sum e
 have g := d.hi
 have b := d.first
 have c := d.rest 1 (by decide)
 have u := d.rest 2 (by decide)
 have f := d.rest 3 (by decide)
 have z := d.rest 4 (by decide)
 have q : ∀ j : I, 0 ≤ m*(r j-m) := fun j => mul_nonneg e.le (sub_nonneg.mpr (d.all j))
 have k : ∀ j : I, j ≠ 0 → 0 ≤ m*(r j-(1-m)) := fun j hj => mul_nonneg e.le (sub_nonneg.mpr (d.rest j hj))
 have l : ∀ j : I, m*(r j+r (N j))-m^2 ≤ r j*r (N j) := by
   intro j
   linarith only [mul_nonneg (sub_nonneg.mpr (d.all j)) (sub_nonneg.mpr (d.all (N j)))]
 have p : ∀ j : I, j ≠ 0 → N j ≠ 0 → m*(r j+r (N j))-m^2+(1-2*m)^2 ≤ r j*r (N j) := by
   intro j hj hj'
   have t : 0 ≤ 1-2*m := by linarith
   have a := d.rest j hj
   have a' := d.rest _ hj'
   linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr a'),
     mul_nonneg t (sub_nonneg.mpr a),mul_nonneg t (sub_nonneg.mpr a')]
 unfold A
 simp [I,Fin.sum_univ_succ] at h ⊢
 fin_cases i <;> norm_num [N] <;>
   linarith! only [h,q 0,k 1 (by decide),k 2 (by decide),k 3 (by decide),k 4 (by decide),
     l 0,l 4,p 1 (by decide) (by decide),p 2 (by decide) (by decide),p 3 (by decide) (by decide),
     sq_nonneg (m-0.4),mul_nonneg e.le (show 0 ≤ 1-2*m by linarith),sq_nonneg (1-2*m)]
lemma Base.more (d : Base r m) (hm : r 0 = m) (h : m < 0.2) : 2.56 < A r := by
 have b : 3.72 ≤ ∑ i, r i := by
   by_contra! hh
   have h1 := d.rest 1 (by decide)
   have h2 := d.rest 2 (by decide)
   have h3 := d.rest 3 (by decide)
   have h4 := d.rest 4 (by decide)
   have H := d.moment
   unfold M at H
   simp [I,Fin.sum_univ_succ,hm] at H hh
   have p (a : ℝ) (ha : 1-m ≤ a) (hu : a ≤ 1.2) : a^2 ≤ (2.2-m)*a-1.2*(1-m) := by
     linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]
   linarith only [H,p _ h1 (by linarith),p _ h2 (by linarith),p _ h3 (by linarith),p _ h4 (by linarith),
     mul_lt_mul_of_pos_left hh (show 0 < 2.2-m by linarith),d.lo,mul_pos d.lo (sub_pos.mpr h)]
 linarith only [b,d.prod,h,sq_nonneg (m-0.2)]

lemma Base.full (d : Base r m) : 2.34 < A r := by
 linarith only [d.sum,d.prod,sq_nonneg (m-0.5)]
end Direct

import Radial
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Sweep
set_option maxHeartbeats 3000000
variable {n : ℕ} {s : ℝ} {r f : Fin n → ℝ}
lemma sumRad (hn : 7 ≤ n) (hq : 1 ≤ 4*s^2-2) (hq' : 4*s^2-2 ≤ 2)
   (d : Data s r f) :
   (n:ℝ)-1 ≤ ∑ i, r i ∨ (n:ℝ)*(2+(4*s^2-2))/4 ≤ ∑ i, r i := by
 obtain ⟨m,b,z,hm,hm',hb,hz,hl,hr,ez,_⟩ := baseline (by omega) d
 let q := 4*s^2-2
 let T := (finRotate n).trans (finRotate n)
 have pair : ∀ i, 1+(q-1)*m+b ≤ (r i+z i)+(r (T i)+z (T i)) := by
   intro i
   have h : 1 ≤ r i^2+r (T i)^2-q*r i*r (T i) := d.step i
   rcases le_total (r i) (r (T i)) with hh|hh
   · have a := forceLarge hm hm' ((hl i).trans (hr i)) hh hq hq' h
     dsimp only [q] at *
     linarith only [a,hz (T i),hr i]
   · have a := forceLarge hm hm' ((hl _).trans (hr _)) hh hq hq' (by dsimp only [q] at h; linarith only [h])
     dsimp only [q] at *
     linarith only [a,hz i,hr (T i)]
 have H := sum_le_sum (s:=univ) (fun i _ => pair i)
 rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,
    Equiv.sum_comp T (fun i => r i+z i),sum_add_distrib,ez] at H
 rw [hb] at H
 unfold q at H
 rcases le_total 0 ((n:ℝ)*(4*s^2-2-2)+4) with a|a
 · left; linarith only [H,mul_nonneg a hm]
 · right; linarith only [H,mul_nonpos_of_nonpos_of_nonneg a (sub_nonneg.mpr hm')]

lemma highConstants (hs : 0 ≤ s) (hu : s ≤ 1) (hq : 1 ≤ 4*s^2-2) :
   24/25 ≤ K s ∧ CP s ≤ 2*(4*s^2-2) ∧ CE s ≤ 2*(4*s^2-2)^2+2*(1+(4*s^2-2)) := by
 have hs' : 43/50 ≤ s := by nlinarith
 have hk : 24/25 ≤ K s := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
 have hku : K s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
 unfold CP CE Q
 rw [max_eq_right hq]
 have h : √(1+(4*s^2-2)^2+2*(4*s^2-2)*s) ≤ 1+(4*s^2-2) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith [mul_nonneg (show 0 ≤ 4*s^2-2 by linarith) (sub_nonneg.mpr hu)]⟩
 exact ⟨hk,by linarith,by linarith [mul_nonneg (show 0 ≤ 4*s^2-2 by linarith) (sub_nonneg.mpr hu)]⟩
lemma estimate {N q S : ℝ} (hn : 7 ≤ N) (hq : 1 ≤ q) (hu : q ≤ 2)
    (h7 : N < 8 → q ≤ 3/2)
    (h : N-1 ≤ S ∨ N*(2+q)/4 ≤ S) :
    N+2*q ≤ 48/25*S ∧ N*(N+2*q^2+2*(1+q)) ≤ (48/25*S)^2 := by
 rcases h with h|h
 · have he : N+2*q ≤ 48/25*S := by linarith
   refine ⟨he,?_⟩
   have e := pow_le_pow_left₀ (by linarith : 0 ≤ 48/25*(N-1))
     (show 48/25*(N-1) ≤ 48/25*S by linarith) 2
   rcases le_or_gt 8 N with a|a
   · have hq' : 2*q^2+2*(1+q) ≤ 14 := by nlinarith
     nlinarith only [e,a,mul_le_mul_of_nonneg_left hq' (show 0 ≤ N by linarith)]
   · have hq' : 2*q^2+2*(1+q) ≤ 10 := by nlinarith [h7 a]
     nlinarith only [e,hn,mul_le_mul_of_nonneg_left hq' (show 0 ≤ N by linarith)]
 · have ha : 0 ≤ N := by linarith
   have he : N+2*q ≤ 48/25*S := by nlinarith
   refine ⟨he,?_⟩
   have e := pow_le_pow_left₀ (by positivity : 0 ≤ 48/25*(N*(2+q)/4))
     (show 48/25*(N*(2+q)/4) ≤ 48/25*S by linarith) 2
   have h1 : N+2*q^2+2*(1+q) ≤ N*(12/25*(2+q))^2 := by
     have hh : 0 ≤ (12/25*(2+q))^2-1 := by nlinarith
     nlinarith only [hq,hu,mul_nonneg (sub_nonneg.mpr hn) hh,
       mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)]
   linarith only [e,mul_le_mul_of_nonneg_left h1 ha]

lemma high (hn : 6 ≤ n) (hs : 0 ≤ s) (hu : s ≤ 1) (hq : 1 ≤ 4*s^2-2)
    (h7 : n = 7 → 4*s^2-2 ≤ 3/2) (d : Data s r f) : Bound s f := by
 let _ : NeZero n := ⟨by omega⟩
 have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
 have hq' : 4*s^2-2 ≤ 2 := by nlinarith
 obtain ⟨hk,hp,he⟩ := highConstants hs hu hq
 have pair : ∀ i, 24/25*(r i+r (finRotate n i)) < f i := by
   intro i
   have h1 : (K s*(r i+r (finRotate n i)))^2 < f i^2 := by
     rw [mul_pow,ksq hs]
     linarith only [d.edge i,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (r i-r (finRotate n i)))]
   have h2 := mul_le_mul_of_nonneg_right hk (add_nonneg (d.nn i) (d.nn (finRotate n i)))
   nlinarith only [h1,h2,d.unit i,d.nn i,d.nn (finRotate n i)]
 have H := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => pair i)
 rw [← mul_sum,sum_add_distrib,Equiv.sum_comp (finRotate n) r] at H
 have hA : (n:ℝ)+2*(4*s^2-2) ≤ 48/25*∑ i, r i ∧
     (n:ℝ)*(n+2*(4*s^2-2)^2+2*(1+(4*s^2-2))) ≤ (48/25*∑ i, r i)^2 := by
   by_cases h : n = 6
   · subst n
     have hh := sixRad hq hq' d
     norm_num only [Nat.cast_ofNat]
     generalize 4*s^2-2 = q at hh hq hq' ⊢
     constructor
     · linarith
     · nlinarith only [hq,hq',hh]
   have h' : 7 ≤ n := by omega
   apply estimate (by exact_mod_cast h') hq hq' _ (sumRad h' hq hq' d)
   intro h8
   have h8' : n < 8 := by exact_mod_cast h8
   exact h7 (by omega)
 have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) f
 simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hcs
 refine ⟨?_,by linarith only [H,hA.1,hp]⟩
 apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) n)
 have hh := pow_lt_pow_left₀ (show 48/25*∑ i,r i < ∑ i,f i by linarith) (by linarith [hA.1]) (show (2:ℕ) ≠ 0 by decide)
 linarith only [hcs,hA.2,hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]
variable {φ : ℝ} {v : Fin n → V}
def View (φ : ℝ) (v : Fin n → V) :=
 ∀ i, angle (v i) (-(v (finRotate n i))) < φ
def Apart (v : Fin n → V) :=
 ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j)
lemma View.nz (hu : φ ≤ π/2) (ha : View φ v) (i : Fin n) : v i ≠ 0 := by
 intro h
 have a := ha i
 rw [h,angle_zero_left] at a
 linarith

lemma edgeAngle {x y : V} (hu : φ ≤ π/2) (ha : angle x (-y) < φ) :
 ‖x‖^2+‖y‖^2+2*cos φ*(‖x‖*‖y‖) < dist x y ^ 2 := by
 have hx : x ≠ 0 := by intro h; rw [h,angle_zero_left] at ha;linarith
 have hy : y ≠ 0 := by intro h; rw [h,neg_zero,angle_zero_right] at ha;linarith
 have h := mul_lt_mul_of_pos_right (Real.cos_lt_cos_of_nonneg_of_le_pi
    (angle_nonneg _ _) (by linarith [Real.pi_pos]) ha)
    (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (neg_ne_zero.mpr hy)))
 rw [cos_angle_mul_norm_mul_norm,norm_neg,inner_neg_right] at h
 rw [dist_eq_norm,Budget.dotD]
 linarith

lemma stepAngle {x y z : V} (hu : φ ≤ π/2)
 (ha : angle x (-y) < φ) (hb : angle y (-z) < φ) :
 dist x z ^ 2 ≤ ‖x‖^2+‖z‖^2-(4*cos φ^2-2)*‖x‖*‖z‖ := by
 have h := angle_le_angle_add_angle x (-y) z
 rw [angle_neg_left] at h
 rw [angle_neg_right] at hb
 have h' := mul_le_mul_of_nonneg_right (Real.cos_le_cos_of_nonneg_of_le_pi
    (angle_nonneg x z) (show 2*φ ≤ π by linarith) (by linarith))
    (mul_nonneg (norm_nonneg x) (norm_nonneg z))
 rw [cos_angle_mul_norm_mul_norm,cos_two_mul] at h'
 rw [dist_eq_norm,Budget.dotD]
 linarith

lemma Apart.unit (hn : 3 ≤ n) (hv : Apart v) (i : Fin n) : 1 ≤ Budget.cost v i := by
 apply hv
 intro h
 have hh := congrArg Fin.val h
 cases n with
 | zero => omega
 | succ m =>
   by_cases hm : i.val < m
   · have hrot := finRotate_of_lt hm
     simp [hrot] at hh
   · have hi : i = Fin.last m := Fin.ext (by simp;omega)
     rw [hi,finRotate_last,Fin.val_last] at hh
     simp at hh
     omega

lemma toData (hn : 6 ≤ n) (hu : φ ≤ π/2) (hv : Apart v) (ha : View φ v) :
 Data (cos φ) (fun i => ‖v i‖) (Budget.cost v) := by
 refine ⟨fun _ => norm_nonneg _,fun i j h => (hv i j h).trans (dist_le_norm_add_norm _ _),
    hv.unit (by omega),fun i => edgeAngle hu (ha i),?_,?_⟩
 · intro i
   have h : i ≠ finRotate n (finRotate n i) := by
     intro e
     have hh := congrArg Fin.val e
     let _ : NeZero n := ⟨by omega⟩
     rw [finRotate_apply,finRotate_apply,add_assoc,Fin.val_add,Fin.val_add] at hh
     have hone : (1:Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1<n)
     rw [hone] at hh
     rw [Nat.mod_eq_of_lt (by omega : 1+1<n)] at hh
     rcases lt_or_ge (i.val+2) n with h|h
     · rw [Nat.mod_eq_of_lt h] at hh;omega
     · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : i.val+2-n<n)] at hh;omega
   apply le_trans _ (stepAngle hu (ha i) (ha _))
   nlinarith [hv _ _ h]
 · intro h
   have hm := Budget.moment_linear h (fun i => Budget.coord (v i)) (by
     intro i j hij
     have H : Budget.coord (v i) - Budget.coord (v j) = Budget.coord (v i - v j) := by
       apply Complex.ext <;> simp [Budget.coord]
     rw [H,Budget.coord_norm,← dist_eq_norm]
     nlinarith [hv i j hij])
   simpa only [Budget.coord_norm] using hm

lemma odd5 {v : Fin 5 → V} (hu : φ ≤ π/2) (ha : View φ v) : π/5 < φ := by
 have h0 : angle (v 0) (-v 1) < φ := by
   exact ha 0
 have h1 : angle (-v 1) (v 2) < φ := by
   rw [angle_neg_left,← angle_neg_right]
   exact ha 1
 have h2 : angle (v 2) (-v 3) < φ := by
   exact ha 2
 have h3 : angle (-v 3) (v 4) < φ := by
   rw [angle_neg_left,← angle_neg_right]
   exact ha 3
 have h4 : angle (v 4) (-v 0) < φ := by
   exact ha 4
 have t1 := angle_le_angle_add_angle (v 0) (-v 1) (v 2)
 have t2 := angle_le_angle_add_angle (v 0) (v 2) (-v 3)
 have t3 := angle_le_angle_add_angle (v 0) (-v 3) (v 4)
 have t4 := angle_le_angle_add_angle (v 0) (v 4) (-v 0)
 rw [angle_self_neg_of_nonzero (ha.nz hu 0)] at t4
 linarith

lemma odd7 {v : Fin 7 → V} (hu : φ ≤ π/2) (ha : View φ v) : π/7 < φ := by
 have h0 : angle (v 0) (-v 1) < φ := by
   exact ha 0
 have h1 : angle (-v 1) (v 2) < φ := by
   rw [angle_neg_left,← angle_neg_right]
   exact ha 1
 have h2 : angle (v 2) (-v 3) < φ := by
   exact ha 2
 have h3 : angle (-v 3) (v 4) < φ := by
   rw [angle_neg_left,← angle_neg_right]
   exact ha 3
 have h4 : angle (v 4) (-v 5) < φ := by
   exact ha 4
 have h5 : angle (-v 5) (v 6) < φ := by
   rw [angle_neg_left,← angle_neg_right]
   exact ha 5
 have h6 : angle (v 6) (-v 0) < φ := by
   exact ha 6
 have t1 := angle_le_angle_add_angle (v 0) (-v 1) (v 2)
 have t2 := angle_le_angle_add_angle (v 0) (v 2) (-v 3)
 have t3 := angle_le_angle_add_angle (v 0) (-v 3) (v 4)
 have t4 := angle_le_angle_add_angle (v 0) (v 4) (-v 5)
 have t5 := angle_le_angle_add_angle (v 0) (-v 5) (v 6)
 have t6 := angle_le_angle_add_angle (v 0) (v 6) (-v 0)
 rw [angle_self_neg_of_nonzero (ha.nz hu 0)] at t6
 linarith

lemma odd3 {v : Fin 3 → V} (hu : φ ≤ π/2) (ha : View φ v) : π/3 < φ := by
 have h0 : angle (v 0) (-v 1) < φ := by
   exact ha 0
 have h1 : angle (-v 1) (v 2) < φ := by
   rw [angle_neg_left,← angle_neg_right]
   exact ha 1
 have h2 : angle (v 2) (-v 0) < φ := by
   exact ha 2
 have t1 := angle_le_angle_add_angle (v 0) (-v 1) (v 2)
 have t2 := angle_le_angle_add_angle (v 0) (v 2) (-v 0)
 rw [angle_self_neg_of_nonzero (ha.nz hu 0)] at t2
 linarith
lemma limit7 {v : Fin 7 → V} (hu : φ ≤ π/2) (ha : View φ v) : 4*cos φ^2-2 ≤ 3/2 := by
 have hp := odd7 hu ha
 have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/4 by positivity)
    (show 2*φ ≤ π by linarith) (by linarith [Real.pi_pos])
 rw [cos_two_mul,Real.cos_pi_div_four] at h
 linarith [show √2 ≤ 3/2 by apply Real.sqrt_le_iff.mpr;norm_num]

lemma limit5 {v : Fin 5 → V} (hu : φ ≤ π/2) (ha : View φ v) : cos φ < 81/100 := by
 have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (odd5 hu ha)
 rw [cos_pi_div_five] at h
 linarith [show √5 ≤ 224/100 by apply Real.sqrt_le_iff.mpr;norm_num]
theorem sixUp (hn : 6 ≤ n) (hp : 0 < φ) (hu : φ ≤ π/2)
  (hv : Apart v) (ha : View φ v) : Bound (cos φ) (Budget.cost v) := by
 have hs := Real.cos_nonneg_of_mem_Icc (show φ ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hu⟩)
 have d := toData hn hu hv ha
 rcases le_total (4*cos φ^2-2) 1 with hq|hq
 · by_cases h : n = 6
   · subst n
     exact lowSix hs hq d
   exact lowBig (by omega) hs (cos_le_one _) hq d
 · apply high hn hs (cos_le_one _) hq _ d
   rintro rfl
   exact limit7 hu ha
end Sweep
#print axioms Sweep.sixUp

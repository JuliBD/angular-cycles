import Directions
import HighAngle
import AnalyticFive
open InnerProductGeometry Real Set
open scoped RealInnerProductSpace
namespace Sweep
set_option maxHeartbeats 3000000
lemma finish {f b l a c p q r L R : ℝ} (d : Corner f b l a c p q r L R) : Four f p q L R := by
 rcases le_total (4*cos f^2-2) 1 with h|h
 · exact low d h
 · exact tall d h

lemma adjacent {A B : V} {f : ℝ} (h : angle A (-B) < f) : angle (-B) A < f := by rwa [angle_comm]
lemma reversed {A B : V} {f : ℝ} (h : angle A (-B) < f) : angle (-A) B < f := by
 rwa [angle_neg_left,←angle_neg_right]
lemma negative {A B : V} {f : ℝ} (hu : f ≤ π/2) (h : angle A (-B) < f) : ⟪A,B⟫ < 0 := by
 have hh := facing hu h
 rwa [inner_neg_right,neg_pos] at hh
lemma corner {A B C D : V} {f : ℝ} (hf : 0 < f) (hu : f ≤ π/2)
 (hA : 1 ≤ dist A D) (hB : 1 ≤ dist B D) (hC : 1 ≤ dist C D)
 (hAB : 1 ≤ dist A B) (hBC : 1 ≤ dist B C) (hAC : 1 ≤ dist A C)
 (ha : angle D (-A) < f) (hc : angle C (-D) < f)
 (hab : angle A (-B) < f) (hcb : angle B (-C) < f)
 (hd : D ∈ convexHull ℝ ({A,B,C} : Set V)) :
 Four f (dist A B) (dist B C) (dist C D) (dist D A) := by
 have hz : -D ≠ 0 := by intro e;rw [e,angle_zero_right] at hc;linarith
 rw [dist_comm D A,dist_comm B C]
 rw [dist_comm B D] at hB
 rw [dist_comm B C] at hBC
 simp only [dist_eq_norm] at hA hB hC hAB hBC hAC ⊢
 obtain ⟨hw,hs⟩ := selectDir hd (facing hu (reversed ha)) (facing hu (adjacent hc))
   (norm_pos_iff.mp (by linarith))
 have a : angle (-D) (A-D- -D) < f := by rw [sub_neg_eq_add,sub_add_cancel]; exact reversed ha
 have c : angle (-D) (C-D- -D) < f := by rw [sub_neg_eq_add,sub_add_cancel]; exact adjacent hc
 have ab : angle (-D+(D-B)) (A-D- -D) < f := by
   rw [show -D+(D-B) = -B by abel,sub_neg_eq_add,sub_add_cancel];exact adjacent hab
 have cb : angle (-D+(D-B)) (C-D- -D) < f := by
   rw [show -D+(D-B) = -B by abel,sub_neg_eq_add,sub_add_cancel];exact reversed hcb
 have al : 1 ≤ ‖A-D+(D-B)‖ := by rwa [show A-D+(D-B) = A-B by abel]
 have cl : 1 ≤ ‖C-D+(D-B)‖ := by rwa [show C-D+(D-B) = C-B by abel]
 rcases hs with h|h
 · obtain ⟨_,_,_,_,d⟩ := orient hf hu hz hw h a c ab hA hC hB al cl (by rwa [sub_sub_sub_cancel_right])
   have hh := finish d
   rw [show A-D+(D-B) = A-B by abel,show C-D+(D-B) = C-B by abel] at hh
   unfold Four at hh ⊢
   constructor <;> linarith only [hh.1,hh.2]
 · obtain ⟨_,_,_,_,d⟩ := orient hf hu hz hw h c a cb hC hA hB cl al (by rwa [sub_sub_sub_cancel_right,norm_sub_rev])
   have hh := finish d
   rw [show A-D+(D-B) = A-B by abel,show C-D+(D-B) = C-B by abel] at hh
   unfold Four at hh ⊢
   constructor <;> linarith only [hh.1,hh.2]
lemma quad
 {f : ℝ} (hf : 0 < f) (hu : f ≤ π/2) (A B C D : V)
 (ab : 1 ≤ dist A B) (bc : 1 ≤ dist B C) (cd : 1 ≤ dist C D)
 (da : 1 ≤ dist D A) (ac : 1 ≤ dist A C) (bd : 1 ≤ dist B D)
 (ha : angle A (-B) < f) (hb : angle B (-C) < f) (hc : angle C (-D) < f) (hd : angle D (-A) < f)
 (h1 : ∀ x, x ∈ segment ℝ A B → x ∈ segment ℝ C D → False)
 (h2 : ∀ x, x ∈ segment ℝ B C → x ∈ segment ℝ D A → False) :
 Four f (dist A B) (dist B C) (dist C D) (dist D A) := by
 have ad : 1 ≤ dist A D := by rw [dist_comm];exact da
 have ba : 1 ≤ dist B A := by rw [dist_comm];exact ab
 have cb : 1 ≤ dist C B := by rw [dist_comm];exact bc
 have dc : 1 ≤ dist D C := by rw [dist_comm];exact cd
 have ca : 1 ≤ dist C A := by rw [dist_comm];exact ac
 have db : 1 ≤ dist D B := by rw [dist_comm];exact bd
 rcases Budget.inside A B C D h1 h2 (fun _ => Budget.negseg (negative hu ha) (negative hu hb) (negative hu hc) (negative hu hd)) with h|h|h|h
 · exact corner hf hu ad bd cd ab bc ac hd hc ha hb h
 · have H := corner hf hu ba ca da bc cd bd ha hd hb hc h
   unfold Four at H ⊢
   constructor <;> linarith [H.1,H.2]
 · have H := corner hf hu cb db ab cd da ca hb ha hc hd h
   unfold Four at H ⊢
   constructor <;> linarith [H.1,H.2]
 · have H := corner hf hu dc ac bc da ab db hc hb hd ha h
   unfold Four at H ⊢
   constructor <;> linarith [H.1,H.2]


theorem four {f : ℝ} {v : Fin 4 → V} (hf : 0 < f) (hu : f ≤ π/2)
 (hsep : Apart v) (H : View f v) (hs : Budget.clean v) : Bound (cos f) (Budget.cost v) := by
 have he4 := quad hf hu (v 0) (v 1) (v 2) (v 3)
    (hsep 0 1 (by decide)) (hsep 1 2 (by decide)) (hsep 2 3 (by decide))
    (hsep 3 0 (by decide)) (hsep 0 2 (by decide)) (hsep 1 3 (by decide))
    (H 0) (H 1) (H 2) (H 3)
    (hs 0 2 (by decide) (by decide) (by decide)) (hs 1 3 (by decide) (by decide) (by decide))
 unfold Bound
 rw [Fin.sum_univ_four,Fin.sum_univ_four]
 norm_num only [Nat.cast_ofNat]
 exact he4
end Sweep
open InnerProductGeometry Real
namespace Sweep
open Budget (clean cost)
set_option maxHeartbeats 2000000
theorem normalized {n : ℕ} (hn : 4 ≤ n) {f : ℝ} (hf : 0 < f) (hu : f ≤ π/2)
  {v : Fin n → V} (hs : n = 4 → clean v) (hv : Apart v) (ha : View f v) :
  Bound (cos f) (cost v) := by
 by_cases h : n = 4
 · subst n;exact four hf hu hv ha (hs rfl)
 by_cases h' : n = 5
 · subst n;exact five hf hu hv ha
 exact sixUp (by omega) hf hu hv ha

def Viewed {n : ℕ} (v : Fin n → V) (O : V) (θ : ℝ) :=
  ∀ i, θ < angle (v i-O) (v (finRotate n i)-O)

theorem angle_totals {n : ℕ} (hn : 4 ≤ n) (v : Fin n → V)
    (hs : n = 4 → clean v) (O : V) (δ θ : ℝ) (hd : 0 < δ)
    (ht : π/2 ≤ θ) (ht' : θ < π)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : Viewed v O θ) :
    ((n:ℝ)+CE (cos (π-θ)))*δ^2 < ∑ i, cost v i ^ 2 ∧
    ((n:ℝ)+CP (cos (π-θ)))*δ < ∑ i, cost v i := by
 let F : V → V := fun x => δ⁻¹ • (x-O)
 have hf : ∀ a b, dist (F a) (F b) = δ⁻¹ * dist a b := by
  intro a b
  simp only [F,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)]
 have fi : Function.Injective F := by
  intro a b h
  have hh := hf a b
  rw [h,dist_self] at hh
  exact dist_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by positivity))
 have seg : ∀ a b x, x ∈ segment ℝ (F a) (F b) → ∃ y ∈ segment ℝ a b, F y = x := by
  rintro a b x ⟨u,w,hu,hw,hh,rfl⟩
  refine ⟨u • a+w • b,⟨u,w,hu,hw,hh,rfl⟩,?_⟩
  dsimp only [F]
  calc
   _ = δ⁻¹ • (u • a + w • b - (u+w) • O) := by rw [hh,one_smul]
   _ = _ := by module
 have hclean : n = 4 → clean (fun i => F (v i)) := by
  intro h4 i j h1 h2 h3 x hx hy
  obtain ⟨p,hp,rfl⟩ := seg _ _ _ hx
  obtain ⟨q,hq,h⟩ := seg _ _ _ hy
  rw [fi h] at hq
  exact hs h4 i j h1 h2 h3 p hp hq
 have edge : ∀ i, cost (fun i => F (v i)) i = δ⁻¹ * cost v i := fun i => hf _ _
 have hh := normalized hn (show 0 < π-θ by linarith) (by linarith) hclean (by
    intro i j hij
    change 1 ≤ dist (F (v i)) (F (v j))
    rw [hf]
    simpa [hd.ne'] using mul_le_mul_of_nonneg_left (hsep i j hij) (show 0 ≤ δ⁻¹ by positivity))
    (by
     intro i
     dsimp only [F]
     rw [angle_neg_right,angle_smul_left_of_pos _ _ (inv_pos.mpr hd),
       angle_smul_right_of_pos _ _ (inv_pos.mpr hd)]
     linarith [ha i])
 unfold Bound at hh
 simp only [edge,mul_pow,← Finset.mul_sum] at hh
 constructor
 · have H := hh.1
   rw [inv_pow,inv_mul_eq_div] at H
   exact (lt_div_iff₀ (by positivity : 0 < δ^2)).mp H
 · have H := hh.2
   rw [inv_mul_eq_div] at H
   exact (lt_div_iff₀ hd).mp H

theorem triangle {n : ℕ} (hn : 3 ≤ n) (v : Fin n → V)
    (hs : n = 4 → clean v) (O : V) (δ θ : ℝ) (hd : 0 < δ)
    (ht : π/2 ≤ θ) (ht' : θ < π)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : Viewed v O θ)
    (budget : (∑ i, cost v i ^ 2) ≤ ((n:ℝ)+CE (cos (π-θ)))*δ^2 ∨
      (∑ i, cost v i) ≤ ((n:ℝ)+CP (cos (π-θ)))*δ) : n=3 ∧ θ < 2*π/3 := by
 by_cases h : n = 3
 · subst n
   refine ⟨rfl,?_⟩
   have e := odd3 (v:=fun i => v i-O) (show π-θ ≤ π/2 by linarith)
     (by intro i;rw [angle_neg_right];linarith [ha i])
   linarith
 obtain ⟨e,p⟩ := angle_totals (by omega) v hs O δ θ hd ht ht' hsep ha
 exact (budget.elim e.not_ge p.not_ge).elim
end Sweep
#print axioms Sweep.angle_totals
#print axioms Sweep.triangle

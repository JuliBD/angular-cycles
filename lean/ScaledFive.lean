import AngleTotals
open Real InnerProductGeometry Budget
namespace Sweep
theorem pentagon_totals (v : Fin 5 → V) (O : V) (δ θ : ℝ) (hd : 0 < δ)
    (ht : π/2 ≤ θ) (ht' : θ < π)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : Viewed v O θ) :
    (178/25+4*cos (π-θ))*δ^2 < ∑ i, cost v i ^ 2 ∧
    (3+4*K (cos (π-θ)))*δ < ∑ i, cost v i := by
 let F : V → V := fun x => δ⁻¹ • (x-O)
 have hf : ∀ a b, dist (F a) (F b) = δ⁻¹ * dist a b := by
  intro a b
  simp only [F,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹)]
 have edge : ∀ i, cost (fun i => F (v i)) i = δ⁻¹ * cost v i := fun i => hf _ _
 have hh := Direct.analyticFive (v:= fun i => F (v i)) (show 0 < π-θ by linarith) (by linarith) (by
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

 simp only [edge,mul_pow,← Finset.mul_sum] at hh
 constructor
 · have H := hh.1
   rw [inv_pow,inv_mul_eq_div] at H
   exact (lt_div_iff₀ (by positivity : 0 < δ^2)).mp H
 · have H := hh.2
   rw [inv_mul_eq_div] at H
   exact (lt_div_iff₀ hd).mp H
end Sweep
open Real InnerProductGeometry
namespace Sweep

/-- The two inequalities in terms of actual edge lengths and the prescribed angle. -/
theorem pentagon_explicit (v : Fin 5 → V) (O : V) (δ θ : ℝ) (hd : 0 < δ)
    (ht : π/2 ≤ θ) (ht' : θ < π)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    (ha : ∀ i, θ < angle (v i-O) (v (finRotate 5 i)-O)) :
    (178/25-4*cos θ)*δ^2 < ∑ i, dist (v i) (v (finRotate 5 i)) ^ 2 ∧
    (3+4*sin (θ/2))*δ < ∑ i, dist (v i) (v (finRotate 5 i)) := by
 have h := pentagon_totals v O δ θ hd ht ht' hsep ha
 have id : K (cos (π-θ)) = sin (θ/2) := by
   have e := cos_two_mul (θ/2)
   rw [show 2*(θ/2)=θ by ring] at e
   unfold K
   rw [cos_pi_sub,show (1 + -cos θ)/2 = (sin (θ/2))^2 by linarith [sin_sq_add_cos_sq (θ/2)]]
   exact sqrt_sq (sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]))
 rw [id,cos_pi_sub,mul_neg,← sub_eq_add_neg] at h
 exact h
end Sweep

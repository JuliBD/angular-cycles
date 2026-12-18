import SharpAngle

open Real InnerProductGeometry OMA.S_mo_481323
open scoped RealInnerProductSpace
namespace Sweep
open Budget (cost)

/-- The polygon has unit minimum separation and satisfies the original edge intersection condition. -/
def Eligible {n : ℕ} (θ : ℝ) (v : Fin n → V) : Prop :=
  4 ≤ n ∧ Function.Injective v ∧
  (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) ∧
  Apart v ∧ (∃ i j, i ≠ j ∧ dist (v i) (v j) = 1) ∧
  ∃ O, Viewed v O θ

def excesses (θ : ℝ) (k : ℕ) : Set ℝ :=
 {a | ∃ (n : ℕ) (v : Fin n → V), Eligible θ v ∧ a = (∑ i, cost v i ^ k) - n}

lemma clean_of_simple {n : ℕ} {v : Fin n → V} (hi : Function.Injective v)
    (hs : ∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) :
    Budget.clean v := by
 intro i j hij hr hl x hx hy
 have h := hs i j hij ⟨hx,hy⟩
 simp only [endpoints,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at h
 rcases h with ⟨h|h,k|k⟩
 · exact hij (hi (h.symm.trans k))
 · exact hl (hi (h.symm.trans k))
 · exact hr (hi (h.symm.trans k))
 · exact hij ((finRotate n).injective (hi (h.symm.trans k)))

lemma strict {θ : ℝ} (ht : π/2 ≤ θ) (ht' : θ < π) {n : ℕ} {v : Fin n → V}
    (h : Eligible θ v) :
    CE (cos (π-θ)) < (∑ i, cost v i ^ 2) - n ∧
    CP (cos (π-θ)) < (∑ i, cost v i) - n := by
 obtain ⟨hn,hi,hs,sep,_,O,hv⟩ := h
 obtain ⟨e,p⟩ := angle_totals hn v (fun _ => clean_of_simple hi hs) O 1 θ one_pos ht ht' sep hv
 constructor <;> linarith

/-- One simple quadrilateral approximates both constants from strictly above. -/
theorem simultaneous {θ ε : ℝ} (ht : π/2 ≤ θ) (ht' : θ < π) (he : 0 < ε) :
 ∃ v : Fin 4 → V, Eligible θ v ∧
   (∑ i, cost v i ^ 2) - 4 ∈ Set.Ioo (CE (cos (π-θ))) (CE (cos (π-θ))+ε) ∧
   (∑ i, cost v i) - 4 ∈ Set.Ioo (CP (cos (π-θ))) (CP (cos (π-θ))+ε) := by
 obtain ⟨v,hi,hs,sep,eq,hv,e,p⟩ := sharp ht ht' he
 have H : Eligible θ v := ⟨le_rfl,hi,hs,sep,⟨1,3,by decide,eq⟩,0,fun i => by simpa using hv i⟩
 obtain ⟨e',p'⟩ := strict ht ht' H
 push_cast at e' p'
 exact ⟨v,H,⟨e',by linarith⟩,⟨p',by linarith⟩⟩

/-- The two greatest lower bounds, uniformly over all sizes from four onward. -/
theorem optimal {θ : ℝ} (ht : π/2 ≤ θ) (ht' : θ < π) :
 IsGLB (excesses θ 2) (CE (cos (π-θ))) ∧
 IsGLB (excesses θ 1) (CP (cos (π-θ))) := by
 constructor
 · constructor
   · rintro _ ⟨n,v,h,rfl⟩
     exact (strict ht ht' h).1.le
   · intro b hb
     by_contra! h
     obtain ⟨v,hv,⟨_,u⟩,_⟩ := simultaneous ht ht' (sub_pos.mpr h)
     have hh := hb (show (∑ i, cost v i ^ 2) - 4 ∈ excesses θ 2 from ⟨4,v,hv,by push_cast;rfl⟩)
     linarith
 · constructor
   · rintro _ ⟨n,v,h,rfl⟩
     simpa using (strict ht ht' h).2.le
   · intro b hb
     by_contra! h
     obtain ⟨v,hv,_,⟨_,u⟩⟩ := simultaneous ht ht' (sub_pos.mpr h)
     have hh := hb (show (∑ i, cost v i) - 4 ∈ excesses θ 1 from ⟨4,v,hv,by simp⟩)
     linarith
end Sweep
#print axioms Sweep.optimal
#print axioms Sweep.four
#print axioms Sweep.sixUp
#print axioms Sweep.sharp

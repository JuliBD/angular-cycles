import Diagonal
import Contact
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
variable {A B C D E : V}
lemma shortCase (h : Bad A B C D E) (eAB : dist A B = 1) (eBC : dist B C = 1) (eCD : dist C D = 1) (eDE : dist D E = 1) (eAE : dist A E = 1)
    (lBD : dist A C ^2 ≤ dist B D ^2)
    (lCE : dist A C ^2 ≤ dist C E ^2)
    (lAD : dist A C ^2 ≤ dist A D ^2)
    (lBE : dist A C ^2 ≤ dist B E ^2)
    : False := by
 obtain ⟨x,y,a,b,c,d,e⟩ := axes A C h.hAC
 have J := h.total
 rw [eAB,eBC,eCD,eDE,eAE] at J
 have du : dist A C ^2 ≤ 2.4 := by linarith
 have dn := h.hAC
 have gAB : dist A B ^2 = 1 := by rw [eAB,one_pow]
 have gBC : dist B C ^2 = 1 := by rw [eBC,one_pow]
 have gCD : dist C D ^2 = 1 := by rw [eCD,one_pow]
 have gDE : dist D E ^2 = 1 := by rw [eDE,one_pow]
 have gAE : dist A E ^2 = 1 := by rw [eAE,one_pow]
 have j : 12 ≤ dist A C ^2+dist A D ^2+dist C E ^2+dist B D ^2+dist B E ^2 := by
   simp only [e,a,b,c,d] at lBD lCE lAD lBE gAB gBC gCD gDE gAE ⊢
   have h := cycleNumbers (x:=x B) (b:=y B) (p:=dist A C-x D) (q:=x E) (y:=y D) (z:=y E)
     dn du (by linarith only [gAB]) (by linarith only [gBC]) (by linarith only [gCD])
     (by linarith only [gDE]) (by linarith only [gAE]) (by linarith only [lAD])
     (by linarith only [lCE]) (by linarith only [lBD]) (by linarith only [lBE])
   linarith only [h]
 linarith only [j,J]

lemma cycle (h : Bad A B C D E) (eAB : dist A B = 1) (eBC : dist B C = 1) (eCD : dist C D = 1) (eDE : dist D E = 1) (eAE : dist A E = 1) : False := by
 by_cases cAC : dist A C ^2 ≤ dist B D ^2 ∧ dist A C ^2 ≤ dist C E ^2 ∧ dist A C ^2 ≤ dist A D ^2 ∧ dist A C ^2 ≤ dist B E ^2
 · apply shortCase h
   exact eAB
   exact eBC
   exact eCD
   exact eDE
   exact eAE

   all_goals grind
 by_cases cBD : dist B D ^2 ≤ dist A C ^2 ∧ dist B D ^2 ≤ dist C E ^2 ∧ dist B D ^2 ≤ dist A D ^2 ∧ dist B D ^2 ≤ dist B E ^2
 · apply shortCase h.rot
   exact eBC
   exact eCD
   exact eDE
   rw [dist_comm];exact eAE
   rw [dist_comm];exact eAB
   all_goals try simp only [dist_comm D A,dist_comm C A]
   all_goals grind
 by_cases cCE : dist C E ^2 ≤ dist A C ^2 ∧ dist C E ^2 ≤ dist B D ^2 ∧ dist C E ^2 ≤ dist A D ^2 ∧ dist C E ^2 ≤ dist B E ^2
 · apply shortCase h.rot.rot
   exact eCD
   exact eDE
   rw [dist_comm];exact eAE
   exact eAB
   rw [dist_comm];exact eBC
   all_goals try simp only [dist_comm D A,dist_comm E B,dist_comm C A,dist_comm D B]
   all_goals grind
 by_cases cAD : dist A D ^2 ≤ dist A C ^2 ∧ dist A D ^2 ≤ dist B D ^2 ∧ dist A D ^2 ≤ dist C E ^2 ∧ dist A D ^2 ≤ dist B E ^2
 · apply shortCase h.rot.rot.rot
   exact eDE
   rw [dist_comm];exact eAE
   exact eAB
   exact eBC
   rw [dist_comm];exact eCD
   all_goals try simp only [dist_comm D A,dist_comm E B,dist_comm D B,dist_comm E C]
   all_goals grind
 apply shortCase h.rot.rot.rot.rot
 · rw [dist_comm];exact eAE
 · exact eAB
 · exact eBC
 · exact eCD
 · rw [dist_comm];exact eDE
 all_goals try simp only [dist_comm E B,dist_comm E C]
 all_goals grind
end Direct

import Basis
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
structure Bad (A B C D E : V) : Prop where
 hAB : 1 ≤ dist A B
 hAC : 1 ≤ dist A C
 hAD : 1 ≤ dist A D
 hAE : 1 ≤ dist A E
 hBC : 1 ≤ dist B C
 hBD : 1 ≤ dist B D
 hBE : 1 ≤ dist B E
 hCD : 1 ≤ dist C D
 hCE : 1 ≤ dist C E
 hDE : 1 ≤ dist D E
 total : dist A B ^2+dist A C ^2+dist A D ^2+dist A E ^2+dist B C ^2+dist B D ^2+dist B E ^2+dist C D ^2+dist C E ^2+dist D E ^2 < 17
variable {A B C D E : V}
lemma Bad.rot (h : Bad A B C D E) : Bad B C D E A := by
 constructor
 · exact h.hBC
 · exact h.hBD
 · exact h.hBE
 · rw [dist_comm];exact h.hAB
 · exact h.hCD
 · exact h.hCE
 · rw [dist_comm];exact h.hAC
 · exact h.hDE
 · rw [dist_comm];exact h.hAD
 · rw [dist_comm];exact h.hAE
 · simp only [dist_comm B A,dist_comm C A,dist_comm D A,dist_comm E A];exact (by linarith only [h.total])
lemma bip (h : Bad A B C D E) (eAC : dist A C = 1) (eAD : dist A D = 1) (eAE : dist A E = 1) (eBC : dist B C = 1) (eBD : dist B D = 1) (eBE : dist B E = 1) : False := by
 obtain ⟨x,y,a,b,c,d,e⟩ := axes A B h.hAB
 have lC := twice (x C) (y C) _ h.hAB (by simpa only [e,a,b] using congrArg (fun z : ℝ => z^2) eAC |>.trans (one_pow 2))
   (by simpa only [e,c,d] using congrArg (fun z : ℝ => z^2) eBC |>.trans (one_pow 2))
 have lD := twice (x D) (y D) _ h.hAB (by simpa only [e,a,b] using congrArg (fun z : ℝ => z^2) eAD |>.trans (one_pow 2))
   (by simpa only [e,c,d] using congrArg (fun z : ℝ => z^2) eBD |>.trans (one_pow 2))
 have lE := twice (x E) (y E) _ h.hAB (by simpa only [e,a,b] using congrArg (fun z : ℝ => z^2) eAE |>.trans (one_pow 2))
   (by simpa only [e,c,d] using congrArg (fun z : ℝ => z^2) eBE |>.trans (one_pow 2))
 rcases signs (y C) (y D) (y E) with s|s|s
 · have k := one_le_pow₀ h.hCD (n:=2)
   rw [e,lC.1,lD.1] at k
   have r : y C = y D := by
     have w : (y C)^2 = (y D)^2 := lC.2.trans lD.2.symm
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with l|l
     · exact l
     · rw [l] at s
       nlinarith only [l,s,sq_nonneg (y D)]
   rw [r] at k
   linarith only [k]
 · have k := one_le_pow₀ h.hCE (n:=2)
   rw [e,lC.1,lE.1] at k
   have r : y C = y E := by
     have w : (y C)^2 = (y E)^2 := lC.2.trans lE.2.symm
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with l|l
     · exact l
     · rw [l] at s
       nlinarith only [l,s,sq_nonneg (y E)]
   rw [r] at k
   linarith only [k]
 · have k := one_le_pow₀ h.hDE (n:=2)
   rw [e,lD.1,lE.1] at k
   have r : y D = y E := by
     have w : (y D)^2 = (y E)^2 := lD.2.trans lE.2.symm
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with l|l
     · exact l
     · rw [l] at s
       nlinarith only [l,s,sq_nonneg (y E)]
   rw [r] at k
   linarith only [k]
lemma butterfly (h : Bad A B C D E) (eAB : dist A B = 1) (eAC : dist A C = 1) (eBC : dist B C = 1) (eAD : dist A D = 1) (eAE : dist A E = 1) (eDE : dist D E = 1) : False := by
 obtain ⟨x,y,a,b,c,d,e⟩ := axes A B h.hAB
 rw [eAB] at c
 have gAB := show dist A B ^2 = 1 by rw [eAB,one_pow]
 have gAC := show dist A C ^2 = 1 by rw [eAC,one_pow]
 have gAD := show dist A D ^2 = 1 by rw [eAD,one_pow]
 have gAE := show dist A E ^2 = 1 by rw [eAE,one_pow]
 have gBC := show dist B C ^2 = 1 by rw [eBC,one_pow]
 have gBD := one_le_pow₀ h.hBD (n:=2)
 have gBE := one_le_pow₀ h.hBE (n:=2)
 have gCD := one_le_pow₀ h.hCD (n:=2)
 have gCE := one_le_pow₀ h.hCE (n:=2)
 have gDE := show dist D E ^2 = 1 by rw [eDE,one_pow]
 have total := h.total
 simp only [e,a,b,c,d] at gAB gAC gAD gAE gBC gBD gBE gCD gCE gDE total
 have xx : x C=0.5 := by linarith only [gAC,gBC]
 rw [xx] at gAC gCD gCE gBC total
 have hh : y C ^2=0.75 := by linarith only [gAC]
 have n : x D ^2+y D ^2=1 := by linarith only [gAD]
 have m : x E ^2+y E ^2=1 := by linarith only [gAE]
 have p := wing hh n gBD gCD
 have q := wing hh m gBE gCE
 have z := gram 1.5 (y C) (x D) (y D) (x E) (y E) (by linarith only [hh]) n m (by linarith only [n,m,gDE])
 have l : 1.5*x D+y C*y D+(1.5*x E+y C*y E) ≤ -1.5 := by
   by_contra! hbad
   linarith only [z,mul_nonneg_of_nonpos_of_nonpos p q,
     mul_pos (sub_pos.mpr hbad) (show 0 < 1.5-(1.5*x D+y C*y D+(1.5*x E+y C*y E)) by linarith only [p,q])]
 linarith only [l,n,m,hh,gDE,total]
end Direct

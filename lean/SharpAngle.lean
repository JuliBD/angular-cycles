import AngleTotals
open Filter Topology Real InnerProductGeometry OMA.S_mo_481323
open scoped RealInnerProductSpace
noncomputable section
namespace Sweep
set_option maxHeartbeats 3000000
def pt (x y : ℝ) : V := WithLp.toLp 2 ![x,y]
def dart (x y q e : ℝ) : Fin 4 → V :=
 ![pt x y,pt (-1-e) 0,pt (q*x) (-q*y),pt (-e) 0]

lemma oneEnd {x y q e : ℝ} (hy' : 0 < y) (hq : 1 ≤ q)
    (i j : Fin 4) (hij : i ≠ j) (z : V)
    (hi : z ∈ side (dart x y q e) i) (hj : z ∈ side (dart x y q e) j) :
    z ∈ endpoints (dart x y q e) i := by
 obtain ⟨a,b,ha,hb,hab,hz⟩ := hi
 obtain ⟨c,d,hc,hd,hcd,hw⟩ := hj
 rcases ha.eq_or_lt with h | h
 · have hb1 : b = 1 := by linarith
   rw [← hz, ← h, hb1,zero_smul,one_smul,zero_add]
   exact Or.inr rfl
 rcases hb.eq_or_lt with g | g
 · have ha1 : a = 1 := by linarith
   rw [← hz, ← g, ha1,zero_smul,one_smul,add_zero]
   exact Or.inl rfl
 exfalso
 have hx := congrArg (fun w : Plane => w 0) (hz.trans hw.symm)
 have hy := congrArg (fun w : Plane => w 1) (hz.trans hw.symm)
 have qa := mul_pos h (by linarith : 0 < q)
 have qb := mul_pos g (by linarith : 0 < q)
 have qc := mul_nonneg hc (by linarith : 0 ≤ q)
 have qd := mul_nonneg hd (by linarith : 0 ≤ q)
 fin_cases i <;> fin_cases j <;> try exact hij rfl
 all_goals
   simp [dart,pt] at hx hy
   first
   | linarith only [hy,mul_pos h hy',mul_pos g hy',mul_pos qa hy',mul_pos qb hy',
      mul_nonneg hc hy'.le,mul_nonneg hd hy'.le,mul_nonneg qc hy'.le,mul_nonneg qd hy'.le]
   | simp only [hy'.ne',show q ≠ 0 by linarith, or_false] at hy
     first
     | have eq : a = d := hy
       subst d
       have eq : c = b := by linarith
       subst c
       linarith
     | have eq : b = c := hy
       subst c
       have eq : d = a := by linarith
       subst d
       linarith
end Sweep
namespace Sweep
set_option maxHeartbeats 3000000
lemma normpt (x y : ℝ) : ‖pt x y‖^2=x^2+y^2 := by
 rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
 simp [pt,Fin.sum_univ_two,Real.norm_eq_abs]
lemma ds (x y u v : ℝ) : dist (pt x y) (pt u v)^2=(x-u)^2+(y-v)^2 := by
 rw [dist_eq_norm,show pt x y-pt u v=pt (x-u) (y-v) by ext i;fin_cases i <;>simp [pt],normpt]
lemma apartD {x y q e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hq : 1 ≤ q)
 (h : x^2+y^2=1) (hq' : 4*x^2-2 ≤ q) : Apart (dart x y q e) := by
 have hp : 0 ≤ q := by linarith
 have h1 : 1 ≤ q^2 := by nlinarith
 have h2 := congrArg (fun z => q^2*z) h
 have h3 := congrArg (fun z => q*z) h
 have h4 := mul_le_mul_of_nonneg_left hq' hp
 have e1 := mul_nonneg he hx
 have e2 := mul_nonneg hp hx
 have e3 := mul_nonneg he e2
 intro i j hij
 apply le_of_sq_le_sq _ dist_nonneg
 fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
 all_goals simp [dart,ds,show -e - (-1 - e) = 1 by ring] <;> linarith only [h,h1,h2,h3,h4,e1,e2,e3,hx,he,sq_nonneg e]

lemma see {x y r d f : ℝ} (hf : 0 < f) (hu : f ≤ π/2) (hr : 0 < r) (hd : 0 < d)
 (h : x^2+y^2=r^2) (hx : r*cos f < x) :
 π-f < angle (pt x y) (pt (-d) 0) := by
 have h1 : ‖pt x y‖=r := by nlinarith [normpt x y,norm_nonneg (pt x y)]
 have h2 : ‖pt (-d) 0‖=d := by nlinarith [normpt (-d) 0,norm_nonneg (pt (-d) 0)]
 by_contra! hh
 have m := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith : π-f ≤ π) hh
 rw [cos_pi_sub] at m
 have eq := cos_angle_mul_norm_mul_norm (pt x y) (pt (-d) 0)
 rw [h1,h2,show ⟪pt x y,pt (-d) 0⟫= -d*x by simp [pt,PiLp.inner_apply,Fin.sum_univ_two]] at eq
 linarith only [eq,mul_lt_mul_of_pos_left hx hd,mul_le_mul_of_nonneg_right m (mul_pos hr hd).le]

lemma viewD {x y q e f : ℝ} (hf : 0 < f) (hu : f ≤ π/2) (hx : cos f < x) (he : 0 < e)
 (hq : 1 ≤ q) (h : x^2+y^2=1) :
 ∀ i, π-f < angle (dart x y q e i) (dart x y q e (finRotate 4 i)) := by
 have h1 := see (x:=x) (y:=y) hf hu one_pos (d:=e) he (by linarith) (by linarith)
 have h2 := see (x:=x) (y:=y) hf hu one_pos (d:=1+e) (by linarith) (by linarith) (by linarith)
 have h3 := see (x:=q*x) (y:= -q*y) hf hu (by linarith : 0 < q) (d:=e) he
   (by linarith only [congrArg (fun z => q^2*z) h]) (mul_lt_mul_of_pos_left hx (by linarith))
 have h4 := see (x:=q*x) (y:= -q*y) hf hu (by linarith : 0 < q) (d:=1+e) (by linarith)
   (by linarith only [congrArg (fun z => q^2*z) h]) (mul_lt_mul_of_pos_left hx (by linarith))
 rw [show -(1+e)= -1-e by ring] at h2 h4
 intro i
 fin_cases i
 · exact h2
 · rw [angle_comm];exact h4
 · exact h3
 · rw [angle_comm];exact h1
end Sweep
namespace Sweep
open Budget (cost)
set_option maxHeartbeats 3000000
def family (s e : ℝ) := dart (s+e) (√(1-(s+e)^2)) (Q (s+e)) e
lemma familyCont (s : ℝ) (i : Fin 4) : Continuous fun e => family s e i := by
 fin_cases i <;> simp [family,dart,pt,Q] <;> apply (PiLp.continuous_toLp 2 _).comp
 all_goals apply continuous_pi;intro j;fin_cases j <;> simp <;> fun_prop

lemma limitD {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
 (∑ i, cost (family s 0) i ^ 2) = 4+CE s ∧
 (∑ i, cost (family s 0) i) = 4+CP s := by
 let q := Q s
 let y := √(1-s^2)
 have h : y^2=1-s^2 := Real.sq_sqrt (by nlinarith)
 have hq : 1 ≤ q := le_max_left _ _
 have hqn : 0 ≤ q := by linarith
 have hq2 := congrArg (fun z => q^2*z) h
 have ha : cost (family s 0) 0 ^2=2+2*s := by
   simp [cost,family,dart,ds]
   unfold y at h
   linarith
 have hb : cost (family s 0) 1 ^2=1+q^2+2*q*s := by
   simp [cost,family,dart,ds]
   unfold y q at hq2
   unfold q
   linarith only [hq2]
 have hc : cost (family s 0) 2 ^2=q^2 := by
   simp [cost,family,dart,ds]
   unfold y q at hq2
   unfold q
   linarith only [hq2]
 have hd : cost (family s 0) 3 ^2=1 := by
   simp [cost,family,dart,ds]
   unfold y at h
   linarith
 rw [Fin.sum_univ_four,Fin.sum_univ_four]
 constructor
 · unfold CE
   change _ = 4+(2*q^2+2*s*(1+q))
   linarith only [ha,hb,hc,hd]
 · have nn : ∀ i, 0 ≤ cost (family s 0) i := fun i => dist_nonneg
   have a : cost (family s 0) 0 = 2*K s := by
     have hn : 0 ≤ K s := sqrt_nonneg _
     nlinarith only [ha,ksq hs,nn 0,hn]
   have b : cost (family s 0) 1 = √(1+q^2+2*q*s) := by rw [←hb,Real.sqrt_sq (nn 1)]
   have c : cost (family s 0) 2 = q := by nlinarith only [hc,hqn,nn 2]
   have d : cost (family s 0) 3 = 1 := by nlinarith only [hd,nn 3]
   rw [a,b,c,d]
   unfold CP
   unfold q
   ring
end Sweep
namespace Sweep
open Budget (cost)
set_option maxHeartbeats 3000000
theorem sharp {θ ε : ℝ} (ht : π/2 ≤ θ) (ht' : θ < π) (he : 0 < ε) :
 ∃ v : Fin 4 → V, Function.Injective v ∧
   (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) ∧
   Apart v ∧ dist (v 1) (v 3) = 1 ∧
   (∀ i, θ < angle (v i) (v (finRotate 4 i))) ∧
   (∑ i, cost v i ^ 2) < 4+CE (cos (π-θ))+ε ∧
   (∑ i, cost v i) < 4+CP (cos (π-θ))+ε := by
 let s := cos (π-θ)
 have hf : 0 < π-θ := by linarith
 have hu : π-θ ≤ π/2 := by linarith
 have hs : 0 ≤ s := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hu⟩
 have hs' : s < 1 := by
   have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hf
   rwa [cos_zero] at h
 have edge : ∀ i, Continuous fun e => cost (family s e) i :=
   fun i => (familyCont s i).dist (familyCont s (finRotate 4 i))
 have cE : Continuous fun e => ∑ i, cost (family s e) i^2 :=
   continuous_finsetSum _ (fun i _ => (edge i).pow 2)
 have cP : Continuous fun e => ∑ i, cost (family s e) i :=
   continuous_finsetSum _ (fun i _ => edge i)
 obtain ⟨e0,p0⟩ := limitD hs hs'.le
 have E : ∀ᶠ e in 𝓝 (0:ℝ), (∑ i, cost (family s e) i^2) < 4+CE s+ε :=
   cE.continuousAt.eventually_lt continuousAt_const (by simpa only [e0] using lt_add_of_pos_right (4+CE s) he)
 have P : ∀ᶠ e in 𝓝 (0:ℝ), (∑ i, cost (family s e) i) < 4+CP s+ε :=
   cP.continuousAt.eventually_lt continuousAt_const (by simpa only [p0] using lt_add_of_pos_right (4+CP s) he)
 have H := (E.and (P.and (eventually_lt_nhds (sub_pos.mpr hs')))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
 obtain ⟨e,⟨ee,pp,lt⟩,pos⟩ := (H.and (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)).exists
 have hq : 1 ≤ Q (s+e) := le_max_left _ _
 have hy : 0 < 1-(s+e)^2 := by nlinarith
 have eq : (s+e)^2+√(1-(s+e)^2)^2=1 := by rw [Real.sq_sqrt hy.le];ring
 have sep : Apart (family s e) := apartD (by linarith) pos.le hq eq (le_max_right _ _)
 refine ⟨family s e,?_,?_,sep,?_,?_,ee,pp⟩
 · intro i j h
   by_contra hij
   have m := sep i j hij
   rw [h,dist_self] at m
   linarith
 · intro i j hij z hz
   exact ⟨oneEnd (sqrt_pos_of_pos hy) hq i j hij z hz.1 hz.2,oneEnd (sqrt_pos_of_pos hy) hq j i hij.symm z hz.2 hz.1⟩
 · have d : dist (family s e 1) (family s e 3)^2 = 1 := by
     simp [family,dart,ds]
     <;> ring_nf
     <;> norm_num
   nlinarith [dist_nonneg (x:=family s e 1) (y:=family s e 3)]
 · have v := viewD hf hu (show cos (π-θ) < s+e from lt_add_of_pos_right s pos) pos hq eq
   rw [sub_sub_cancel] at v
   exact v
end Sweep
#print axioms Sweep.sharp

import LowAngle
open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Sweep
set_option maxHeartbeats 3000000
noncomputable def proj (z w v : V) := ⟪z,v⟫*⟪w,w⟫-⟪z,w⟫*⟪w,v⟫
lemma planarId (z w v : V) :
 (proj z w v)^2 = (⟪z,z⟫*⟪w,w⟫-⟪z,w⟫*⟪z,w⟫)*(⟪w,w⟫*⟪v,v⟫-⟪w,v⟫*⟪w,v⟫) := by
 simp only [proj,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
 ring
lemma cosPos {x y : V} (h : 0 < ⟪x,y⟫) : angle x y < π/2 := by
 by_contra! hh
 have m := cos_le_cos_of_nonneg_of_le_pi (by positivity) (angle_le_pi x y) hh
 rw [cos_pi_div_two] at m
 linarith only [h,cos_angle_mul_norm_mul_norm x y,mul_nonpos_of_nonpos_of_nonneg m (by positivity : 0 ≤ ‖x‖*‖y‖)]
lemma addDir {z w v : V} (nz : z ≠ 0) (nw : w ≠ 0) (nv : v ≠ 0)
 (h : proj z w v ≤ 0) (ht : angle z w < π/2) (hv : angle z v < π/2) :
 angle z v = angle z w + angle w v := by
 have hp := norm_pos_iff.mpr nw
 have he : cos (angle z v) = cos (angle z w+angle w v) := by
   rw [cos_add,cos_angle,cos_angle,cos_angle,sin_angle nz nw,sin_angle nw nv,
     div_mul_div_comm,div_mul_div_comm,←Real.sqrt_mul
      (show 0 ≤ ⟪z,z⟫*⟪w,w⟫-⟪z,w⟫*⟪z,w⟫ by
        rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
        linarith [sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ ‖z‖*‖w‖)];exact abs_real_inner_le_norm z w : |⟪z,w⟫| ≤ |‖z‖*‖w‖|)]),
     ←planarId,Real.sqrt_sq_eq_abs,abs_of_nonpos h]
   unfold proj
   rw [real_inner_self_eq_norm_sq]
   have := norm_pos_iff.mpr nz
   have := norm_pos_iff.mpr nv
   field_simp
   <;> ring
 have hle : angle z w+angle w v ≤ π := by
   by_contra! H
   have e := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2)
     (by linarith : 2*π-(angle z w+angle w v) ≤ π) (by linarith [angle_le_pi w v])
   rw [cos_two_pi_sub,cos_pi_div_two,←he] at e
   linarith [cos_pos_of_mem_Ioo (show angle z v ∈ Set.Ioo (-(π/2)) (π/2) by constructor <;> linarith [angle_nonneg z v])]
 rcases lt_trichotomy (angle z v) (angle z w+angle w v) with e|e|e
 · linarith only [he,cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hle e]
 · exact e
 · linarith only [he,cos_lt_cos_of_nonneg_of_le_pi (add_nonneg (angle_nonneg _ _) (angle_nonneg _ _)) (angle_le_pi _ _) e]
end Sweep
open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Sweep
set_option maxHeartbeats 3000000
lemma sinePlus {z x : V} (nz : z ≠ 0) (nx : x ≠ 0) (ns : z+x ≠ 0) :
 sin (angle z (z+x))*‖z+x‖ = sin (angle z x)*‖x‖ := by
 rw [sin_angle_add nz ns,sin_angle nz nx]
 have := norm_pos_iff.mpr nx
 have := norm_pos_iff.mpr nz
 have := norm_pos_iff.mpr ns
 field_simp

lemma cone {x y z : V} {f : ℝ} (hf : 0 < f) (hu : f ≤ π/2)
 (h : angle z x < f) (h' : angle z y < f) : angle z (x+y) < f := by
 have hs := cos_nonneg_of_mem_Icc (show f ∈ Set.Icc (-(π/2)) (π/2) by constructor <;> linarith)
 have g : ∀ v : V, angle z v < f → cos f * (‖z‖*‖v‖) < ⟪z,v⟫ := by
   intro v hv
   have nz : z ≠ 0 := by intro e;rw [e,angle_zero_left] at hv;linarith
   have nv : v ≠ 0 := by intro e;rw [e,angle_zero_right] at hv;linarith
   rw [←cos_angle_mul_norm_mul_norm]
   exact mul_lt_mul_of_pos_right (cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith) hv)
     (mul_pos (norm_pos_iff.mpr nz) (norm_pos_iff.mpr nv))
 by_contra! hh
 have hc := cos_le_cos_of_nonneg_of_le_pi hf.le (angle_le_pi _ _) hh
 have eq := cos_angle_mul_norm_mul_norm z (x+y)
 rw [inner_add_right] at eq
 linarith only [eq,g x h,g y h',mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ‖z‖*‖x+y‖),
   mul_le_mul_of_nonneg_left (norm_add_le x y) (mul_nonneg hs (norm_nonneg z))]

lemma armSin {z x : V} {f t : ℝ} (hu : f ≤ π/2)
 (nz : z ≠ 0) (nx : x ≠ 0) (ns : z+x ≠ 0)
 (h : angle z x < f) (ht : 0 ≤ t) (ht' : t ≤ angle z (z+x)) :
 ‖z‖ * sin f ≤ ‖z+x‖ * sin (f-t) := by
 have hs := angle_eq_angle_add_add_angle_add z nx
 have hv : angle z (z+x) < f := by linarith [angle_nonneg x (z+x)]
 have h1 := cos_angle_mul_norm_mul_norm z (z+x)
 rw [inner_add_right,real_inner_self_eq_norm_sq,←cos_angle_mul_norm_mul_norm z x] at h1
 have h2 : cos (angle z (z+x))*‖z+x‖ = ‖z‖+cos (angle z x)*‖x‖ := by
   apply mul_left_cancel₀ (norm_pos_iff.mpr nz).ne'
   linarith only [h1]
 have n := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.le) (by linarith [angle_nonneg z x])
 have m := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ f-angle z (z+x)) (by linarith : f-t ≤ π/2) (by linarith)
 refine le_trans ?_ (mul_le_mul_of_nonneg_left m (norm_nonneg _))
 rw [sin_sub] at n ⊢
 linarith only [mul_nonneg n (norm_nonneg x),congrArg (fun u => sin f*u) h2,
     congrArg (fun u => cos f*u) (sinePlus nz nx ns)]

lemma sineLink {z w : V} (nz : z ≠ 0) (nw : w ≠ 0) (ns : z+w ≠ 0) :
 sin (angle w (z+w))*‖w‖ = sin (angle z (z+w))*‖z‖ := by
 have h := sinePlus nw nz (show w+z ≠ 0 by rwa [add_comm])
 rw [add_comm w z,angle_comm w z] at h
 apply mul_right_cancel₀ (norm_pos_iff.mpr ns).ne'
 linarith only [congrArg (fun u => u*‖w‖) h,congrArg (fun u => u*‖z‖) (sinePlus nz nw ns)]
end Sweep
open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Sweep
set_option maxHeartbeats 3000000
lemma facing {x y : V} {f : ℝ} (hu : f ≤ π/2) (h : angle x y < f) :
 0 < ⟪x,y⟫ := by
 have nx : x ≠ 0 := by intro e;rw [e,angle_zero_left] at h;linarith
 have ny : y ≠ 0 := by intro e;rw [e,angle_zero_right] at h;linarith
 rw [←cos_angle_mul_norm_mul_norm]
 exact mul_pos (cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg x y],by linarith⟩)
   (mul_pos (norm_pos_iff.mpr nx) (norm_pos_iff.mpr ny))

lemma orient {z w u v : V} {f : ℝ} (hf : 0 < f) (hu : f ≤ π/2)
 (hz : z ≠ 0) (hw : 0 < ⟪z,w⟫) (hs : proj z w v ≤ 0)
 (ha : angle z (u-z) < f) (hc : angle z (v-z) < f)
 (hab : angle (z+w) (u-z) < f)
 (hp : 1 ≤ ‖u‖) (hq : 1 ≤ ‖v‖) (hr : 1 ≤ ‖w‖)
 (hL : 1 ≤ ‖u+w‖) (hR : 1 ≤ ‖v+w‖) (hac : 1 ≤ ‖u-v‖) :
 ∃ b l a c, Corner f b l a c ‖u‖ ‖v‖ ‖w‖ ‖u+w‖ ‖v+w‖ := by
 have nw := norm_pos_iff.mp (show 0 < ‖w‖ by linarith)
 have nv := norm_pos_iff.mp (show 0 < ‖v‖ by linarith)
 have ns : z+w ≠ 0 := by intro e;rw [e,angle_zero_left] at hab;linarith
 have nc : v-z ≠ 0 := by intro e;rw [e,angle_zero_right] at hc;linarith
 have hv := cone hf hu (show angle z z < f by rwa [angle_self hz]) hc
 rw [add_sub_cancel] at hv
 have t := cosPos hw
 have he := addDir hz nw nv hs t (hv.trans_le hu)
 have m := angle_eq_angle_add_add_angle_add z nw
 have hzw : angle (z+w) z < f := by
   rw [angle_comm];linarith [angle_nonneg w (z+w),angle_nonneg w v]
 have hzu := cone hf hu hzw hab
 rw [add_sub_cancel] at hzu
 refine ⟨angle z (z+w),angle w (z+w),angle u w,angle w v,hf,hu,angle_nonneg _ _,angle_nonneg _ _,
   angle_nonneg _ _,angle_nonneg _ _,?_,?_,hp,hq,hr,hL,hR,?_,?_,?_,?_⟩
 · linarith only [angle_le_angle_add_angle w (z+w) u,angle_comm w u,hzu]
 · linarith
 · rw [←m]
   have bd := armSin (t:=angle z w) hu hz nc (by rwa [add_sub_cancel])
     hc (angle_nonneg _ _) (by rw [add_sub_cancel];linarith [angle_nonneg w v])
   rw [add_sub_cancel] at bd
   have sn := sin_nonneg_of_nonneg_of_le_pi (angle_nonneg z (z+w)) (angle_le_pi _ _)
   have sm := sin_nonneg_of_nonneg_of_le_pi (angle_nonneg w (z+w)) (angle_le_pi _ _)
   have sf := sin_nonneg_of_nonneg_of_le_pi hf.le (by linarith)
   linarith only [mul_le_mul_of_nonneg_right bd sn,congrArg (fun x => x*sin f) (sineLink hz nw ns),
      mul_nonneg (mul_nonneg sm sf) (sub_nonneg.mpr hr)]
 · rw [norm_add_pow_two_real,←cos_angle_mul_norm_mul_norm];ring
 · rw [norm_add_pow_two_real,←cos_angle_mul_norm_mul_norm,angle_comm v w];ring
 · have ht := angle_le_angle_add_angle u w v
   have lt : angle u w < f+angle w (z+w) := by
     linarith only [angle_le_angle_add_angle w (z+w) u,angle_comm w u,hzu]
   have hc' := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith [angle_nonneg z (z+w)] : angle u w+angle w v ≤ π) ht
   have h := pow_le_pow_left₀ (by norm_num) hac 2
   rw [norm_sub_pow_two_real,←cos_angle_mul_norm_mul_norm] at h
   linarith only [h,mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ ‖u‖*‖v‖)]
end Sweep
open InnerProductGeometry Real Set
open scoped RealInnerProductSpace
namespace Sweep
set_option maxHeartbeats 3000000
lemma selectDir {A B C D : V} (hd : D ∈ convexHull ℝ ({A,B,C} : Set V))
 (ha : 0 < ⟪-D,A⟫) (hc : 0 < ⟪-D,C⟫) (nw : D-B ≠ 0) :
 0 < ⟪-D,D-B⟫ ∧ (proj (-D) (D-B) (C-D) ≤ 0 ∨ proj (-D) (D-B) (A-D) ≤ 0) := by
 rw [convexHull_insert (Set.insert_nonempty _ _),convexHull_pair,convexJoin_singleton_left] at hd
 obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hd
 obtain ⟨hy',hd'⟩ := Set.mem_iUnion.mp hy
 obtain ⟨a,b,ha',hb',hs,hD⟩ := hd'
 obtain ⟨c,d,hc',hd'',hs',hy''⟩ := hy'
 rw [← hy''] at hD
 have sum : a+b*d+b*c = 1 := by linarith [congrArg (fun x : ℝ => b*x) hs']
 have rel : a • (A-D) + (b*d) • (C-D) = (b*c) • (D-B) := by
   rw [←sub_eq_zero]
   calc
    _ = a • A + b • (c • B + d • C) - (a+b*d+b*c) • D := by module
    _ = 0 := by rw [hD,sum,one_smul,sub_self]
 have nn := mul_nonneg hb' hd''
 have ns := mul_nonneg hb' hc'
 have pos : 0 < a ∨ 0 < b*d := by
   by_contra! h
   rw [le_antisymm h.1 ha',le_antisymm h.2 nn] at rel sum
   simp at sum
   simp [sum] at rel
   exact nw rel.symm
 have lin := congrArg (fun x => ⟪-D,x⟫) rel
 have lin' := congrArg (fun x => ⟪x,D-B⟫) rel
 simp only [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left] at lin lin'
 constructor
 · have au : 0 < ⟪-D,A-D⟫ := by rw [inner_sub_right,inner_neg_left D D,real_inner_self_eq_norm_sq];linarith [sq_nonneg ‖D‖]
   have cu : 0 < ⟪-D,C-D⟫ := by rw [inner_sub_right,inner_neg_left D D,real_inner_self_eq_norm_sq];linarith [sq_nonneg ‖D‖]
   apply pos_of_mul_pos_right _ ns
   rw [←lin]
   rcases pos with p|p
   · exact add_pos_of_pos_of_nonneg (mul_pos p au) (mul_nonneg nn cu.le)
   · exact add_pos_of_nonneg_of_pos (mul_nonneg ha' au.le) (mul_pos p cu)
 · by_contra! h
   have e : 0 < a*proj (-D) (D-B) (A-D)+b*d*proj (-D) (D-B) (C-D) := by
     rcases pos with p|p
     · exact add_pos_of_pos_of_nonneg (mul_pos p h.2) (mul_nonneg nn h.1.le)
     · exact add_pos_of_nonneg_of_pos (mul_nonneg ha' h.2.le) (mul_pos p h.1)
   unfold proj at e
   rw [real_inner_comm (D-B) (A-D),real_inner_comm (D-B) (C-D)] at lin'
   linarith only [e,congrArg (fun x => x*⟪D-B,D-B⟫) lin,congrArg (fun x => x*⟪-D,D-B⟫) lin']
end Sweep

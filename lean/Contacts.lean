import Cycle
open Real Finset InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace Direct
open Sweep
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {φ s : ℝ} {v : I → V}
lemma contactLogic (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Prop)
    (d01 : e02 ∨ e03 ∨ e04)
    (d02 : e01 ∨ e03 ∨ e04)
    (d03 : e01 ∨ e02 ∨ e04)
    (d04 : e01 ∨ e02 ∨ e03)
    (d10 : e12 ∨ e13 ∨ e14)
    (d12 : e01 ∨ e13 ∨ e14)
    (d13 : e01 ∨ e12 ∨ e14)
    (d14 : e01 ∨ e12 ∨ e13)
    (d20 : e12 ∨ e23 ∨ e24)
    (d21 : e02 ∨ e23 ∨ e24)
    (d23 : e02 ∨ e12 ∨ e24)
    (d24 : e02 ∨ e12 ∨ e23)
    (d30 : e13 ∨ e23 ∨ e34)
    (d31 : e03 ∨ e23 ∨ e34)
    (d32 : e03 ∨ e13 ∨ e34)
    (d34 : e03 ∨ e13 ∨ e23)
    (d40 : e14 ∨ e24 ∨ e34)
    (d41 : e04 ∨ e24 ∨ e34)
    (d42 : e04 ∨ e14 ∨ e34)
    (d43 : e04 ∨ e14 ∨ e24)
    (n01234cycle : e01 → e12 → e23 → e34 → e04 → False)
    (n01243cycle : e01 → e12 → e24 → e34 → e03 → False)
    (n01324cycle : e01 → e13 → e23 → e24 → e04 → False)
    (n01342cycle : e01 → e13 → e34 → e24 → e02 → False)
    (n01423cycle : e01 → e14 → e24 → e23 → e03 → False)
    (n01432cycle : e01 → e14 → e34 → e23 → e02 → False)
    (n02134cycle : e02 → e12 → e13 → e34 → e04 → False)
    (n02143cycle : e02 → e12 → e14 → e34 → e03 → False)
    (n02314cycle : e02 → e23 → e13 → e14 → e04 → False)
    (n02413cycle : e02 → e24 → e14 → e13 → e03 → False)
    (n03124cycle : e03 → e13 → e12 → e24 → e04 → False)
    (n03214cycle : e03 → e23 → e12 → e14 → e04 → False)
    (n01234bip : e02 → e03 → e04 → e12 → e13 → e14 → False)
    (n02134bip : e01 → e03 → e04 → e12 → e23 → e24 → False)
    (n03124bip : e01 → e02 → e04 → e13 → e23 → e34 → False)
    (n04123bip : e01 → e02 → e03 → e14 → e24 → e34 → False)
    (n12034bip : e01 → e13 → e14 → e02 → e23 → e24 → False)
    (n13024bip : e01 → e12 → e14 → e03 → e23 → e34 → False)
    (n14023bip : e01 → e12 → e13 → e04 → e24 → e34 → False)
    (n23014bip : e02 → e12 → e24 → e03 → e13 → e34 → False)
    (n24013bip : e02 → e12 → e23 → e04 → e14 → e34 → False)
    (n34012bip : e03 → e13 → e23 → e04 → e14 → e24 → False)
    (n01234butterfly : e01 → e02 → e12 → e03 → e04 → e34 → False)
    (n01324butterfly : e01 → e03 → e13 → e02 → e04 → e24 → False)
    (n01423butterfly : e01 → e04 → e14 → e02 → e03 → e23 → False)
    (n10234butterfly : e01 → e12 → e02 → e13 → e14 → e34 → False)
    (n10324butterfly : e01 → e13 → e03 → e12 → e14 → e24 → False)
    (n10423butterfly : e01 → e14 → e04 → e12 → e13 → e23 → False)
    (n20134butterfly : e02 → e12 → e01 → e23 → e24 → e34 → False)
    (n20314butterfly : e02 → e23 → e03 → e12 → e24 → e14 → False)
    (n20413butterfly : e02 → e24 → e04 → e12 → e23 → e13 → False)
    (n30124butterfly : e03 → e13 → e01 → e23 → e34 → e24 → False)
    (n30214butterfly : e03 → e23 → e02 → e13 → e34 → e14 → False)
    (n30412butterfly : e03 → e34 → e04 → e13 → e23 → e12 → False)
    (n40123butterfly : e04 → e14 → e01 → e24 → e34 → e23 → False)
    (n40213butterfly : e04 → e24 → e02 → e14 → e34 → e13 → False)
    (n40312butterfly : e04 → e34 → e03 → e14 → e24 → e12 → False)
    : False := by
 grind (splits := 100) only

lemma impossible (hv : Apart v) (bad : M (rad v) < 3.4) (two : Two v) : False := by
 have order (a b c d e : I) (h : Function.Injective (![a,b,c,d,e] : I → I)) :
     Bad (v a) (v b) (v c) (v d) (v e) := by
   let f : I → I := ![a,b,c,d,e]
   let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,rfl⟩)
   have H : ∀ i j : I, i ≠ j → 1 ≤ dist (v (f i)) (v (f j)) := fun i j ne => hv _ _ (h.ne ne)
   constructor
   · exact H 0 1 (by decide)
   · exact H 0 2 (by decide)
   · exact H 0 3 (by decide)
   · exact H 0 4 (by decide)
   · exact H 1 2 (by decide)
   · exact H 1 3 (by decide)
   · exact H 1 4 (by decide)
   · exact H 2 3 (by decide)
   · exact H 2 4 (by decide)
   · exact H 3 4 (by decide)
   · have g := Equiv.sum_comp σ (fun i => ‖v i‖ ^2)
     change (∑ i, ‖v (f i)‖^2) = M (rad v) at g
     have l := lt_of_eq_of_lt g bad
     simp [I,f,Fin.sum_univ_succ] at l
     linarith! only [l,moment5 (v a) (v b) (v c) (v d) (v e)]
 apply contactLogic
   (dist (v 0) (v 1) = 1) (dist (v 0) (v 2) = 1) (dist (v 0) (v 3) = 1) (dist (v 0) (v 4) = 1) (dist (v 1) (v 2) = 1) (dist (v 1) (v 3) = 1) (dist (v 1) (v 4) = 1) (dist (v 2) (v 3) = 1) (dist (v 2) (v 4) = 1) (dist (v 3) (v 4) = 1)
 · obtain ⟨k,hk,hj,he⟩ := two 0 1 (by decide)
   have k' : k=2 ∨ k=3 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 0 → k ≠ 1 → k=2 ∨ k=3 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 0 2 (by decide)
   have k' : k=1 ∨ k=3 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 0 → k ≠ 2 → k=1 ∨ k=3 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 0 3 (by decide)
   have k' : k=1 ∨ k=2 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 0 → k ≠ 3 → k=1 ∨ k=2 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 0 4 (by decide)
   have k' : k=1 ∨ k=2 ∨ k=3 := (by exact (show ∀ k : I, k ≠ 0 → k ≠ 4 → k=1 ∨ k=2 ∨ k=3 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 1 0 (by decide)
   have k' : k=2 ∨ k=3 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 1 → k ≠ 0 → k=2 ∨ k=3 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 1 2 (by decide)
   have k' : k=0 ∨ k=3 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 1 → k ≠ 2 → k=0 ∨ k=3 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 1 3 (by decide)
   have k' : k=0 ∨ k=2 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 1 → k ≠ 3 → k=0 ∨ k=2 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 1 4 (by decide)
   have k' : k=0 ∨ k=2 ∨ k=3 := (by exact (show ∀ k : I, k ≠ 1 → k ≠ 4 → k=0 ∨ k=2 ∨ k=3 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 2 0 (by decide)
   have k' : k=1 ∨ k=3 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 2 → k ≠ 0 → k=1 ∨ k=3 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 2 1 (by decide)
   have k' : k=0 ∨ k=3 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 2 → k ≠ 1 → k=0 ∨ k=3 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 2 3 (by decide)
   have k' : k=0 ∨ k=1 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 2 → k ≠ 3 → k=0 ∨ k=1 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 2 4 (by decide)
   have k' : k=0 ∨ k=1 ∨ k=3 := (by exact (show ∀ k : I, k ≠ 2 → k ≠ 4 → k=0 ∨ k=1 ∨ k=3 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 3 0 (by decide)
   have k' : k=1 ∨ k=2 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 3 → k ≠ 0 → k=1 ∨ k=2 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 3 1 (by decide)
   have k' : k=0 ∨ k=2 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 3 → k ≠ 1 → k=0 ∨ k=2 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 3 2 (by decide)
   have k' : k=0 ∨ k=1 ∨ k=4 := (by exact (show ∀ k : I, k ≠ 3 → k ≠ 2 → k=0 ∨ k=1 ∨ k=4 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 3 4 (by decide)
   have k' : k=0 ∨ k=1 ∨ k=2 := (by exact (show ∀ k : I, k ≠ 3 → k ≠ 4 → k=0 ∨ k=1 ∨ k=2 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · rw [dist_comm] at he;exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 4 0 (by decide)
   have k' : k=1 ∨ k=2 ∨ k=3 := (by exact (show ∀ k : I, k ≠ 4 → k ≠ 0 → k=1 ∨ k=2 ∨ k=3 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · rw [dist_comm] at he;exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 4 1 (by decide)
   have k' : k=0 ∨ k=2 ∨ k=3 := (by exact (show ∀ k : I, k ≠ 4 → k ≠ 1 → k=0 ∨ k=2 ∨ k=3 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · rw [dist_comm] at he;exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 4 2 (by decide)
   have k' : k=0 ∨ k=1 ∨ k=3 := (by exact (show ∀ k : I, k ≠ 4 → k ≠ 2 → k=0 ∨ k=1 ∨ k=3 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · rw [dist_comm] at he;exact Or.inr (Or.inr he)
 · obtain ⟨k,hk,hj,he⟩ := two 4 3 (by decide)
   have k' : k=0 ∨ k=1 ∨ k=2 := (by exact (show ∀ k : I, k ≠ 4 → k ≠ 3 → k=0 ∨ k=1 ∨ k=2 by decide) k hk hj)
   rcases k' with rfl|rfl|rfl
   · rw [dist_comm] at he;exact Or.inl he
   · rw [dist_comm] at he;exact Or.inr (Or.inl he)
   · rw [dist_comm] at he;exact Or.inr (Or.inr he)
 · intro e01 e12 e23 e34 e04
   exact cycle (order 0 1 2 3 4 (by unfold Function.Injective;decide))
     e01 e12 e23 e34 e04
 · intro e01 e12 e24 e43 e03
   exact cycle (order 0 1 2 4 3 (by unfold Function.Injective;decide))
     e01 e12 e24 (by rw [dist_comm]; exact e43) e03
 · intro e01 e13 e32 e24 e04
   exact cycle (order 0 1 3 2 4 (by unfold Function.Injective;decide))
     e01 e13 (by rw [dist_comm]; exact e32) e24 e04
 · intro e01 e13 e34 e42 e02
   exact cycle (order 0 1 3 4 2 (by unfold Function.Injective;decide))
     e01 e13 e34 (by rw [dist_comm]; exact e42) e02
 · intro e01 e14 e42 e23 e03
   exact cycle (order 0 1 4 2 3 (by unfold Function.Injective;decide))
     e01 e14 (by rw [dist_comm]; exact e42) e23 e03
 · intro e01 e14 e43 e32 e02
   exact cycle (order 0 1 4 3 2 (by unfold Function.Injective;decide))
     e01 e14 (by rw [dist_comm]; exact e43) (by rw [dist_comm]; exact e32) e02
 · intro e02 e21 e13 e34 e04
   exact cycle (order 0 2 1 3 4 (by unfold Function.Injective;decide))
     e02 (by rw [dist_comm]; exact e21) e13 e34 e04
 · intro e02 e21 e14 e43 e03
   exact cycle (order 0 2 1 4 3 (by unfold Function.Injective;decide))
     e02 (by rw [dist_comm]; exact e21) e14 (by rw [dist_comm]; exact e43) e03
 · intro e02 e23 e31 e14 e04
   exact cycle (order 0 2 3 1 4 (by unfold Function.Injective;decide))
     e02 e23 (by rw [dist_comm]; exact e31) e14 e04
 · intro e02 e24 e41 e13 e03
   exact cycle (order 0 2 4 1 3 (by unfold Function.Injective;decide))
     e02 e24 (by rw [dist_comm]; exact e41) e13 e03
 · intro e03 e31 e12 e24 e04
   exact cycle (order 0 3 1 2 4 (by unfold Function.Injective;decide))
     e03 (by rw [dist_comm]; exact e31) e12 e24 e04
 · intro e03 e32 e21 e14 e04
   exact cycle (order 0 3 2 1 4 (by unfold Function.Injective;decide))
     e03 (by rw [dist_comm]; exact e32) (by rw [dist_comm]; exact e21) e14 e04
 · intro e02 e03 e04 e12 e13 e14
   exact bip (order 0 1 2 3 4 (by unfold Function.Injective;decide))
     e02 e03 e04 e12 e13 e14
 · intro e01 e03 e04 e21 e23 e24
   exact bip (order 0 2 1 3 4 (by unfold Function.Injective;decide))
     e01 e03 e04 (by rw [dist_comm]; exact e21) e23 e24
 · intro e01 e02 e04 e31 e32 e34
   exact bip (order 0 3 1 2 4 (by unfold Function.Injective;decide))
     e01 e02 e04 (by rw [dist_comm]; exact e31) (by rw [dist_comm]; exact e32) e34
 · intro e01 e02 e03 e41 e42 e43
   exact bip (order 0 4 1 2 3 (by unfold Function.Injective;decide))
     e01 e02 e03 (by rw [dist_comm]; exact e41) (by rw [dist_comm]; exact e42) (by rw [dist_comm]; exact e43)
 · intro e10 e13 e14 e20 e23 e24
   exact bip (order 1 2 0 3 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e10) e13 e14 (by rw [dist_comm]; exact e20) e23 e24
 · intro e10 e12 e14 e30 e32 e34
   exact bip (order 1 3 0 2 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e10) e12 e14 (by rw [dist_comm]; exact e30) (by rw [dist_comm]; exact e32) e34
 · intro e10 e12 e13 e40 e42 e43
   exact bip (order 1 4 0 2 3 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e10) e12 e13 (by rw [dist_comm]; exact e40) (by rw [dist_comm]; exact e42) (by rw [dist_comm]; exact e43)
 · intro e20 e21 e24 e30 e31 e34
   exact bip (order 2 3 0 1 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e20) (by rw [dist_comm]; exact e21) e24 (by rw [dist_comm]; exact e30) (by rw [dist_comm]; exact e31) e34
 · intro e20 e21 e23 e40 e41 e43
   exact bip (order 2 4 0 1 3 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e20) (by rw [dist_comm]; exact e21) e23 (by rw [dist_comm]; exact e40) (by rw [dist_comm]; exact e41) (by rw [dist_comm]; exact e43)
 · intro e30 e31 e32 e40 e41 e42
   exact bip (order 3 4 0 1 2 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e30) (by rw [dist_comm]; exact e31) (by rw [dist_comm]; exact e32) (by rw [dist_comm]; exact e40) (by rw [dist_comm]; exact e41) (by rw [dist_comm]; exact e42)
 · intro e01 e02 e12 e03 e04 e34
   exact butterfly (order 0 1 2 3 4 (by unfold Function.Injective;decide))
     e01 e02 e12 e03 e04 e34
 · intro e01 e03 e13 e02 e04 e24
   exact butterfly (order 0 1 3 2 4 (by unfold Function.Injective;decide))
     e01 e03 e13 e02 e04 e24
 · intro e01 e04 e14 e02 e03 e23
   exact butterfly (order 0 1 4 2 3 (by unfold Function.Injective;decide))
     e01 e04 e14 e02 e03 e23
 · intro e10 e12 e02 e13 e14 e34
   exact butterfly (order 1 0 2 3 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e10) e12 e02 e13 e14 e34
 · intro e10 e13 e03 e12 e14 e24
   exact butterfly (order 1 0 3 2 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e10) e13 e03 e12 e14 e24
 · intro e10 e14 e04 e12 e13 e23
   exact butterfly (order 1 0 4 2 3 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e10) e14 e04 e12 e13 e23
 · intro e20 e21 e01 e23 e24 e34
   exact butterfly (order 2 0 1 3 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e20) (by rw [dist_comm]; exact e21) e01 e23 e24 e34
 · intro e20 e23 e03 e21 e24 e14
   exact butterfly (order 2 0 3 1 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e20) e23 e03 (by rw [dist_comm]; exact e21) e24 e14
 · intro e20 e24 e04 e21 e23 e13
   exact butterfly (order 2 0 4 1 3 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e20) e24 e04 (by rw [dist_comm]; exact e21) e23 e13
 · intro e30 e31 e01 e32 e34 e24
   exact butterfly (order 3 0 1 2 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e30) (by rw [dist_comm]; exact e31) e01 (by rw [dist_comm]; exact e32) e34 e24
 · intro e30 e32 e02 e31 e34 e14
   exact butterfly (order 3 0 2 1 4 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e30) (by rw [dist_comm]; exact e32) e02 (by rw [dist_comm]; exact e31) e34 e14
 · intro e30 e34 e04 e31 e32 e12
   exact butterfly (order 3 0 4 1 2 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e30) e34 e04 (by rw [dist_comm]; exact e31) (by rw [dist_comm]; exact e32) e12
 · intro e40 e41 e01 e42 e43 e23
   exact butterfly (order 4 0 1 2 3 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e40) (by rw [dist_comm]; exact e41) e01 (by rw [dist_comm]; exact e42) (by rw [dist_comm]; exact e43) e23
 · intro e40 e42 e02 e41 e43 e13
   exact butterfly (order 4 0 2 1 3 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e40) (by rw [dist_comm]; exact e42) e02 (by rw [dist_comm]; exact e41) (by rw [dist_comm]; exact e43) e13
 · intro e40 e43 e03 e41 e42 e12
   exact butterfly (order 4 0 3 1 2 (by unfold Function.Injective;decide))
     (by rw [dist_comm]; exact e40) (by rw [dist_comm]; exact e43) e03 (by rw [dist_comm]; exact e41) (by rw [dist_comm]; exact e42) e12
end Direct

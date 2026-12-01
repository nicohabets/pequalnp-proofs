import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3557

theorem memc {α : Type} [Fintype α] (P : α → Prop) (a : α) :
    a ∈ @Finset.filter α P (fun x => Classical.propDecidable (P x)) Finset.univ ↔ P a := by
  simp

theorem kill {k n : Nat} (R : Finset (Fin n → Bool)) (bit : Bool → ZMod k) (x : Fin n → Bool)
    (c : (Fin n → Bool) → ZMod k)
    (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i))
    (a0 : ZMod k) (a : Fin n → ZMod k) (hR : ∀ p ∈ R, a0 + ∑ i, a i * bit (p i) = 0) :
    a0 + ∑ i, a i * bit (x i) = 0 := by
  have e : a0 + ∑ i, a i * bit (x i) = ∑ p ∈ R, c p * (a0 + ∑ i, a i * bit (p i)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, h1, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← h2 i, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])

theorem single1 {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hm : x ∈ R) :
    (∑ p ∈ R, if p = x then (1 : ZMod k) else 0) = 1 := by
  simp [hm]

theorem single {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hm : x ∈ R)
    (g : (Fin n → Bool) → ZMod k) :
    (∑ p ∈ R, (if p = x then (1 : ZMod k) else 0) * g p) = g x := by
  simp [hm]

theorem pt (x : Fin 4 → Bool) :
    (((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1) → ((1 : ZMod 4) + ∑ i, (![3, 3, 3, 1] : Fin 4 → ZMod 4) i * (if x i = true then (1 : ZMod 4) else 0)) = 0) ∧ (((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1) ∨ ((1 : ZMod 4) + ∑ i, (![3, 3, 3, 1] : Fin 4 → ZMod 4) i * (if x i = true then (1 : ZMod 4) else 0)) ≠ 0) := by
  have key : ∀ b0 b1 b2 b3 : Bool,
      (((∑ i : Fin 4, if ![b0, b1, b2, b3] i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1) → ((1 : ZMod 4) + ∑ i, (![3, 3, 3, 1] : Fin 4 → ZMod 4) i * (if ![b0, b1, b2, b3] i = true then (1 : ZMod 4) else 0)) = 0) ∧ (((∑ i : Fin 4, if ![b0, b1, b2, b3] i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1) ∨ ((1 : ZMod 4) + ∑ i, (![3, 3, 3, 1] : Fin 4 → ZMod 4) i * (if ![b0, b1, b2, b3] i = true then (1 : ZMod 4) else 0)) ≠ 0) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _

end PEqualNP.Outside.L_lib_3557

open PEqualNP.Outside.L_lib_3557 in
theorem PEqualNP.Outside.L_lib_3557 :
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel := by
  dsimp only
  ext x
  constructor
  · intro hx
    obtain ⟨c, h1, h2⟩ := (memc _ _).mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have k0 := kill _ (fun v : Bool => if v = true then (1 : ZMod 4) else 0) x c h1 h2 1 (![3, 3, 3, 1] : Fin 4 → ZMod 4)
      (fun p hp => ((pt p).1 (Finset.mem_filter.mp hp).2))
    rcases (pt x).2 with hc | hn0
    · exact hc
    · exact absurd k0 hn0
  · intro hm
    refine (memc _ _).mpr ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · exact single1 _ x hm
    · exact single _ x hm (fun p => if p i = true then (1 : ZMod 4) else 0)

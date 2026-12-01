import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3507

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

theorem pt (x : Fin 1 → Bool) :
    (((∑ i : Fin 1, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1) → True) ∧ (((∑ i : Fin 1, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1)) := by
  have key : ∀ b0 : Bool,
      (((∑ i : Fin 1, if ![b0] i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1) → True) ∧ (((∑ i : Fin 1, if ![b0] i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    decide +kernel
  have hx : x = ![x 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact key _

end PEqualNP.Outside.L_lib_3507

open PEqualNP.Outside.L_lib_3507 in
theorem PEqualNP.Outside.L_lib_3507 :
    let rel : Finset (Fin 1 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 1, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 1 → Bool) → (Fin 1 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 1 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 1 → Bool) → Finset (Fin 1 → Bool) := fun k R =>
      @Finset.filter (Fin 1 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel := by
  dsimp only
  ext x
  constructor
  · intro hx
    obtain ⟨c, h1, h2⟩ := (memc _ _).mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (pt x).2 with hc
    · exact hc
  · intro hm
    refine (memc _ _).mpr ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · exact single1 _ x hm
    · exact single _ x hm (fun p => if p i = true then (1 : ZMod 3) else 0)

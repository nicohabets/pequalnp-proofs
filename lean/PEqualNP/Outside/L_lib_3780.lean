import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3780

theorem memc {α : Type} [Fintype α] (P : α → Prop) (a : α) :
    a ∈ @Finset.filter α P (fun x => Classical.propDecidable (P x)) Finset.univ ↔ P a := by
  simp

theorem restrict {n k : Nat} (R T : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ZMod k)
    (hT : T ⊆ R) (hf : ∀ p, p ∉ T → f p = 0) :
    (∑ p ∈ R, f p) = ∑ p ∈ T, f p :=
  (Finset.sum_subset hT (fun p _ hp => hf p hp)).symm

end PEqualNP.Outside.L_lib_3780

open PEqualNP.Outside.L_lib_3780 in
theorem PEqualNP.Outside.L_lib_3780 :
    ¬ (let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 12, 17, 22, 24, 39, 41, 46, 51, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel) := by
  intro h
  dsimp only at h
  have h2 := Finset.ext_iff.mp h ![false, false, false, true, false, false]
  have hT : ({![false, false, false, true, true, false], ![false, true, true, true, false, true], ![false, true, true, true, true, true]} : Finset (Fin 6 → Bool)) ⊆ Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 12, 17, 22, 24, 39, 41, 46, 51, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  have hz : ∀ p : Fin 6 → Bool, p ∉ ({![false, false, false, true, true, false], ![false, true, true, true, false, true], ![false, true, true, true, true, true]} : Finset (Fin 6 → Bool)) → (fun p => (if p = ![false, false, false, true, true, false] then (1 : ZMod 4) else 0) + (if p = ![false, true, true, true, false, true] then (1 : ZMod 4) else 0) + (if p = ![false, true, true, true, true, true] then (3 : ZMod 4) else 0)) p = 0 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨h0, h1, h2⟩ := hp
    simp only [h0, h1, h2, ite_false, add_zero]
  have h4 : ![false, false, false, true, false, false] ∉ Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 12, 17, 22, 24, 39, 41, 46, 51, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    intro hh
    have h5 := (Finset.mem_filter.mp hh).2
    revert h5
    decide +kernel
  refine h4 (h2.mp ((memc _ _).mpr ⟨fun p => (if p = ![false, false, false, true, true, false] then (1 : ZMod 4) else 0) + (if p = ![false, true, true, true, false, true] then (1 : ZMod 4) else 0) + (if p = ![false, true, true, true, true, true] then (3 : ZMod 4) else 0), ?_, fun i => ?_⟩))
  · rw [restrict _ _ _ hT (fun p hp => hz p hp)]
    decide +kernel
  · rw [restrict _ _ _ hT (fun p hp => by rw [hz p hp, zero_mul])]
    revert i
    decide +kernel

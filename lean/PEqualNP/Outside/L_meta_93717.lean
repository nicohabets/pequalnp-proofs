import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93717

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- For each pair a < c with c - a at least 2: the OR over a < b < c of the two edges ab and bc,
  then AND with the edge ac; the outputs are ORed in order of c, so the first part with c at most
  4 is the answer on vertices 0 to 4. -/
def witness : Circuit where
  gates := [
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.and, [6, 22]⟩,
    ⟨GateOp.or, [21, 23]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [28, 27]⟩,
    ⟨GateOp.and, [3, 29]⟩,
    ⟨GateOp.or, [24, 30]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.and, [6, 12]⟩,
    ⟨GateOp.or, [32, 33]⟩,
    ⟨GateOp.and, [7, 34]⟩,
    ⟨GateOp.or, [31, 35]⟩,
    ⟨GateOp.and, [9, 12]⟩,
    ⟨GateOp.and, [10, 37]⟩,
    ⟨GateOp.or, [36, 38]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.or, [40, 41]⟩,
    ⟨GateOp.or, [44, 42]⟩,
    ⟨GateOp.or, [45, 43]⟩,
    ⟨GateOp.and, [4, 46]⟩,
    ⟨GateOp.or, [39, 47]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.and, [6, 13]⟩,
    ⟨GateOp.and, [7, 14]⟩,
    ⟨GateOp.or, [49, 50]⟩,
    ⟨GateOp.or, [52, 51]⟩,
    ⟨GateOp.and, [8, 53]⟩,
    ⟨GateOp.or, [48, 54]⟩,
    ⟨GateOp.and, [9, 13]⟩,
    ⟨GateOp.and, [10, 14]⟩,
    ⟨GateOp.or, [56, 57]⟩,
    ⟨GateOp.and, [11, 58]⟩,
    ⟨GateOp.or, [55, 59]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.and, [13, 61]⟩,
    ⟨GateOp.or, [60, 62]⟩]
  output := 63

/-- The wire of the answer on all vertices. -/
def wireAll : ℕ := 63

/-- The wire of the answer on vertices 0 to 4. -/
def wireSub : ℕ := 39

end PEqualNP.Outside.L_meta_93717

open PEqualNP.Outside.L_meta_93717 in
theorem PEqualNP.Outside.L_meta_93717 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 50 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 15 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 0 && x 4 && x 8) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 1 && x 4 && x 11) || (x 2 && x 3 && x 12) || (x 2 && x 4 && x 13) || (x 3 && x 4 && x 14) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 5 && x 8 && x 11) || (x 6 && x 7 && x 12) || (x 6 && x 8 && x 13) || (x 7 && x 8 && x 14) || (x 9 && x 10 && x 12) || (x 9 && x 11 && x 13) || (x 10 && x 11 && x 14) || (x 12 && x 13 && x 14))) ∧ (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 1 && x 5) || (x 0 && x 2 && x 6) || (x 0 && x 3 && x 7) || (x 1 && x 2 && x 9) || (x 1 && x 3 && x 10) || (x 2 && x 3 && x 12) || (x 5 && x 6 && x 9) || (x 5 && x 7 && x 10) || (x 6 && x 7 && x 12) || (x 9 && x 10 && x 12))) := by
  refine ⟨witness, ?_, by decide, ?_, wireAll, wireSub, ?_, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk a ha
    have hk' : k < 49 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp [witness]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [witness] at hk <;> subst hk <;> simp at ha <;> omega
  · intro x
    simp [witness, wireAll, PEqualNP.CircuitLowerBounds.Circuit.wires,
      PEqualNP.CircuitLowerBounds.GateOp.eval, List.ofFn_succ]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    constructor <;> intro h <;> aesop
  · intro x
    simp [witness, wireSub, PEqualNP.CircuitLowerBounds.Circuit.wires,
      PEqualNP.CircuitLowerBounds.GateOp.eval, List.ofFn_succ]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    constructor <;> intro h <;> aesop


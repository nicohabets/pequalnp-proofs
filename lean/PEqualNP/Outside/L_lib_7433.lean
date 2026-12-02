import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

-- The no-prev lemmas noPrev, eval_static, fold_static, iter_static and answer_static are taken
-- from PEqualNP.Outside.L_meta_115650 (merged on upstream main), with credit to its author.

namespace PEqualNP.Outside.L_lib_7433

open PEqualNP.UniformTemplate

def rules : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.ex 3 5, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.ex 3 7, PEqualNP.UniformTemplate.Rule.and 1 6, PEqualNP.UniformTemplate.Rule.and 9 8, PEqualNP.UniformTemplate.Rule.not 10]

theorem formed : WellFormed 3 true rules = true := by decide +kernel

def noPrev : Rule → Bool
  | .prev _ => false
  | _ => true

theorem eval_static (n r m : Nat) (p q cur : List Nat) (rl : Rule) (h : noPrev rl = true) :
    evalRule n r m p cur rl = evalRule n r m q cur rl := by
  cases rl <;> first | rfl | exact Bool.noConfusion h

theorem fold_static (n r m : Nat) (p q : List Nat) : ∀ (rs : List Rule), rs.all noPrev = true →
    ∀ cur : List Nat, rs.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) cur =
      rs.foldl (fun cur rl => cur ++ [evalRule n r m q cur rl]) cur := by
  intro rs
  induction rs with
  | nil => intro _ cur; rfl
  | cons x rest ih =>
    intro h cur
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, List.foldl_cons, eval_static n r m p q cur x h.1]
    exact ih h.2 _

theorem iter_static (n r m : Nat) (rs : List Rule) (h : rs.all noPrev = true) :
    ∀ (k : Nat) (s : List Nat), iter n r m rs (k + 1) s = PEqualNP.UniformTemplate.round n r m rs [] := by
  intro k
  induction k with
  | zero =>
    intro s
    unfold iter iter PEqualNP.UniformTemplate.round
    exact fold_static n r m s [] rs h []
  | succ k ih =>
    intro s
    unfold iter
    exact ih _

theorem answer_static (n r m : Nat) (rs : List Rule) (h : rs.all noPrev = true)
    (hpos : 0 < rs.length * n ^ r) :
    answer n r m rs = (getRel (PEqualNP.UniformTemplate.round n r m rs []) rs.length == 2 ^ (n ^ r) - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, rs.length * n ^ r = k + 1 := ⟨rs.length * n ^ r - 1, by omega⟩
  unfold answer
  rw [hk, iter_static n r m rs h]

theorem quiet : rules.all noPrev = true := by decide

/-- the answer, computed from one round -/
def ansR (n m : Nat) : Bool :=
  getRel (PEqualNP.UniformTemplate.round n 3 m rules []) rules.length == 2 ^ (n ^ 3) - 1

/-- frontier width at most one, as a Bool -/
def fwB (n m : Nat) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    !(decide (u < v) && (List.range n).any (fun w => decide (v < w) && adj m u w) &&
      (List.range n).any (fun w => decide (v < w) && adj m v w))

theorem fw_iff (n m : Nat) : fwB n m = true ↔ ∀ u v : ℕ, u < v → v < n →
    ¬ ((∃ w₁ : ℕ, v < w₁ ∧ w₁ < n ∧ adj m u w₁ = true) ∧
       (∃ w₂ : ℕ, v < w₂ ∧ w₂ < n ∧ adj m v w₂ = true)) := by
  unfold fwB
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq,
    Bool.eq_false_iff, ne_eq]
  constructor
  · rintro h u v huv hv ⟨⟨w1, h1, h1n, h1a⟩, ⟨w2, h2, h2n, h2a⟩⟩
    exact h u (by omega) v hv ⟨⟨huv, w1, h1n, h1, h1a⟩, w2, h2n, h2, h2a⟩
  · rintro h u hu v hv ⟨⟨huv, w1, h1n, h1, h1a⟩, w2, h2n, h2, h2a⟩
    exact h u v huv hv ⟨⟨w1, h1, h1n, h1a⟩, w2, h2, h2n, h2a⟩

def ok (n m : Nat) : Bool := (ansR n m == fwB n m) && (!ansR n m || threeCol n m)

def okRange (n a b : Nat) : Bool := (List.range' a b).all (ok n)

theorem ofRange {n a b : Nat} (h : okRange n a b = true) (m : Nat) (h1 : a ≤ m) (h2 : m < a + b) :
    ok n m = true := by
  unfold okRange at h
  rw [List.all_eq_true] at h
  exact h m (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem c0 : okRange 1 0 1 = true := by decide +kernel

theorem c1 : okRange 2 0 2 = true := by decide +kernel

theorem c2 : okRange 3 0 8 = true := by decide +kernel

theorem c3 : okRange 4 0 16 = true := by decide +kernel

theorem c4 : okRange 4 16 16 = true := by decide +kernel

theorem c5 : okRange 4 32 16 = true := by decide +kernel

theorem c6 : okRange 4 48 16 = true := by decide +kernel

theorem okAll (n m : Nat) (h1 : 1 ≤ n) (h4 : n ≤ 4) (hm : m < 2 ^ (n * (n - 1) / 2)) : ok n m = true := by
  interval_cases n
  · exact ofRange c0 m (by omega) (by simpa using hm)
  · exact ofRange c1 m (by omega) (by simpa using hm)
  · exact ofRange c2 m (by omega) (by simpa using hm)
  · have hm' : m < 64 := by simpa using hm
    rcases (show m < 16 ∨ (16 ≤ m ∧ m < 32) ∨ (32 ≤ m ∧ m < 48) ∨ 48 ≤ m by omega) with h | h | h | h
    · exact ofRange c3 m (by omega) (by omega)
    · exact ofRange c4 m (by omega) (by omega)
    · exact ofRange c5 m (by omega) (by omega)
    · exact ofRange c6 m (by omega) (by omega)

theorem main : (∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ m : ℕ, m < 2 ^ (n * (n - 1) / 2) →
    (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      ∀ u v : ℕ, u < v → v < n →
        ¬ ((∃ w₁ : ℕ, v < w₁ ∧ w₁ < n ∧ PEqualNP.UniformTemplate.adj m u w₁ = true) ∧
           (∃ w₂ : ℕ, v < w₂ ∧ w₂ < n ∧ PEqualNP.UniformTemplate.adj m v w₂ = true))) ∧
    (PEqualNP.UniformTemplate.answer n 3 m rules = true →
      PEqualNP.UniformTemplate.threeCol n m = true)) := by
  intro n h1 h4 m hm
  have hok := okAll n m h1 h4 hm
  have ha : answer n 3 m rules = ansR n m :=
    answer_static n 3 m rules quiet (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  rw [ha, ← fw_iff]
  unfold ok at hok
  revert hok
  cases ansR n m <;> cases fwB n m <;> cases threeCol n m <;> simp

theorem small : answer 3 3 6 rules = false := by
  rw [answer_static 3 3 6 rules quiet (by decide)]
  decide +kernel

theorem colour : threeCol 3 6 = true := by decide +kernel

end PEqualNP.Outside.L_lib_7433

open PEqualNP.Outside.L_lib_7433 in
theorem PEqualNP.Outside.L_lib_7433 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.ex 3 5, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.ex 3 7, PEqualNP.UniformTemplate.Rule.and 1 6, PEqualNP.UniformTemplate.Rule.and 9 8, PEqualNP.UniformTemplate.Rule.not 10]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ m : ℕ, m < 2 ^ (n * (n - 1) / 2) →
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      ∀ u v : ℕ, u < v → v < n →
        ¬ ((∃ w₁ : ℕ, v < w₁ ∧ w₁ < n ∧ PEqualNP.UniformTemplate.adj m u w₁ = true) ∧
           (∃ w₂ : ℕ, v < w₂ ∧ w₂ < n ∧ PEqualNP.UniformTemplate.adj m v w₂ = true))) ∧
    (PEqualNP.UniformTemplate.answer n 3 m T = true →
      PEqualNP.UniformTemplate.threeCol n m = true)) ∧
  PEqualNP.UniformTemplate.answer 3 3 6 T = false ∧
  PEqualNP.UniformTemplate.threeCol 3 6 = true)) := by
  exact ⟨formed, main, small, colour⟩

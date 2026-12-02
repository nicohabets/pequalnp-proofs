import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

-- The no-prev lemmas noPrev, eval_static, fold_static, iter_static and answer_static are taken
-- from PEqualNP.Outside.L_meta_115650, and testBit_maskOf, maskOf_not, maskOf_full, pair_mod and
-- pair_div from PEqualNP.Outside.L_meta_119916 (both merged on upstream main), with credit to
-- their authors.

namespace PEqualNP.Outside.L_lib_7431

open PEqualNP.UniformTemplate

def rules : List Rule := [Rule.E 1 2, Rule.not 1]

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

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_not (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  cases a <;> cases b <;> rfl

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    (maskOf N p == 2 ^ N - 1) = true ↔ ∀ t, t < N → p t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    have h1 : (maskOf N p).testBit t = (2 ^ N - 1).testBit t := by rw [h]
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one] at h1
    simpa [ht] using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

theorem pair_mod (n d1 d2 : Nat) (h1 : d1 < n) : (n * d2 + d1) % n = d1 := by
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt h1

theorem pair_div (n d1 d2 : Nat) (h1 : d1 < n) : (n * d2 + d1) / n = d2 := by
  have hn : 0 < n := by omega
  rw [Nat.mul_add_div hn, Nat.div_eq_of_lt h1]
  rfl

theorem quiet : rules.all noPrev = true := by decide

theorem last (n m : Nat) : getRel (PEqualNP.UniformTemplate.round n 2 m rules []) rules.length =
    (2 ^ (n ^ 2) - 1) ^^^ maskOf (n ^ 2) (fun t => adj m (dig n t 1) (dig n t 2)) := rfl

theorem main (n m : Nat) (hn : 1 ≤ n) : answer n 2 m rules = true ↔
    ∀ u v : ℕ, u < n → v < n → adj m u v = false := by
  rw [answer_static n 2 m rules quiet (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))), last,
    maskOf_not, maskOf_full]
  constructor
  · intro h u v hu hv
    have ht : n * v + u < n ^ 2 := by
      have : n * v + u < n * (v + 1) := by rw [Nat.mul_succ]; omega
      have h2 : n * (v + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
      rw [pow_two]; omega
    have h1 := h (n * v + u) ht
    have d1 : dig n (n * v + u) 1 = u := by
      unfold dig
      rw [Nat.sub_self, pow_zero, Nat.div_one, pair_mod n u v hu]
    have d2 : dig n (n * v + u) 2 = v := by
      unfold dig
      rw [show 2 - 1 = 1 from rfl, pow_one, pair_div n u v hu, Nat.mod_eq_of_lt hv]
    rw [d1, d2] at h1
    simpa using h1
  · intro h t _
    have hp : 0 < n := by omega
    have h1 := h (dig n t 1) (dig n t 2) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    rw [h1]
    rfl

end PEqualNP.Outside.L_lib_7431

open PEqualNP.Outside.L_lib_7431 in
theorem PEqualNP.Outside.L_lib_7431 : (∀ n m : ℕ, 1 ≤ n →
  (PEqualNP.UniformTemplate.answer n 2 m
      [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1] = true ↔
   ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = false)) := by
  intro n m hn
  exact main n m hn

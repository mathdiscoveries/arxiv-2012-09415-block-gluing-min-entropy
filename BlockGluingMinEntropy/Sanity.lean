/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlockGluingMinEntropy

/-!
# Sanity Tests (`BlockGluingMinEntropy.Sanity`)

Affirmative and negative unit tests for all six domain definitions in `Challenge.lean`,
including the frozen target's `minGluingLang_valid` and `minGluingLang_small_words` checks.
-/

@[expose] public section

namespace BlockGluingMinEntropy.Sanity

open BlockGluingMinEntropy

/-- Target sanity check 1: for every `c : ℕ`, `minGluingLang c` is a valid `c`-block-gluing
binary subshift language (gluing via all-`false` blocks). -/
theorem minGluingLang_valid (c : ℕ) :
    IsSubshiftLanguage (minGluingLang c) ∧ IsBlockGluing c (minGluingLang c) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i _ hi
    simp at hi
  · intro u v w huv i j hi hj hij hti htj
    have hi' : u.length + i < (u ++ v ++ w).length := by simp; omega
    have hj' : u.length + j < (u ++ v ++ w).length := by simp; omega
    have h1 : (u ++ v ++ w)[u.length + i]'hi' = true := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simpa using hti
    have h2 : (u ++ v ++ w)[u.length + j]'hj' = true := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simpa using htj
    have hgap := huv (u.length + i) (u.length + j) hi' hj' (by omega) h1 h2
    omega
  · intro u hu
    refine ⟨⟨false, ?_⟩, ⟨false, ?_⟩⟩
    · intro i j hi hj hij hti htj
      cases i with
      | zero => simp at hti
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.length_cons] at hi hj
          simp only [List.getElem_cons_succ] at hti htj
          have hgap := hu i' j' (by omega) (by omega) (by omega) hti htj
          omega
    · intro i j hi hj hij hti htj
      simp only [List.length_append, List.length_singleton] at hi hj
      by_cases hju : j < u.length
      · have hiu : i < u.length := by omega
        rw [List.getElem_append_left hiu] at hti
        rw [List.getElem_append_left hju] at htj
        exact hu i j hiu hju hij hti htj
      · have hjeq : j = u.length := by omega
        subst hjeq
        rw [List.getElem_append_right (le_refl _)] at htj
        simp at htj
  · intro u hu v hv n hn
    refine ⟨List.replicate n false, List.length_replicate, ?_⟩
    intro i j hi hj hij hti htj
    have hlen_mid : (u ++ List.replicate n false).length = u.length + n := by simp
    simp only [List.length_append, List.length_replicate] at hi hj
    by_cases hjmid : j < u.length + n
    · have himid : i < u.length + n := by omega
      rw [List.getElem_append_left (by omega)] at hti htj
      by_cases hju : j < u.length
      · have hiu : i < u.length := by omega
        rw [List.getElem_append_left hiu] at hti
        rw [List.getElem_append_left hju] at htj
        exact hu i j hiu hju hij hti htj
      · rw [List.getElem_append_right (by omega)] at htj
        simp at htj
    · by_cases hiu : i < u.length
      · omega
      · by_cases himid : i < u.length + n
        · rw [List.getElem_append_left (by omega)] at hti
          rw [List.getElem_append_right (by omega)] at hti
          simp at hti
        · rw [List.getElem_append_right (by omega)] at hti htj
          simp only [List.length_append, List.length_replicate] at hti htj
          have hgap := hv (i - (u.length + n)) (j - (u.length + n))
            (by omega) (by omega) (by omega) hti htj
          omega

/-! ### `IsSubshiftLanguage` affirmative & negative tests -/

theorem isSubshiftLanguage_minGluingLang_one : IsSubshiftLanguage (minGluingLang 1) :=
  (minGluingLang_valid 1).1

theorem not_isSubshiftLanguage_empty : ¬ IsSubshiftLanguage (∅ : Set (List Bool)) :=
  fun h => h.1

/-! ### `IsBlockGluing` affirmative & negative tests -/

theorem isBlockGluing_minGluingLang_one : IsBlockGluing 1 (minGluingLang 1) :=
  (minGluingLang_valid 1).2

theorem not_isBlockGluing_singleton_nil : ¬ IsBlockGluing 1 ({[]} : Set (List Bool)) := by
  intro h
  obtain ⟨w, hlen, hmem⟩ := h [] rfl [] rfl 1 le_rfl
  simp only [List.nil_append, List.append_nil, Set.mem_singleton_iff] at hmem
  subst hmem
  simp at hlen

/-! ### `wordCount` affirmative & negative tests -/

theorem wordCount_empty_one : wordCount (∅ : Set (List Bool)) 1 = 0 := by
  unfold wordCount; simp

theorem wordCount_empty_one_ne_one : wordCount (∅ : Set (List Bool)) 1 ≠ 1 := by
  rw [wordCount_empty_one]; decide

theorem wordCount_univ_one : wordCount (Set.univ : Set (List Bool)) 1 = 2 := by
  unfold wordCount; simp

/-! ### `subshiftEntropy` affirmative & negative tests -/

theorem subshiftEntropy_sft00_111_pos : 0 < subshiftEntropy sftAvoid00And111 :=
  sftAvoid00And111_entropy_pos_and_lt_X3.1

theorem subshiftEntropy_empty_eq_zero : subshiftEntropy (∅ : Set (List Bool)) = 0 := by
  unfold subshiftEntropy
  have hset : { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      r = Real.log (wordCount (∅ : Set (List Bool)) n : ℝ) / (n : ℝ) } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, -, rfl⟩
      have hwc : wordCount (∅ : Set (List Bool)) n = 0 := by unfold wordCount; simp
      rw [hwc]; simp
    · rintro rfl
      refine ⟨1, le_refl 1, ?_⟩
      have hwc : wordCount (∅ : Set (List Bool)) 1 = 0 := by unfold wordCount; simp
      rw [hwc]; simp
  rw [hset, csInf_singleton]

theorem not_subshiftEntropy_empty_pos : ¬ 0 < subshiftEntropy (∅ : Set (List Bool)) := by
  rw [subshiftEntropy_empty_eq_zero]; norm_num

/-! ### `minGluingLang` affirmative & negative tests -/

theorem minGluingLang_one_mem_101 : [true, false, true] ∈ minGluingLang 1 := by
  intro i j hi hj hij hti htj
  simp at hi hj
  interval_cases i <;> interval_cases j <;> simp_all

theorem minGluingLang_one_not_mem_11 : [true, true] ∉ minGluingLang 1 := by
  intro h
  have hgap := h 0 1 (by decide) (by decide) (by decide) rfl rfl
  omega

theorem minGluingLang_two_not_mem_101 : [true, false, true] ∉ minGluingLang 2 := by
  intro h
  have hgap := h 0 2 (by decide) (by decide) (by decide) rfl rfl
  omega

/-! ### `sftAvoid00And111` affirmative & negative tests -/

theorem sftAvoid00And111_mem_1011 : [true, false, true, true] ∈ sftAvoid00And111 := by
  unfold sftAvoid00And111
  simp only [Set.mem_ofPred_eq]
  decide

theorem sftAvoid00And111_not_mem_00 : [false, false] ∉ sftAvoid00And111 := by
  unfold sftAvoid00And111
  simp only [Set.mem_ofPred_eq]
  decide

theorem sftAvoid00And111_not_mem_111 : [true, true, true] ∉ sftAvoid00And111 := by
  unfold sftAvoid00And111
  simp only [Set.mem_ofPred_eq]
  decide

end BlockGluingMinEntropy.Sanity

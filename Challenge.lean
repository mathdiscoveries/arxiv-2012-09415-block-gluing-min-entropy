/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib

/-!
# Palomar Challenge: Disproof of Puzynina–Sablik Conjecture 1 (arXiv:2012.09415v1)

Definitions verbatim as in `BlockGluingMinEntropy/Defs.lean`; five compared theorems matched by
`Solution.lean` via `comparator.json`.

Source: S. Puzynina and M. Sablik, *On entropies of block-gluing subshifts*,
arXiv:2012.09415v1 (18 Dec 2020), Section 2 and Conjecture 1.
-/

@[expose] public section

namespace BlockGluingMinEntropy

/-- A set of finite binary words is the language of a nonempty one-dimensional binary subshift
iff it contains the empty word, is closed under taking factors (subwords), and every word can
be extended by one letter on both the left and the right. -/
def IsSubshiftLanguage (L : Set (List Bool)) : Prop :=
  [] ∈ L ∧
  (∀ u v w : List Bool, u ++ v ++ w ∈ L → v ∈ L) ∧
  (∀ u ∈ L, (∃ a : Bool, a :: u ∈ L) ∧ (∃ b : Bool, u ++ [b] ∈ L))

/-- A subshift language `L` is `c`-block gluing if any two words `u, v ∈ L` can be concatenated
with a filler word `w` of every length `n ≥ c`. -/
def IsBlockGluing (c : ℕ) (L : Set (List Bool)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, ∀ n : ℕ, c ≤ n → ∃ w : List Bool, w.length = n ∧ u ++ w ++ v ∈ L

/-- The number `|L(n)|` of binary words of length `n` in `L`. -/
noncomputable def wordCount (L : Set (List Bool)) (n : ℕ) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun w : Fin n → Bool => List.ofFn w ∈ L)).card

/-- The topological entropy `h(L) = inf_{n ≥ 1} (log |L(n)|) / n`. -/
noncomputable def subshiftEntropy (L : Set (List Bool)) : ℝ :=
  sInf { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = Real.log (wordCount L n : ℝ) / (n : ℝ) }

/-- The language of `X_c = SFT(11, 101, ..., 10^(c-1)1)`: binary words in which any two
occurrences of `true` (`1`) have index difference strictly greater than `c`. -/
def minGluingLang (c : ℕ) : Set (List Bool) :=
  { w : List Bool |
    ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      i < j → w[i] = true → w[j] = true → c < j - i }

/-- The counterexample subshift language `SFT(00, 111)`: binary words avoiding both `00`
(`[false, false]`) and `111` (`[true, true, true]`). -/
def sftAvoid00And111 : Set (List Bool) :=
  { w : List Bool | ¬ [false, false] <:+: w ∧ ¬ [true, true, true] <:+: w }

/-- Conjecture 1 of Puzynina and Sablik (arXiv:2012.09415v1) is false: not every `c ≥ 1`
and binary `c`-block-gluing subshift language `L` of positive topological entropy satisfies
`h(X_c) ≤ h(L)`. -/
theorem not_min_positive_entropy_block_gluing :
    ¬ (∀ (c : ℕ), 1 ≤ c → ∀ (L : Set (List Bool)),
      IsSubshiftLanguage L → IsBlockGluing c L → 0 < subshiftEntropy L →
      subshiftEntropy (minGluingLang c) ≤ subshiftEntropy L) := by
  sorry

/-- `SFT(00, 111)` is a valid binary `3`-block-gluing subshift language. -/
theorem sftAvoid00And111_subshift_and_block_gluing :
    IsSubshiftLanguage sftAvoid00And111 ∧ IsBlockGluing 3 sftAvoid00And111 := by
  sorry

/-- `SFT(00, 111)` has strictly positive topological entropy strictly smaller than `h(X_3)`. -/
theorem sftAvoid00And111_entropy_pos_and_lt_X3 :
    0 < subshiftEntropy sftAvoid00And111 ∧
    subshiftEntropy sftAvoid00And111 < subshiftEntropy (minGluingLang 3) := by
  sorry

/-- Quantitative rational entropy separation:
`log(5/4) ≤ h(SFT(00, 111)) < log(11/8) ≤ h(X_3)`. -/
theorem sftAvoid00And111_entropy_separation :
    Real.log (5 / 4) ≤ subshiftEntropy sftAvoid00And111 ∧
    subshiftEntropy sftAvoid00And111 < Real.log (11 / 8) ∧
    Real.log (11 / 8) ≤ subshiftEntropy (minGluingLang 3) := by
  sorry

/-- Explicit length-15 word-count upper bound: `|L(15)| ≤ 114` for `L = SFT(00, 111)`. -/
theorem sftAvoid00And111_wordCount_fifteen_le :
    wordCount sftAvoid00And111 15 ≤ 114 := by
  sorry

end BlockGluingMinEntropy

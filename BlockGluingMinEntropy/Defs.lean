/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib

/-!
# Definitions for `BlockGluingMinEntropy`

Verbatim copy of the six domain definitions in `Challenge.lean`.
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

end BlockGluingMinEntropy

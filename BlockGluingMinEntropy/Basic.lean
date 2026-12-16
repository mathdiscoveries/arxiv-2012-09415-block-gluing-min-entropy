/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlockGluingMinEntropy.Defs

/-!
# Pure-Kernel Disproof of Puzynina–Sablik Conjecture 1 (arXiv:2012.09415v1)

Proves all five compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`:
1. `sftAvoid00And111_subshift_and_block_gluing`: `SFT(00, 111)` is a 3-block-gluing binary subshift.
2. `sftAvoid00And111_wordCount_fifteen_le`: `|L(15)| ≤ 114`.
3. `sftAvoid00And111_entropy_separation`: `log(5/4) ≤ h(L) < log(11/8) ≤ h(X_3)`.
4. `sftAvoid00And111_entropy_pos_and_lt_X3`: `0 < h(L) < h(X_3)`.
5. `not_min_positive_entropy_block_gluing`: Conjecture 1 of arXiv:2012.09415v1 is false.
-/

@[expose] public section

namespace BlockGluingMinEntropy

/-! ### Entropy Bookkeeping -/

private theorem log_natCast_div_nonneg (m n : ℕ) :
    0 ≤ Real.log (m : ℝ) / (n : ℝ) :=
  div_nonneg (Real.log_natCast_nonneg m) (Nat.cast_nonneg n)

private theorem entropySet_bddBelow (L : Set (List Bool)) :
    BddBelow { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      r = Real.log (wordCount L n : ℝ) / (n : ℝ) } := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, -, rfl⟩
  exact log_natCast_div_nonneg _ _

private theorem entropy_le_log_count_div (L : Set (List Bool)) (n : ℕ) (hn : 1 ≤ n) :
    subshiftEntropy L ≤ Real.log (wordCount L n : ℝ) / (n : ℝ) :=
  csInf_le (entropySet_bddBelow L) ⟨n, hn, rfl⟩

private theorem log_le_entropy_of_pow_le (L : Set (List Bool)) (ρ : ℝ) (hρ : 0 < ρ)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → ρ ^ n ≤ (wordCount L n : ℝ)) :
    Real.log ρ ≤ subshiftEntropy L := by
  apply le_csInf
  · exact ⟨_, 1, le_refl 1, rfl⟩
  · rintro r ⟨n, hn, rfl⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hnpos]
    have hpow : 0 < ρ ^ n := pow_pos hρ n
    calc Real.log ρ * n = Real.log (ρ ^ n) := by
          rw [Real.log_pow]; ring
      _ ≤ Real.log (wordCount L n : ℝ) :=
          Real.log_le_log hpow (hgrowth n hn)

/-! ### Local Structure of `sftAvoid00And111` (`SFT(00, 111)`) -/

private abbrev Lc : Set (List Bool) := sftAvoid00And111

private local instance (w : List Bool) : Decidable (w ∈ Lc) :=
  inferInstanceAs (Decidable (¬ [false, false] <:+: w ∧ ¬ [true, true, true] <:+: w))

/-- Head condition: no forbidden word is a prefix of `a :: w`. -/
private def PC (a : Bool) (w : List Bool) : Prop :=
  ¬ [false, false] <+: a :: w ∧ ¬ [true, true, true] <+: a :: w

private local instance (a : Bool) (w : List Bool) : Decidable (PC a w) :=
  inferInstanceAs (Decidable (¬ [false, false] <+: a :: w ∧ ¬ [true, true, true] <+: a :: w))

private theorem mem_cons (a : Bool) (w : List Bool) : a :: w ∈ Lc ↔ w ∈ Lc ∧ PC a w := by
  simp only [Lc, sftAvoid00And111, PC, Set.mem_ofPred_eq, List.infix_cons_iff, not_or]
  tauto

private theorem PC_take (a : Bool) (w : List Bool) : PC a w ↔ PC a (w.take 2) := by
  rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩ <;> simp [PC]

private theorem mem_of_infix {v w : List Bool} (h : v <:+: w) (hw : w ∈ Lc) : v ∈ Lc :=
  ⟨fun h' => hw.1 (h'.trans h), fun h' => hw.2 (h'.trans h)⟩

private theorem mem_reverse (w : List Bool) : w.reverse ∈ Lc ↔ w ∈ Lc := by
  have h1 := List.reverse_infix (l₁ := [false, false]) (l₂ := w)
  have h2 := List.reverse_infix (l₁ := [true, true, true]) (l₂ := w)
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at h1 h2
  simp only [Lc, sftAvoid00And111, Set.mem_ofPred_eq, h1, h2]

private theorem append_mem : ∀ x y : List Bool, x ∈ Lc → y ∈ Lc →
    x ++ y.take 2 ∈ Lc → x ++ y ∈ Lc
  | [], _, _, hy, _ => hy
  | a :: x, y, hx, hy, hxy => by
    rw [List.cons_append, mem_cons] at hxy ⊢
    rw [mem_cons] at hx
    refine ⟨append_mem x y hx.1 hy hxy.1, ?_⟩
    rw [PC_take] at hxy ⊢
    have : (x ++ y).take 2 = (x ++ y.take 2).take 2 := by
      rw [List.take_append, List.take_append, List.take_take, min_eq_left (by omega)]
    rw [this]; exact hxy.2

private theorem suffix_mem (u : List Bool) (hu : u ∈ Lc) : (u.reverse.take 2).reverse ∈ Lc :=
  (mem_reverse _).1 (by
    rw [List.reverse_reverse]
    exact mem_of_infix (List.take_prefix 2 _).isInfix ((mem_reverse u).2 hu))

private theorem append_mem' (u y : List Bool) (hu : u ∈ Lc) (hy : y ∈ Lc)
    (h : (u.reverse.take 2).reverse ++ y.take 2 ∈ Lc) : u ++ y ∈ Lc := by
  have h1 := append_mem _ y (suffix_mem u hu) hy h
  rw [← mem_reverse, List.reverse_append]
  apply append_mem _ _ ((mem_reverse y).2 hy) ((mem_reverse u).2 hu)
  rw [← mem_reverse, List.reverse_append, List.reverse_reverse]
  exact h1

private theorem Lc_lang : IsSubshiftLanguage Lc := by
  have key : ∀ u ∈ Lc, ∃ a, a :: u ∈ Lc := fun u hu =>
    ⟨!(u.headD true), (mem_cons _ _).2 ⟨hu, by
      rcases u with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩ <;> simp [PC]⟩⟩
  refine ⟨by simp [Lc, sftAvoid00And111],
    fun u v w h => mem_of_infix (List.infix_append u v w) h,
    fun u hu => ⟨key u hu, ?_⟩⟩
  obtain ⟨b, hb⟩ := key u.reverse ((mem_reverse u).2 hu)
  exact ⟨b, by rw [← mem_reverse]; simpa using hb⟩

/-! ### 3-Block Gluing of `sftAvoid00And111` -/

private def shorts : List (List Bool) :=
  [[], [false], [true], [false, false], [false, true], [true, false], [true, true]]

private def cands : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (cands n).flatMap fun w => [false :: w, true :: w]

private theorem short_mem : ∀ l : List Bool, l.length ≤ 2 → l ∈ shorts
  | [], _ => by decide
  | [a], _ => by cases a <;> decide
  | [a, b], _ => by cases a <;> cases b <;> decide
  | _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

private def Glue (p q : List Bool) (k : ℕ) : Prop :=
  ∃ w : List Bool, w.length = k + 3 ∧
    (w.take 2 = [true, false] ∨ w.take 2 = [false, true]) ∧
    p ++ w.take 2 ∈ Lc ∧ w ++ q ∈ Lc

private theorem glue_base : ∀ p ∈ shorts, ∀ q ∈ shorts, p ∈ Lc → q ∈ Lc → ∀ k ∈ [0, 1, 2],
    ∃ w ∈ cands (k + 3), w.length = k + 3 ∧
      (k = 0 ∨ w.take 2 = [true, false] ∨ w.take 2 = [false, true]) ∧
      p ++ w.take 2 ∈ Lc ∧ w ++ q ∈ Lc := by
  decide

private theorem glue_step (p q : List Bool) (k : ℕ) (h : Glue p q k) : Glue p q (k + 2) := by
  obtain ⟨w, hl, h2, hp, hq⟩ := h
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp at h2
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨true :: false :: true :: false :: w, by simp at hl ⊢; omega,
      Or.inl rfl, hp, ?_⟩
    have hq' : true :: false :: (w ++ q) ∈ Lc := hq
    show true :: false :: true :: false :: (w ++ q) ∈ Lc
    exact (mem_cons _ _).2 ⟨(mem_cons _ _).2 ⟨hq', by simp [PC]⟩, by simp [PC]⟩
  · refine ⟨false :: true :: false :: true :: w, by simp at hl ⊢; omega,
      Or.inr rfl, hp, ?_⟩
    have hq' : false :: true :: (w ++ q) ∈ Lc := hq
    show false :: true :: false :: true :: (w ++ q) ∈ Lc
    exact (mem_cons _ _).2 ⟨(mem_cons _ _).2 ⟨hq', by simp [PC]⟩, by simp [PC]⟩

private theorem glue_all (p q : List Bool) (hp : p ∈ shorts) (hq : q ∈ shorts)
    (hpL : p ∈ Lc) (hqL : q ∈ Lc) (k : ℕ) : Glue p q (k + 1) := by
  have base := glue_base p hp q hq hpL hqL
  have hb : ∀ k ∈ [1, 2], Glue p q k := fun k hk => by
    obtain ⟨w, -, hl, h2 | h2, h⟩ := base k (by simp at hk ⊢; omega)
    · simp at hk; omega
    · exact ⟨w, hl, h2, h⟩
  have : ∀ k, Glue p q (k + 1) ∧ Glue p q (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨hb 1 (by simp), hb 2 (by simp)⟩
    | succ k ih => exact ⟨ih.2, glue_step p q _ ih.1⟩
  exact (this k).1

private theorem Lc_glue : IsBlockGluing 3 Lc := by
  intro u hu v hv n hn
  have hpL := suffix_mem u hu
  have hqL : v.take 2 ∈ Lc := mem_of_infix (List.take_prefix 2 v).isInfix hv
  have hps := short_mem (u.reverse.take 2).reverse (by simp only [List.length_reverse, List.length_take]; omega)
  have hqs := short_mem (v.take 2) (by simp only [List.length_take]; omega)
  obtain ⟨w, hl, hp, hq⟩ : ∃ w : List Bool, w.length = n ∧
      (u.reverse.take 2).reverse ++ w.take 2 ∈ Lc ∧ w ++ v.take 2 ∈ Lc := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · obtain ⟨w, -, hl, -, h⟩ := glue_base _ hps _ hqs hpL hqL 0 (by simp)
      exact ⟨w, hl, h⟩
    · obtain ⟨w, hl, -, h⟩ := glue_all _ _ hps hqs hpL hqL (n - 4)
      exact ⟨w, by omega, h⟩
  refine ⟨w, hl, ?_⟩
  have hwv : w ++ v ∈ Lc :=
    append_mem w v (mem_of_infix (List.prefix_append w _).isInfix hq) hv hq
  rw [List.append_assoc]
  apply append_mem' u (w ++ v) hu hwv
  rwa [List.take_append_of_le_length (by omega)]

/-! ### Word-Count Certificates and Growth Bounds -/

private def toFn (n : ℕ) (w : List Bool) : Fin n → Bool := fun i => w.getD i false

private theorem ofFn_toFn (n : ℕ) (w : List Bool) (h : w.length = n) :
    List.ofFn (toFn n w) = w := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [toFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

open Classical in
private theorem count_le (L : Set (List Bool)) (n : ℕ) (S : List (List Bool))
    (hS : ∀ w : List Bool, w.length = n → w ∈ L → w ∈ S) :
    wordCount L n ≤ S.length := by
  unfold wordCount
  refine le_trans (Finset.card_le_card_of_injOn (fun f => List.ofFn f) ?_ ?_)
    (List.toFinset_card_le S)
  · intro f hf
    have hf' := (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).2
    exact Finset.mem_coe.2 (List.mem_toFinset.2 (hS _ (by simp) hf'))
  · intro f _ g _ h
    exact List.ofFn_injective h

open Classical in
private theorem count_ge (L : Set (List Bool)) (n : ℕ) (S : List (List Bool)) (hnd : S.Nodup)
    (hS : ∀ w ∈ S, w.length = n ∧ w ∈ L) : S.length ≤ wordCount L n := by
  unfold wordCount
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn (toFn n) ?_ ?_
  · intro w hw
    have hw' := hS w (List.mem_toFinset.1 (Finset.mem_coe.1 hw))
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [ofFn_toFn n w hw'.1]; exact hw'.2
  · intro w hw w' hw' h
    have e := congrArg List.ofFn h
    rwa [ofFn_toFn n w (hS w (List.mem_toFinset.1 (Finset.mem_coe.1 hw))).1,
      ofFn_toFn n w' (hS w' (List.mem_toFinset.1 (Finset.mem_coe.1 hw'))).1] at e

private def gen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (gen n).flatMap fun w =>
      ([false, true].filter fun a => decide (PC a w)).map (· :: w)

private theorem gen_complete : ∀ n (w : List Bool), w.length = n → w ∈ Lc → w ∈ gen n
  | 0, [], _, _ => by simp [gen]
  | n + 1, a :: w, hl, hw => by
    obtain ⟨hw1, hw2⟩ := (mem_cons a w).1 hw
    simp only [gen, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨w, gen_complete n w (by simpa using hl) hw1, a,
      ⟨by cases a <;> simp, hw2⟩, rfl⟩

private theorem consF (x : List Bool) (hx : x ∈ Lc) (hh : x.headD true = true) :
    false :: x ∈ Lc :=
  (mem_cons _ _).2 ⟨hx, by rcases x with _ | ⟨_ | _, x⟩ <;> simp_all [PC]⟩

private def famB : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[true]]
  | 2 => [[true, false], [true, true]]
  | n + 3 => (famB (n + 1)).map (fun w => true :: false :: w) ++
      (famB n).map (fun w => true :: true :: false :: w)

private theorem famB_spec : ∀ n, (famB n).Nodup ∧
    ∀ w ∈ famB n, w.length = n ∧ w ∈ Lc ∧ w.headD true = true
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    obtain ⟨h1n, h1⟩ := famB_spec (n + 1)
    obtain ⟨h0n, h0⟩ := famB_spec n
    refine ⟨?_, ?_⟩
    · rw [famB, List.nodup_append]
      refine ⟨h1n.map (fun a b h => by simpa using h),
        h0n.map (fun a b h => by simpa using h), ?_⟩
      intro a ha b hb hab
      rw [List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha; obtain ⟨y, -, rfl⟩ := hb
      simp at hab
    · intro w hw
      rw [famB, List.mem_append, List.mem_map, List.mem_map] at hw
      rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨hl, hL, hh⟩ := h1 x hx
        exact ⟨by simp [hl], (mem_cons _ _).2 ⟨consF x hL hh, by simp [PC]⟩, rfl⟩
      · obtain ⟨hl, hL, hh⟩ := h0 x hx
        exact ⟨by simp [hl], (mem_cons _ _).2 ⟨(mem_cons _ _).2
          ⟨consF x hL hh, by simp [PC]⟩, by simp [PC]⟩, rfl⟩

private theorem famB_rec (n : ℕ) :
    (famB (n + 3)).length = (famB (n + 1)).length + (famB n).length := by
  simp [famB]

private theorem Lc_lower (n : ℕ) (hn : 1 ≤ n) : (5 / 4 : ℝ) ^ n ≤ wordCount Lc n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set d : ℕ → ℕ := fun m => (famB (m + 1)).length + (famB m).length with hd
  have hcnt : d m ≤ wordCount Lc (m + 1) := by
    show (famB (m + 1)).length + (famB m).length ≤ _
    rw [← List.length_map (as := famB m) (f := fun w => false :: w), ← List.length_append]
    obtain ⟨h1n, h1⟩ := famB_spec (m + 1)
    obtain ⟨h0n, h0⟩ := famB_spec m
    apply count_ge _ _ _
    · rw [List.nodup_append]
      refine ⟨h1n, h0n.map (fun a b h => by simpa using h), ?_⟩
      intro a ha b hb hab
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      have := (h1 a ha).2.2
      rw [hab] at this; simp at this
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact ⟨(h1 w hw).1, (h1 w hw).2.1⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
        obtain ⟨hl, hL, hh⟩ := h0 x hx
        exact ⟨by simp [hl], consF x hL hh⟩
  have hrec : ∀ m, d (m + 3) = d (m + 1) + d m := fun m => by
    simp only [hd, famB_rec]
  have key : ∀ m, (5 / 4 : ℝ) ^ (m + 1) ≤ d m ∧ (5 / 4 : ℝ) ^ (m + 2) ≤ d (m + 1) ∧
      (5 / 4 : ℝ) ^ (m + 3) ≤ d (m + 2) := by
    intro m
    induction m with
    | zero => norm_num [hd, famB]
    | succ m ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [hrec m, Nat.cast_add]
      have hp : (0 : ℝ) ≤ (5 / 4) ^ (m + 1) := by positivity
      calc (5 / 4 : ℝ) ^ (m + 1 + 3) = (5 / 4) ^ (m + 1) * (5 / 4) ^ 3 := by ring
        _ ≤ (5 / 4) ^ (m + 1) * (5 / 4 + 1) :=
          mul_le_mul_of_nonneg_left (by norm_num) hp
        _ = (5 / 4) ^ (m + 2) + (5 / 4) ^ (m + 1) := by ring
        _ ≤ _ := add_le_add ih.2.1 ih.1
  exact le_trans (key m).1 (by exact_mod_cast hcnt)

private theorem M_nil : ([] : List Bool) ∈ minGluingLang 3 := by
  intro i j hi; simp at hi

private theorem M_consF (w : List Bool) (h : w ∈ minGluingLang 3) :
    false :: w ∈ minGluingLang 3 := by
  intro i j hi hj hij hti htj
  cases i with
  | zero => simp at hti
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons] at hi hj
      simp only [List.getElem_cons_succ] at hti htj
      have := h i j (by omega) (by omega) (by omega) hti htj
      omega

private theorem M_consT (w : List Bool) (h : w ∈ minGluingLang 3)
    (h3 : ∀ k (hk : k < w.length), k < 3 → w[k] = false) :
    true :: w ∈ minGluingLang 3 := by
  intro i j hi hj hij hti htj
  cases j with
  | zero => omega
  | succ j =>
    simp only [List.length_cons] at hi hj
    simp only [List.getElem_cons_succ] at htj
    cases i with
    | zero =>
      by_contra hc
      have h' := h3 j (by omega) (by omega)
      simp [h'] at htj
    | succ i =>
      simp only [List.getElem_cons_succ] at hti
      have := h i j (by omega) (by omega) (by omega) hti htj
      omega

private def famA : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false], [true]]
  | 2 => [[false, false], [false, true], [true, false]]
  | 3 => [[false, false, false], [false, false, true], [false, true, false],
      [true, false, false]]
  | n + 4 => (famA (n + 3)).map (false :: ·) ++
      (famA n).map (fun w => true :: false :: false :: false :: w)

private theorem famA_spec : ∀ n, (famA n).Nodup ∧
    ∀ w ∈ famA n, w.length = n ∧ w ∈ minGluingLang 3
  | 0 => ⟨by decide, by intro w hw; simp [famA] at hw; subst hw; exact ⟨rfl, M_nil⟩⟩
  | 1 => ⟨by decide, by
      intro w hw; simp [famA] at hw
      rcases hw with rfl | rfl <;>
        exact ⟨rfl, by repeat' (first | exact M_nil | apply M_consF | apply M_consT | decide)⟩⟩
  | 2 => ⟨by decide, by
      intro w hw; simp [famA] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact ⟨rfl, by repeat' (first | exact M_nil | apply M_consF | apply M_consT | decide)⟩⟩
  | 3 => ⟨by decide, by
      intro w hw; simp [famA] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by repeat' (first | exact M_nil | apply M_consF | apply M_consT | decide)⟩⟩
  | n + 4 => by
    obtain ⟨h1n, h1⟩ := famA_spec (n + 3)
    obtain ⟨h0n, h0⟩ := famA_spec n
    refine ⟨?_, ?_⟩
    · rw [famA, List.nodup_append]
      refine ⟨h1n.map (fun a b h => by simpa using h),
        h0n.map (fun a b h => by simpa using h), ?_⟩
      intro a ha b hb hab
      rw [List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha; obtain ⟨y, -, rfl⟩ := hb
      simp at hab
    · intro w hw
      rw [famA, List.mem_append, List.mem_map, List.mem_map] at hw
      rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨by simp [(h1 x hx).1], M_consF x (h1 x hx).2⟩
      · refine ⟨by simp [(h0 x hx).1], M_consT _ (M_consF _ (M_consF _ (M_consF _
          (h0 x hx).2))) ?_⟩
        intro k hk hk3
        interval_cases k <;> rfl

private theorem M_lower (n : ℕ) (_ : 1 ≤ n) :
    (11 / 8 : ℝ) ^ n ≤ wordCount (minGluingLang 3) n := by
  set a : ℕ → ℕ := fun m => (famA m).length with ha
  have hcnt : ∀ m, a m ≤ wordCount (minGluingLang 3) m := fun m =>
    count_ge _ _ _ (famA_spec m).1 (famA_spec m).2
  have hrec : ∀ m, a (m + 4) = a (m + 3) + a m := fun m => by simp [ha, famA]
  have key : ∀ m, (11 / 8 : ℝ) ^ m ≤ a m ∧ (11 / 8 : ℝ) ^ (m + 1) ≤ a (m + 1) ∧
      (11 / 8 : ℝ) ^ (m + 2) ≤ a (m + 2) ∧ (11 / 8 : ℝ) ^ (m + 3) ≤ a (m + 3) := by
    intro m
    induction m with
    | zero => norm_num [ha, famA]
    | succ m ih =>
      refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2, ?_⟩
      rw [hrec m, Nat.cast_add]
      have hp : (0 : ℝ) ≤ (11 / 8) ^ m := by positivity
      calc (11 / 8 : ℝ) ^ (m + 1 + 3) = (11 / 8) ^ m * (11 / 8) ^ 4 := by ring
        _ ≤ (11 / 8) ^ m * ((11 / 8) ^ 3 + 1) :=
          mul_le_mul_of_nonneg_left (by norm_num) hp
        _ = (11 / 8) ^ (m + 3) + (11 / 8) ^ m := by ring
        _ ≤ _ := add_le_add ih.2.2.2 ih.1
  exact le_trans (key n).1 (by exact_mod_cast hcnt n)

/-! ### Five Compared Theorems -/

/-- Explicit length-15 word-count upper bound: `|L(15)| ≤ 114` for `L = SFT(00, 111)`. -/
theorem sftAvoid00And111_wordCount_fifteen_le :
    wordCount sftAvoid00And111 15 ≤ 114 :=
  le_trans (count_le Lc 15 (gen 15) (gen_complete 15)) (by decide +kernel)

/-- `SFT(00, 111)` is a valid binary `3`-block-gluing subshift language. -/
theorem sftAvoid00And111_subshift_and_block_gluing :
    IsSubshiftLanguage sftAvoid00And111 ∧ IsBlockGluing 3 sftAvoid00And111 :=
  ⟨Lc_lang, Lc_glue⟩

/-- Quantitative rational entropy separation:
`log(5/4) ≤ h(SFT(00, 111)) < log(11/8) ≤ h(X_3)`. -/
theorem sftAvoid00And111_entropy_separation :
    Real.log (5 / 4) ≤ subshiftEntropy sftAvoid00And111 ∧
    subshiftEntropy sftAvoid00And111 < Real.log (11 / 8) ∧
    Real.log (11 / 8) ≤ subshiftEntropy (minGluingLang 3) := by
  have hLpos : Real.log (5 / 4) ≤ subshiftEntropy Lc :=
    log_le_entropy_of_pow_le Lc (5 / 4) (by norm_num) Lc_lower
  have hM : Real.log (11 / 8) ≤ subshiftEntropy (minGluingLang 3) :=
    log_le_entropy_of_pow_le _ (11 / 8) (by norm_num) M_lower
  have hup : subshiftEntropy Lc ≤ Real.log (wordCount Lc 15) / 15 := by
    simpa using entropy_le_log_count_div Lc 15 (by norm_num)
  have hcnt : (wordCount Lc 15 : ℝ) ≤ 114 := by
    exact_mod_cast sftAvoid00And111_wordCount_fifteen_le
  have hcpos : (0 : ℝ) < wordCount Lc 15 :=
    lt_of_lt_of_le (by positivity) (Lc_lower 15 (by norm_num))
  have h1 : Real.log (wordCount Lc 15) ≤ Real.log 114 := Real.log_le_log hcpos hcnt
  have h2 : Real.log 114 < 15 * Real.log (11 / 8) := by
    have e : Real.log ((11 / 8 : ℝ) ^ 15) = 15 * Real.log (11 / 8) := by
      rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log (wordCount Lc 15) / 15 < Real.log (11 / 8) := by
    rw [div_lt_iff₀ (by norm_num)]; linarith
  exact ⟨hLpos, lt_of_le_of_lt hup h4, hM⟩

/-- `SFT(00, 111)` has strictly positive topological entropy strictly smaller than `h(X_3)`. -/
theorem sftAvoid00And111_entropy_pos_and_lt_X3 :
    0 < subshiftEntropy sftAvoid00And111 ∧
    subshiftEntropy sftAvoid00And111 < subshiftEntropy (minGluingLang 3) := by
  obtain ⟨hlow, hlt, hM⟩ := sftAvoid00And111_entropy_separation
  exact ⟨lt_of_lt_of_le (Real.log_pos (by norm_num)) hlow, lt_of_lt_of_le hlt hM⟩

/-- Conjecture 1 of Puzynina and Sablik (arXiv:2012.09415v1) is false: not every `c ≥ 1`
and binary `c`-block-gluing subshift language `L` of positive topological entropy satisfies
`h(X_c) ≤ h(L)`. -/
theorem not_min_positive_entropy_block_gluing :
    ¬ (∀ (c : ℕ), 1 ≤ c → ∀ (L : Set (List Bool)),
      IsSubshiftLanguage L → IsBlockGluing c L → 0 < subshiftEntropy L →
      subshiftEntropy (minGluingLang c) ≤ subshiftEntropy L) := by
  intro H
  obtain ⟨hlang, hglue⟩ := sftAvoid00And111_subshift_and_block_gluing
  obtain ⟨hpos, hlt⟩ := sftAvoid00And111_entropy_pos_and_lt_X3
  have hge := H 3 (by norm_num) sftAvoid00And111 hlang hglue hpos
  linarith

end BlockGluingMinEntropy

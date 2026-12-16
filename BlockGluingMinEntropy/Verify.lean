/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BlockGluingMinEntropy

/-!
# Axiom Verification (`BlockGluingMinEntropy.Verify`)

Audits all five theorems compared in `comparator.json` via `#print axioms`.
-/

#print axioms BlockGluingMinEntropy.not_min_positive_entropy_block_gluing
#print axioms BlockGluingMinEntropy.sftAvoid00And111_subshift_and_block_gluing
#print axioms BlockGluingMinEntropy.sftAvoid00And111_entropy_pos_and_lt_X3
#print axioms BlockGluingMinEntropy.sftAvoid00And111_entropy_separation
#print axioms BlockGluingMinEntropy.sftAvoid00And111_wordCount_fifteen_le

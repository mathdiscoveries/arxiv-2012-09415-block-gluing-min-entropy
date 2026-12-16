# Disproof of Conjecture 1 of arXiv:2012.09415v1 (`BlockGluingMinEntropy`)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization refuting Conjecture 1 of
S. Puzynina and M. Sablik, *On entropies of block-gluing subshifts*,
[arXiv:2012.09415v1](https://arxiv.org/abs/2012.09415v1) (2020): "The minimal positive entropy
of binary $c$-block gluing subshifts is given by
$X_c = \mathrm{SFT}(11, 101, \dots, 10^{c-1}1)$."

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions

A one-dimensional binary subshift $X \subseteq \{0, 1\}^{\mathbb{Z}}$ is represented by its
language $L \subseteq \{0, 1\}^*$ (`IsSubshiftLanguage`: contains `[]`, factor-closed, left- and
right-extendable). It is **$c$-block gluing** (`IsBlockGluing`) if for all $u, v \in L$ and every
$n \ge c$, there exists $w$ of length $n$ with $uwv \in L$. Its **topological entropy**
(`subshiftEntropy`) is $h(L) = \inf_{n \ge 1} \frac{\log |L(n)|}{n}$, where $|L(n)|$ is the number
of length-$n$ words in $L$ (`wordCount`). The conjectured minimizer is
$X_c = \mathrm{SFT}(11, 101, \dots, 10^{c-1}1)$ (`minGluingLang c`).

Requiring `[]` (the empty word) makes `IsSubshiftLanguage` stronger than the source definition,
which also admits the empty shift: the Lean predicate describes nonempty shifts only. This leaves
the $c = 3$ headline unchanged, because the empty shift carries no positive entropy and so is
never a competitor in Conjecture 1, and the witness $\mathrm{SFT}(00, 111)$ is nonempty.

The counterexample at $c = 3$ is `sftAvoid00And111`, the binary subshift of finite type
$\mathrm{SFT}(00, 111)$ forbidding `00` (`[false, false]`) and `111` (`[true, true, true]`)
(equivalently, bi-infinite concatenations of `10` and `110`).

## Results (5 of 5 Compared Theorems)

1. **`BlockGluingMinEntropy.not_min_positive_entropy_block_gluing`:** Conjecture 1 of
   arXiv:2012.09415v1 is false: not every $c \ge 1$ and binary $c$-block-gluing subshift language
   of positive entropy has $h(X_c) \le h(L)$.
2. **`BlockGluingMinEntropy.sftAvoid00And111_subshift_and_block_gluing`:**
   $\mathrm{SFT}(00, 111)$ is a valid binary $3$-block-gluing subshift language.
3. **`BlockGluingMinEntropy.sftAvoid00And111_entropy_pos_and_lt_X3`:**
   $0 < h(\mathrm{SFT}(00, 111)) < h(X_3)$.
4. **`BlockGluingMinEntropy.sftAvoid00And111_entropy_separation`:**
   $\log(5/4) \le h(\mathrm{SFT}(00, 111)) < \log(11/8) \le h(X_3)$.
5. **`BlockGluingMinEntropy.sftAvoid00And111_wordCount_fifteen_le`:**
   $|\mathrm{SFT}(00, 111)(15)| \le 114$.

**Proof idea.** Locality of forbidden factors reduces $3$-block gluing of $\mathrm{SFT}(00, 111)$
to gluing all valid length-$\le 2$ prefixes and suffixes with base filler lengths $3, 4, 5$
(`glue_base`, verified in the kernel) plus alternating `10`/`01` step-2 padding (`glue_step`).
Recursive word families (`famB` with $a_{n+3} = a_{n+1} + a_n$ and `famA` with
$b_{n+4} = b_{n+3} + b_n$) establish $(5/4)^n \le |\mathrm{SFT}(00, 111)(n)|$ and
$(11/8)^n \le |X_3(n)|$ for all $n \ge 1$, giving $\log(5/4) \le h(\mathrm{SFT}(00, 111))$ and
$\log(11/8) \le h(X_3)$. Complete prefix enumeration at length 15 (`gen 15`, `decide +kernel`)
proves $|\mathrm{SFT}(00, 111)(15)| \le 114 < (11/8)^{15}$, whence
$h(\mathrm{SFT}(00, 111)) \le \frac{\log 114}{15} < \log(11/8) \le h(X_3)$
(`BlockGluingMinEntropy/Basic.lean`).

All 5 compared theorems are proved with `0 sorry` outside `Challenge.lean`, `0 native_decide`,
and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Remarks Not Formalized Here

- Numerically (outside Lean), the Perron root of $\mathrm{SFT}(00, 111)$ is the plastic number
  $\rho \approx 1.324718$ ($\rho^3 = \rho + 1$), giving $h(\mathrm{SFT}(00, 111)) = \log \rho = h(X_4)$
  identically via $x^5 - x^4 - 1 = (x^2 - x + 1)(x^3 - x - 1)$, strictly below
  $h(X_3) = \log \lambda_3 \approx 0.322285$ ($\lambda_3 \approx 1.380278$).
- Whether $\mathrm{SFT}(00, 111)$ achieves the true minimum positive entropy among all binary
  $3$-block-gluing subshifts is not established here.

## Prior Work

- **S. Puzynina and M. Sablik**, *On entropies of block-gluing subshifts*,
  arXiv:2012.09415v1 (2020) (`https://arxiv.org/abs/2012.09415v1`): proves $X_c$ achieves the
  minimal positive entropy for $c = 1, 2$ and poses Conjecture 1 for general $c \ge 1$, which
  this package refutes at $c = 3$.

The background references below provide broader context on block-gluing subshifts and
run-length-limited constrained coding cited in the companion preprint. Each entry states which
parts of it were consulted. None is used in the proof of the entropy comparison.

- **M. Boyle, R. Pavlov, and M. Schraudner**, *Multidimensional sofic shifts without separation
  and their factors*, *Trans. Amer. Math. Soc.* **362** (2010), 4617–4653,
  doi:10.1090/S0002-9947-10-05003-8, Zbl 1207.37011: introduces the block-gluing mixing property
  for multidimensional subshifts (zbMATH review and abstract only).
- **R. Pavlov and M. Schraudner**, *Entropies realizable by block gluing $\mathbb{Z}^d$ shifts
  of finite type*, *J. Anal. Math.* **126** (2015), 113–174, doi:10.1007/s11854-015-0014-4:
  studies realizable entropies for $\mathbb{Z}^d$ block-gluing SFTs (abstract and metadata only;
  no open full text was found in the searches logged).
- **R. Briceño, K. McGoff, and R. Pavlov**, *Factoring onto $\mathbb{Z}^d$ subshifts with the
  finite extension property*, arXiv:1611.03570v4 (2018) (`https://arxiv.org/abs/1611.03570v4`):
  studies factor maps from block-gluing subshifts onto finite-extension-property SFTs
  (arXiv v4 introduction and main results read directly).
- **S. Gangloff and B. Hellouin de Menibus**, *Effect of quantified irreducibility on the
  computability of subshift entropy*, *Discrete Contin. Dyn. Syst.* **39** (2019), no. 4,
  1975–2000, doi:10.3934/dcds.2019083, Zbl 1408.37028 (arXiv:1602.06166v3): proves uniform
  computability of entropy for one-dimensional $c$-block-gluing decidable subshifts (Theorem 3.5
  and Remark 8; arXiv v3 Sections 1 and 3 read directly).
- **S. Gangloff and M. Sablik**, *Quantified block gluing for multidimensional subshifts of
  finite type: aperiodicity and entropy*, arXiv:1706.01627v3 (2018), *J. Anal. Math.* (2021),
  doi:10.1007/s11854-021-0172-5, Zbl 1494.37009: introduces block gluing with a gap function
  for $\mathbb{Z}^2$ subshifts of finite type, proves dense periodic points and computable entropy
  for gap functions satisfying $f(n) = o(\log n)$ and $f \le \mathrm{id}$ (Propositions 23 and 40), constructs an aperiodic linearly block gluing
  $\mathbb{Z}^2$-SFT (Theorem 26), and shows that the entropies of linearly block gluing
  $\mathbb{Z}^2$-SFTs are exactly the non-negative $\Pi_1$-computable numbers (Theorem 41). It does
  not treat one-dimensional binary $c$-block-gluing subshifts or their minimal positive entropy
  (arXiv v3 text consulted: abstract, introduction, Sections 5 and 6).
- **G. Sabato and M. Molkaraie**, *Generalized belief propagation for the noiseless capacity and
  information rates of run-length limited constraints*, arXiv:1101.3214v2 (2011)
  (`https://arxiv.org/abs/1101.3214v2`): states the definition and Shannon capacity of binary
  one-dimensional $(d,k)$ run-length-limited constraints (arXiv v2 Section I read directly).

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all 6 domain definitions
  and all 5 compared theorems (5 intentional `sorry` placeholders per the Palomar Comparator
  interface).
- `Solution.lean`: re-exports the 5 proved theorems from `BlockGluingMinEntropy`.
- `comparator.json`: Comparator manifest listing all 5 theorems and the standard permitted axioms.
- `BlockGluingMinEntropy.lean`: library root importing `Defs` and `Basic`.
- `BlockGluingMinEntropy/Defs.lean`: verbatim copies of the 6 definitions in `Challenge.lean`.
- `BlockGluingMinEntropy/Basic.lean`: pure-kernel proofs of all 5 compared theorems.
- `BlockGluingMinEntropy/Sanity.lean`: affirmative and negative tests for all 6 domain
  definitions, including `minGluingLang_valid` and small forbidden-word checks.
- `BlockGluingMinEntropy/Verify.lean`: `#print axioms` audit for all 5 compared theorems.
- `formalization.yaml`, `CITATION.cff`, `.zenodo.json`: package and archival metadata.

## Building

```bash
lake exe cache get
lake build BlockGluingMinEntropy Challenge Solution BlockGluingMinEntropy.Sanity BlockGluingMinEntropy.Verify
```

To compare `Challenge` and `Solution` with the external Palomar `comparator` binary, run
`comparator comparator.json` in this directory.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

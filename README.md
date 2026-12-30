# Reconstructing numerical semigroups from unoriented gap graphs

**Daniel Cahill** · [Preprint](https://aixiv.online/abs/2612.11771v2) · [Statement](Challenge.lean) · [Proof](Solution.lean)

An unoriented gap graph determines its numerical semigroup. Its vertices are the missing natural numbers. Two distinct gaps are joined when their absolute difference belongs to the semigroup. Any graph isomorphism forces the two semigroups to be equal.

## What the proof covers

The quantified sets contain zero, are closed under addition and have finite complement. The vertex bijection preserves and reflects adjacency. No order preservation is assumed. The result includes genus zero. The comparison covers uniqueness. The supplementary reconstruction algorithms, query bounds and recognition problems are outside its scope.

- `Gap.original` — Uniqueness for isomorphic unoriented gap graphs

## Proof outline

For each size k, consider the fewest edges induced by any k vertices. An exchange at the largest gap shows that the k smallest gaps realize this minimum. Successive differences of the minima recover the ordered gaps after adding the corresponding ranks. Graph isomorphisms preserve the minima and hence the whole gap set.

## Sources and earlier work

- [Gap Graphs of Numerical Semigroups](https://numerical-semigroups.github.io/2026/08/29/gap-graphs/). Question of 29 August 2026. Either signed difference is equivalent to the absolute-difference test on distinct gaps.
- [Earlier Lean work](https://aixiv.online/src/2612.11771v2). Port of the Lean 4.19.0 proof through Gap.original and Gap.no_counterexample. Later algorithmic sections are omitted. Finset sorting, counting and induction steps use the updated Mathlib API.

## Reproduction

Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The statement in `Challenge.lean` has deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

OpenAI GPT-6.2 Astra Ultra developed the original argument and draft. OpenAI Codex contributed to the orientation method, produced the Lean development, and assisted with the revised text and checks. OpenAI Codex (GPT-6) ported the proof to Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.

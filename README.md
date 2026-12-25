# Counting Binary 3-Abelian Classes of Prescribed Size

Jin Xu · [Preprint v2](https://doi.org/10.5281/zenodo.25622027) · [Statement index](targets.md)

Two binary words are equivalent when their counts of every nonempty contiguous factor of length at most three agree, including overlaps. The proofs count equivalence classes of length n with exactly r words. For r ≥ 2 they give a uniform estimate and the exact affine tail beginning at 4r + 6. They also establish the diagonal criterion for sufficiently large r, the least quasiperiod, the minimal recurrence and the leading coefficient of the numerator.

The 32 Binary3 source files and dependency locks are copied from the v2 reproduction archive. The formalization starts with lists of Booleans. See `B3.same_iff` and `B3.classes_eq` for the two steps from word counts to run profiles. See `B3.uniform_count`, `B3.diagonal`, `B3.formula`, `B3.threshold`, `B3.quasiperiod` and `B3.rational_relation` for the main conclusions. The generating function is treated coefficientwise. The table has a kernel proof. The separate Python experiments are outside the proof chain.

For C16 the comparison uses `B3.Recover.recover_v1`. The original encoder has auxiliary arithmetic proofs with private module names. The comparison encoder gives the same bounds by elementary inequalities. In Solution.lean the equality `encode_v1_eq` is proved by reflexivity, and the wrapper applies the original `B3.Recover.recover` directly with no conversion lemma or additional hypothesis. Every other target retains its original name.

Use Lean 4.37.1. Run `lake exe cache get` and `lake build Solution Challenge`. The solution imports the complete proof. The independent challenge imports only Mathlib. Its deliberate holes specify the 142 statements for Comparator. No proof holes occur in the solution. The workflow runs a full Palomar mechanical preflight. This repository does not assert editorial approval or registration.

Jin Xu selected the problem, set the scope, guided the writing and analysed the results. OpenAI Codex was used for literature search, mathematical derivations, Lean proofs, computational checks, drafting and verification setup. Original proof code is licensed under MIT. The paper and accompanying documentation are available under CC BY 4.0. Third-party dependencies retain their own licenses.

## Additional comparisons for v2

The first 138 entries retain the original verification order. The final four
make intermediate arguments explicit. In particular, Fold.pair_pos checks
Lemma 3.2 even when the initial product is one. The narrower Fold.pair_lt
is sufficient for recovery but does not state this whole range. The other
entries cover bitwise complement, the run profile of the opening class and
an integer bound in the diagonal argument. Their proofs are in Solution.lean.
All 32 archived Binary3 modules remain byte-identical to the preprint sources.

Version 2 includes Solution.lean and all four supplemental proofs in the reproduction archive. The Lean sources and comparator inputs are unchanged from the [earlier proof snapshot](https://github.com/XenoAmess/binary-3-abelian-palomar/tree/32be46d395df190ba278b7e75b603cb3fadd4495).

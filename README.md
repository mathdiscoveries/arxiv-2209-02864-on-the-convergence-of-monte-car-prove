# A permanent action-value error in Monte Carlo UCB for every positive exploration multiplier (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Dong, Wang and Ross conjectured that Monte Carlo UCB need not converge on every random-length
episodic Markov decision process. This package formalizes one such process.

One cyclic Markov decision process exhibits a permanent action-value error in Monte Carlo UCB. For each positive common multiplier, with stored policies, history-dependent tie rules, first-visit or every-visit updates with untried priority and no cap or a cap of at least five actions, all twenty state-action pairs are sampled infinitely often almost surely. Yet an optimal action worth at least 5/2 keeps estimate 1 from its first sample. Both actions at that state are optimal. In a deterministic two-step problem persistent pairing gives permanent error, a single departure restores both earlier values and equal limiting frequencies, and an explicit tie multiplier permits either outcome. The proof couples the return lists of two states and uses two reward scales to exclude simultaneous ties. The comparator covers 19 theorems, three main results and sixteen supporting statements. Hermite–Lindemann and Gelfond–Schneider are explicit premises where used, outside the Lean proof. No transcendence assumption is needed for infinite sampling.

The error is a failure to approach the optimal action values. The affected estimate has a limit,
and the example does not show failure of greedy control.

## Scope

`Solution.lean` proves **19 of 19** compared statements: 3 main theorems and 16 supporting results.
It has no `sorry` and no `native_decide`, and uses only the axioms `propext`, `Classical.choice`
and `Quot.sound`. The `sorry` placeholders in `Challenge.lean` are the specification for the Comparator.

Two classical theorems are explicit premises where they are used and are **not proved here**: the real
forms of Hermite–Lindemann (`HermiteLindemann`) and Gelfond–Schneider (`GelfondSchneider`).
`BARRIERS.md` lists the statements that use each one.

### Main theorems

All three hold for first-visit and every-visit updates, with no cap or a cap `M ≥ 5`, for every
initialization, every nonanticipating history-dependent tie rule, stored policies on unvisited
states and every optional repeat override.

1. `storedCyclicRun_all_pairs_diverge`: almost surely every nonterminal state-action pair is sampled
   infinitely often. This uses neither classical theorem.
2. `storedCyclicRun_ae_nonconvergence`: assuming Gelfond–Schneider, almost surely in at least one
   branch `i` there is an optimal action at `x_i` with `Q* = 1 + 3d_i/2 ≥ 5/2` whose estimate is `1`
   after every sample. Its count divided by `(b / (3d_i/2))² log N(x_i)` tends to `1`.
3. `storedCyclicRun_ae_nonconvergence_algebraic`: assuming Hermite–Lindemann, for positive algebraic
   `b` the same error and count law hold almost surely in both branches.

### Supporting results

4. `cyclic_mdp_full_properness_and_optimality`: optimal values over all history-dependent randomized
   policies, expected length at most `7`, almost sure termination, and the laws at `w`.
5. `fairCoinSeq_next_indep_prefix`: the next unused fair coin is independent of the exposed prefix.
6. `zero_action_asymptotic_count`: the logarithmic count of an action that always returns zero.
7. `pairing_persists_of_no_ties`, `paired_zero_action_mean_const` and
   `pairing_persistence_of_no_ties_full`: without score ties after initialization, the initial
   pairing of actions persists and one estimate is constant.
8. `no_tie_of_algebraic_ratio` and `no_simultaneous_branch_ties`: exclusion of score ties, assuming
   Hermite–Lindemann and Gelfond–Schneider respectively.
9. `two_step_persistent_branch`, `two_step_departure_recovery`, `two_step_algebraic_persistent`,
   `two_step_tie_both_outcomes` and `two_step_unit_full_average_vs_subsequence`: the deterministic
   two-step process, where a persistent pairing gives a permanent error and a single departure gives
   recovery.
10. `certainExit_mdp_properties` and `storedCertainExitRun_ae_full`: the acyclic variant with episodes
    of length at most `6`, with no cap or a cap `M ≥ 6`.
11. `storedSingleBranchRun_ae_full`: the variant that starts at `x₁`, with no cap or a cap `M ≥ 4`,
    for positive algebraic `b`.

## Proof guide

The stored policy keeps its choices at unvisited states. Each visited state updates its choice after the episode. Ties use the available history. The only possible repeat is at the zero-reward tail, so an allowed repeat override leaves the earlier returns unchanged. The simulator uses preassigned independent fair coins. The correspondence of its transitions to the displayed kernel is by inspection. See [the conventions](sources/target.md) and [the written argument](sources/proof.md). Section 5 gives an alternative recovery proof using a finite window. In TwoStep.lean, exists_good_of_departure proves that each earlier action eventually receives a positive return if a departure occurs. This can take additional rounds. The spacing of zero returns then yields an eventual count of at least t/200 for each action in count_ge_linear_of_good. Logarithmically many losses have vanishing weight in both lists.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the specification, the proofs it is compared
  with, and the Comparator configuration.
- `McUcbCounterexample/Defs.lean`: definitions shared by the library.
- `McUcbCounterexample/Asymptotics.lean`, `Transcendence.lean`, `Pairing.lean`, `TwoStep.lean`: counts,
  tie exclusion, the pairing argument and the two-step process.
- `McUcbCounterexample/Mdp.lean`, `PolicyOpt.lean`, `Stochastic.lean`: the cyclic process, optimality
  over all policies and the coin model.
- `McUcbCounterexample/EpisodeRun.lean`, `Variants.lean`: the learning runs and the two variants.
- `McUcbCounterexample/Verify.lean`: axiom queries for 103 public theorems.
- `McUcbCounterexample/Sanity.lean`: 128 non-vacuity witnesses and tests of the definitions.

## Prior Work and Antecedents

- Zixuan Dong, Che Wang and Keith Ross, *On the Convergence of Monte Carlo UCB for Random-Length Episodic MDPs*, [arXiv:2209.02864v2](https://arxiv.org/abs/2209.02864). States the algorithms and the conjecture.
- F. M. S. Lima, *Some transcendence results from a harmless irrationality theorem*, [arXiv:1310.7289v3](https://arxiv.org/abs/1310.7289). States the two classical theorems used as premises.
- Che Wang, Shuhan Yuan, Kai Shao and Keith Ross, *On the Convergence of the Monte Carlo Exploring Starts Algorithm for Reinforcement Learning*, [arXiv:2002.03585v2](https://arxiv.org/abs/2002.03585).
- Suei-Wen Chen, Keith Ross and Pierre Youssef, *Finite-Sample Analysis of the Monte Carlo Exploring Starts Algorithm for Reinforcement Learning*, [arXiv:2410.02994v1](https://arxiv.org/abs/2410.02994).
- Octave Oliviers and Glenn Vinnicombe, *Exploring Starts Are Not Enough: Counterexamples and a Fix for Monte Carlo Exploring Starts*, [arXiv:2606.15247v1](https://arxiv.org/abs/2606.15247).

The written proofs formalized by this package are in the companion preprint, Tyler B. Hughes, *A permanent action-value error in
Monte Carlo UCB for every positive exploration multiplier*, version 3,
[doi:10.5281/zenodo.25532505](https://doi.org/10.5281/zenodo.25532505) (Zenodo concept DOI for all versions: [doi:10.5281/zenodo.25532504](https://doi.org/10.5281/zenodo.25532504)).

## Verification

Run `lake build` at the root with the pinned toolchain. The Registry selection in comparator.json consists of 19 theorems and zero separately selected definitions. Challenge.lean holds the 19 statement stubs. The 129 definition comparisons reported in the scope note of McUcbCounterexample/fidelity.json refer to the separate local kernel check recorded in McUcbCounterexample/receipt.json, under kernel_audit.spec_comparator_definitions_checked. The model inventory lists 66 explicit declarations. Solution.lean imports the implementation through McUcbCounterexample.lean. The implementation uses zero sorry, zero native_decide and only propext, Classical.choice and Quot.sound. To inspect axiom dependencies run `lake env lean McUcbCounterexample/Verify.lean`. Its 103 queries include supporting results beyond the comparator list.

```sh
lake build McUcbCounterexample McUcbCounterexample.Sanity Solution
lake env lean McUcbCounterexample/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/arxiv-2209-02864-on-the-convergence-of-monte-car-prove

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

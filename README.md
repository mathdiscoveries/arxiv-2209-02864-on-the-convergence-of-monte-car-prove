# A permanent action-value error in Monte Carlo UCB for every positive exploration multiplier

One cyclic Markov decision process exhibits a permanent action-value error in Monte Carlo UCB. For each positive common multiplier, with stored policies, history-dependent tie rules, first-visit or every-visit updates with untried priority and no cap or a cap of at least five actions, all twenty state-action pairs are sampled infinitely often almost surely. Yet an optimal action worth at least 5/2 keeps estimate 1 from its first sample. Both actions at that state are optimal. In a deterministic two-step problem persistent pairing gives permanent error, a single departure restores both earlier values and equal limiting frequencies, and an explicit tie multiplier permits either outcome. The proof couples the return lists of two states and uses two reward scales to exclude simultaneous ties. The comparator covers 19 theorems, three main results and sixteen supporting statements. Hermite–Lindemann and Gelfond–Schneider are explicit premises where used, outside the Lean proof. No transcendence assumption is needed for infinite sampling.

[Companion paper](https://mathdiscoveries.org/results/arxiv-2209-02864-on-the-convergence-of-monte-car-prove)

## Proof guide

The two earlier actions lead to the same later decision with identical cumulative reward up to that decision. On each branch, untried priority establishes a bijection between the actions in the first two visits. Their confidence scores differ by the common reward shift until ties break the pairing. The two scales are one and the real cube root of two.

McUcbCounterexample/EpisodeRun.lean contains the three main declarations.

- `storedCyclicRun_all_pairs_diverge` proves infinite sampling.
- `storedCyclicRun_ae_nonconvergence` uses Gelfond–Schneider for an arbitrary positive multiplier.
- `storedCyclicRun_ae_nonconvergence_algebraic` uses Hermite–Lindemann for both branches at positive algebraic multipliers.

Pairing.lean handles the matched lists, Transcendence.lean excludes the ties and Asymptotics.lean gives logarithmic counts. TwoStep.lean treats recovery after a departure. Variants.lean treats certain exit and direct start. The respective minimum cutoffs are six and four actions. When an episode hits its cap the return uses zero continuation. The next episode retains the learned table and the updated policy. A permanent error concerns estimation, without a conclusion about failure of greedy control.

The stored policy keeps its choices at unvisited states. Each visited state updates its choice after the episode. Ties use the available history. The only possible repeat is at the zero-reward tail, so an allowed repeat override leaves the earlier returns unchanged. The simulator uses preassigned independent fair coins. The correspondence of its transitions to the displayed kernel is by inspection. See [the conventions](sources/target.md) and [the written argument](sources/proof.md). Section 5 gives an alternative recovery proof using a finite window. In TwoStep.lean, exists_good_of_departure proves that each earlier action eventually receives a positive return if a departure occurs. This can take additional rounds. The spacing of zero returns then yields an eventual count of at least t/200 for each action in count_ge_linear_of_good. Logarithmically many losses have vanishing weight in both lists.

A separate unpublished analysis of the same question studies bonus schedules and also uses the deterministic two-step example. The claims here concern the common square-root logarithmic bonus and the cyclic construction.

## Build and check

Run `lake build` at the root with the pinned toolchain. The Registry selection in comparator.json consists of 19 theorems and zero separately selected definitions. Challenge.lean holds the 19 statement stubs. The 116 definition comparisons reported in the scope note of McUcbCounterexample/fidelity.json refer to the separate local kernel check recorded in McUcbCounterexample/receipt.json, under kernel_audit.spec_comparator_definitions_checked. The model inventory lists 66 explicit declarations. Solution.lean imports the implementation through McUcbCounterexample.lean. The implementation uses zero sorry, zero native_decide and only propext, Classical.choice and Quot.sound. To inspect axiom dependencies run `lake env lean McUcbCounterexample/Verify.lean`. Its 103 queries include supporting results beyond the comparator list.

## Prior work

- **On the Convergence of Monte Carlo UCB for Random-Length Episodic MDPs** (https://arxiv.org/abs/2209.02864v2). Algorithms 1 and 2, Theorem 1 and the general conjecture. The action-value assertion motivates the counterexample.
- **Some transcendence results from a harmless irrationality theorem** (https://arxiv.org/abs/1310.7289v3). Lemmas 1 and 3 state the two transcendence results used as explicit premises in their real specializations.
- **On the Convergence of the Monte Carlo Exploring Starts Algorithm for Reinforcement Learning** (https://arxiv.org/abs/2002.03585v2). Related convergence question for exploring starts.
- **Finite-Sample Analysis of the Monte Carlo Exploring Starts Algorithm for Reinforcement Learning** (https://arxiv.org/abs/2410.02994v1). A finite-sample analysis for a modified exploring-starts rule.
- **Exploring Starts Are Not Enough: Counterexamples and a Fix for Monte Carlo Exploring Starts** (https://arxiv.org/abs/2606.15247v1). Failures under a different rule for exploration.

## Review and license

AI systems performed the discovery, proof drafting, Lean formalization and automated checks under human direction. No human mathematician has yet refereed the proof. Licensed under Apache-2.0.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

# Formalization status (`McUcbCounterexample`)

**Compared statements proved: 19 of 19. External premises: 2 classical theorems, stated explicitly where used.**

`Solution.lean` has no `sorry` and no `native_decide`, and uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. The `sorry` placeholders in `Challenge.lean` are the
specification for the Comparator.

## External premises

Neither classical theorem below is proved in this package. Each is a proposition without
parameters, defined in `Challenge.lean`, and is written out as a premise in the statements that need it.

| Premise | Statement | Used by |
|---|---|---|
| `HermiteLindemann` | `e^u` is transcendental for every nonzero real algebraic `u` | `no_tie_of_algebraic_ratio`, `two_step_algebraic_persistent`, `two_step_unit_full_average_vs_subsequence`, `storedCyclicRun_ae_nonconvergence_algebraic`, `storedSingleBranchRun_ae_full`, `storedCertainExitRun_ae_full` |
| `GelfondSchneider` | `A^v` is transcendental for real algebraic `A > 1` and real irrational algebraic `v` | `no_simultaneous_branch_ties`, `storedCyclicRun_ae_nonconvergence`, `storedCertainExitRun_ae_full` |

Both are stated in F. M. S. Lima, *Some transcendence results from a harmless irrationality theorem*,
[arXiv:1310.7289v3](https://arxiv.org/abs/1310.7289), Lemmas 1 and 3.

The other 11 compared statements use neither premise. They include
`storedCyclicRun_all_pairs_diverge`, the statement that every pair is sampled infinitely often.
In `storedSingleBranchRun_ae_full` and `storedCertainExitRun_ae_full` the premises
enter only the clauses on the permanent error, not the clauses on sampling.

## Outside the formal statements

The finite interval checks in the companion preprint are not part of the Lean proofs. The
identification of the formal runs with the printed Algorithms 1 and 2 of Dong, Wang and Ross
is by inspection.

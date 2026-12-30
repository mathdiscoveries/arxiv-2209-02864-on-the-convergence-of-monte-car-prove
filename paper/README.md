# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact finite checks for the MC-UCB examples. | Sections 5, 8 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| For each b > 0, either update rule (uncapped or cap M ≥ 5), every initialization, every nonanticipating history-dependent tie rule, and every optional per-occurrence repeat-pair override, assuming Gelfond–Schneider, with probability one for at least one branch i ∈ {1, 2} there is an optimal action a at x_i with Q\*(x_i, a) = 1 + 3d_i/2 ≥ 5/2, estimate permanently equal to 1 after every sample, and N(x_i, a) / ((b / (3d_i/2))^2 \* log N(x_i)) → 1. | Lean proof assuming Gelfond-Schneider theorem For each b > 0, either update rule (uncapped or cap M ≥ 5), every initialization, every nonanticipating history-dependent tie rule, and every optional per-occurrence repeat-pair override, assuming Gelfond–Schneider, with probability one for at least one branch i ∈ {1, 2} there is an optimal action a at x_i with Q\*(x_i, a) = 1 + 3d_i/2 ≥ 5/2, estimate permanently equal to 1 after every sample, and N(x_i, a) / ((b / (3d_i/2))^2 \* log N(x_i)) → 1. | none named |
| For every positive algebraic b, either update rule (uncapped or cap M ≥ 5), every initialization, every nonanticipating history-dependent tie rule, and every optional per-occurrence repeat-pair override, assuming Hermite–Lindemann, with probability one the permanent error (Q(x_i, a) = 1 vs Q\*(x_i, a) = 1 + 3d_i/2 ≥ 5/2) and logarithmic count law hold in both branches i = 1, 2. | Lean proof assuming Hermite-Lindemann theorem For every positive algebraic b, either update rule (uncapped or cap M ≥ 5), every initialization, every nonanticipating history-dependent tie rule, and every optional per-occurrence repeat-pair override, assuming Hermite–Lindemann, with probability one the permanent error (Q(x_i, a) = 1 vs Q\*(x_i, a) = 1 + 3d_i/2 ≥ 5/2) and logarithmic count law hold in both branches i = 1, 2. | none named |
| Under Hermite–Lindemann a positive algebraic ratio b / d_i excludes post-initialization score ties at y_i. | Lean proof assuming Hermite-Lindemann theorem Hermite–Lindemann and positive b,d with algebraic ratio. | none named |
| Under Gelfond–Schneider, no positive b permits post-initialization score ties at both scales, even with different counts and different coin histories. | Lean proof assuming Gelfond-Schneider theorem Gelfond–Schneider and positive b. | none named |
| For certain exit, either update rule and no cap or cap at least six, all 20 pairs are sampled infinitely often almost surely for every admissible stored policy. Gelfond–Schneider gives permanent error in at least one branch. For algebraic b, Hermite–Lindemann gives it in both. | Lean proof assuming Gelfond-Schneider and Hermite-Lindemann theorems Certain exit, no cap or cap at least six and the respective classical inputs for each failure conclusion. | none named |
| Starting directly at x_1 and omitting the other branch and s (uncapped or cap M ≥ 4), for every positive algebraic b and every admissible stored-policy implementation, with probability one all 10 reachable pairs at x_1, z_1, y_1, h_1, w are sampled infinitely often, all omitted states are never visited, and assuming Hermite–Lindemann there is an optimal action a at x_1 with Q\*(x_1, a) = 5/2, estimate permanently equal to 1 after every sample, and N(x_1, a) / ((b / (3/2))^2 \* log N(x_1)) → 1. | Lean proof assuming Hermite-Lindemann theorem Starting directly at x_1 and omitting the other branch and s (uncapped or cap M ≥ 4), for every positive algebraic b and every admissible stored-policy implementation, with probability one all 10 reachable pairs at x_1, z_1, y_1, h_1, w are sampled infinitely often, all omitted states are never visited, and assuming Hermite–Lindemann there is an optimal action a at x_1 with Q\*(x_1, a) = 5/2, estimate permanently equal to 1 after every sample, and N(x_1, a) / ((b / (3/2))^2 \* log N(x_1)) → 1. | none named |
| In the deterministic two-step problem with positive algebraic b / d, Hermite–Lindemann gives persistent pairing for every initialization. | Lean proof assuming Hermite-Lindemann theorem (c) for every positive algebraic b / d (assuming Hermite–Lindemann), in particular b = d = 1, the pairing holds forever | none named |
| In the deterministic two-step problem with b = d = 1 the full downstream average for n > 0 equals 1 minus the fraction of zero choices and tends to one. Under Hermite–Lindemann, the partner of the zero action selects an infinite subsequence of zero returns. | Lean proof assuming Hermite-Lindemann theorem (e) in the b = d = 1 specialization (proof §6), the full average over all downstream visits at y is 1 - k_n / n → 1, whereas (assuming Hermite–Lindemann) along the infinite subsequence of visits preceded by the earlier action paired with 1, every return at y is 0 (and its empirical mean at x is permanently 0). | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v6 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c2544cacf33d68dacd7c82df780c62ca7febee94cf88dc6d05b733a75ffc3dca`; of this copy: `54e841e401c14941a66d2677e91b7bb4a2183351672a43b257b15f5f930d9781`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.

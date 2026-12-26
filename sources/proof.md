# Proof

Use the notation and transition table in [the statement](target.md). All probabilities below are for a fixed positive exploration multiplier $b$ and a fixed admissible implementation. We first prove failure in the cyclic model, then classify the two-step model.

## 1. Termination, optimal values and sampling

From the start there are at most five actions before reaching $w$. At $w$ every action has probability $1/2$ of ending the episode. The number of actions there has tail probability $2^{-j}$ of exceeding $j$ for integers $j\ge0$. Thus the expected total length is at most seven from any state, and length has unbounded support from the start. Every policy reaches $w$ from the start in the uncapped process and revisits it with probability $1/2$. In particular this MDP is episodic and non-OPFF. Countably many uncapped training episodes all terminate almost surely.

The continuation value at $w$ is zero. At $h_i$ it is $d_i$. At $y_i$ action 0 has mean $\mu_i=3d_i/2$ and action 1 pays a total of zero. Either action at $x_i$ earns exactly 1 before reaching $y_i$, so both are optimal with value $1+\mu_i$. Choosing 0 at both $y_i$ is optimal with all other choices arbitrary. All nonzero rewards are collected in the first five actions. Now fix the history before an episode and the draws in it. A cutoff as specified alters no return recorded before $w$ in that episode. A repeat override can act only at $w$, where neither rewards nor the transition law depend on the action, and the rest of the episode pays zero. Both can change what is recorded at $w$, and later ties may be broken in response to that record. The proofs below use these facts one episode at a time.

At a state visited once per visiting episode with two actions and bounded returns, infinitely many visits force both counts to diverge. The first two choices cover both actions by untried priority. If one positive count stabilized, its bonus would diverge while the other's would vanish, forcing a new sample. This argument uses only the local count. At $w$ the same reasoning applies at episode boundaries if visits occur in infinitely many episodes. The final policy entry after the sweep uses the final counts, the first visit is free of any repeat override, and it contributes a sample. Counts are finite after each episode.

The start coin sends infinitely many episodes to each branch almost surely. Both $x_i$ and $y_i$ are visited once in each such episode. Their counts therefore diverge for both actions, and $z_i$ is visited infinitely often. For each branch preassign an independent sequence of fair coins to successive uses of action 0 at $y_i$. Revealing the next unused coin there realizes exactly the required transition law. By the strong law on the full coin sequence, the observed mean return for that action tends to $\mu_i$ and $h_i$ is visited infinitely often almost surely. This construction needs no independence between the number of samples and their values. Even with the shortest allowed cap, action 1 at $y_i$ leaves time for a visit to $w$. The preceding count argument now covers all remaining states, including $s$, $h_i$, $z_i$ and $w$. We work on this probability-one event.

## 2. The count of the zero-return action

At a two-action state visited once per local round, let one action always return zero and the other's sample mean $u_n$ after $n$ rounds tend to $\mu>0$. Assume both counts diverge. Write $k_n$ for the zero-action count and $L=(b/\mu)^2$. Then
$$
 k_n\sim L\log n.
$$
Indeed, for $0<\epsilon<\mu$, a zero choice at round $n+1$ for sufficiently large $n$ requires
$$
 b\sqrt{\log n/k_n}\ge u_n+b\sqrt{\log n/(n-k_n)}\ge \mu-\epsilon.
$$
Applying this at the last such choice gives $k_n\le 1+(b/(\mu-\epsilon))^2\log n$ eventually. Thus the other bonus vanishes. For large $n$ the other index is less than $\mu+2\epsilon$. Whenever $k_n<f(n)=(b/(\mu+2\epsilon))^2\log n$, the zero action must be chosen. Eventually $f(n+1)-f(n)<1/2$. A positive deficit $f(n)-k_n$ then decreases by at least $1/2$ per step until nonpositive, and thereafter never exceeds one. These bounds and $\epsilon\downarrow0$ prove the claim, including at arbitrary score ties.

## 3. Why a pair of states can keep selecting matching actions

In branch $i$ ignore episodes outside it. The two states $x_i,y_i$ have the same local clock. The first two visits try both actions at each, giving a bijection $p_i$ from earlier to later actions by their actual pairings. In each round the return at $x_i$ equals 1 plus the return at $y_i$, even on the longer path through $z_i$.

Suppose the pairing has persisted through $n\ge2$ rounds. For each $a$, the sample counts at $(x_i,a)$ and $(y_i,p_i(a))$ coincide. Their entire lists differ entrywise by 1. Thus their indices differ by 1 as well. If the scores at $y_i$ have a unique maximizer, the next two actions necessarily respect $p_i$. The policy updates are made after generation and both states have just had their full updates. Any intervening episodes in the other branch leave those entries unchanged. This proves persistence by induction whenever $y_i$ has no post-initialization ties.

In such a branch $a=p_i^{-1}(1)$ gets exactly 1 on every sample. Its error is $\mu_i$, and its count follows §2. This is selection of a particular subsequence of the downstream returns. The unconditional downstream average can be quite accurate at the same time.

## 4. One fixed example for all multipliers

We use two classical results in their real forms.

* [Hermite–Lindemann](https://people.math.harvard.edu/~siu/math113/20_gelfond_scheider_theorem_on_transcendental_numbers.pdf#page=6) gives transcendence of $e^u$ for nonzero algebraic $u$.
* [Gelfond–Schneider](https://www.cambridge.org/core/books/abs/irrational-numbers/gelfondschneider-theorem/BEB195D155B5E21FC90467893CFBEE6E) gives transcendence of $A^v$ for algebraic $A>1$ and real irrational algebraic $v$.

At $y_i$, let $m_i,k_i$ be the positive counts of actions 0 and 1 at a possible score tie, with $n_i=m_i+k_i$. The mean of action 0 is $d_i q_i$ for a rational $q_i\in[1,2]$. Equality requires
$$
 d_i q_i=b\sqrt{\log n_i}\,D_i,\qquad
 D_i=1/\sqrt{k_i}-1/\sqrt{m_i}>0.
$$
If $b$ is algebraic, this makes $\log n_i$ nonzero algebraic, impossible by Hermite–Lindemann. More generally the same exclusion works whenever $b/d_i$ is algebraic.

Suppose now that for one real $b>0$ a tie were possible in each branch, even at different times and with different coin histories. Squaring and dividing yields
$$
 \frac{\log n_2}{\log n_1}
 =2^{2/3}\left(\frac{q_2 D_1}{q_1 D_2}\right)^2.
$$
The nonzero factor multiplying $2^{2/3}$ belongs to the field obtained from the rationals by adjoining the four square roots of the counts. The degree of that field over the rationals is a power of two by the tower law (each adjunction has degree one or two). This field cannot contain $2^{2/3}$, whose polynomial $X^3-4$ is irreducible by the rational root test. Hence the displayed ratio is algebraic and irrational, since a rational ratio would put $2^{2/3}$ in that field. Gelfond–Schneider applied to base $n_1>1$ would make $n_2$ transcendental, a contradiction.

Thus at least one branch is immune to all such ties for the given $b$. Sections 1–3 give the asserted probability-one failure. For algebraic $b$ both branches work separately. Removing the start coin and keeping branch 1 simply makes its clock the episode count. Changing $w$ to exit immediately makes every path acyclic and leaves the argument unchanged, with length at most six. These modifications have the stated effects on the model class.

## 5. Exact two-step alternative

The recovery proof below uses a window of length $40K$. The proof in TwoStep.lean uses a separate argument. A departure need not give the previously unsuccessful action a positive return on that round. The Lean lemma `exists_good_of_departure` proves that each earlier action eventually receives a positive return. In fact one action gets such a return during initialization. If the other never did, each of its choices would account for a downstream zero and the departure would contribute a further zero. This strict count gap contradicts the two score comparisons at a sufficiently late transition from a good downstream choice to a zero. Only after establishing eventual positivity for both actions does `count_ge_linear_of_good` apply to both. The spacing of subsequent zero returns implies a linear lower bound on both counts, so the logarithmic losses have vanishing weight.

Here the two returns in each episode coincide. Both states occur once per episode, so the count argument of §1 applies at both. The argument of §3 works with shift zero, $d$ in place of $d_i$, and deterministic good return $d$. If matching persists the claimed wrong entry and count follow immediately. By §4 with $q=1$ a tie is impossible after initialization for algebraic $b/d$.

It remains to show that even a single departure from the first two pairings forces recovery. Divide returns and scores by $d$, put $c=b/d$, and write $\lambda_n=c^2\log n$. Let $k_n$ count bad (zero) choices at $y$ after $n$ rounds. Section 2 gives $k_n\sim\lambda_n$. For all $n\ge2$, a bad choice next implies $k_n\le\lambda_n$, by comparison with the good score, which is at least one.

For either earlier action let $m$ be its count and $j$ its number of zeros at time $n$. Its score minus the other score, multiplied by $m$, is
$$
 -j+\frac{m(k_n-j)}{n-m}
 +\sqrt{\lambda_n m}\left(1-\sqrt{m/(n-m)}\right).                 \tag{1}
$$
After a departure, each earlier action either has a good return or the other action has a zero. Thus always
$$
 j\le\min(m,k_n),\qquad j=m\ \Longrightarrow\ j\le k_n-1.         \tag{2}
$$
Indeed if all its outcomes are zero, it was originally paired with zero and the departure put a zero on the other action.

Choose arbitrarily large $t$ just before a bad choice at $y$. Such times exist by infinite sampling. Put $K=k_t$, so $K\le\lambda_t$ and $K\sim\lambda_t$.
Throughout the integer interval $t-40K\le n\le t$, for sufficiently large such $t$,
$$
 k_n\le K,\qquad \lambda_n\ge K-1/4.
$$
Indeed $K=O(\log t)$ so the variation in $\lambda$ on the interval tends to zero. Take the whole interval after the departure. Whenever $m\le32K$ we have
$$
 \sqrt{\lambda_n m}\ge j+1/4.
$$
To see this, if $m<K$, use $\lambda_n\ge m+3/4$ and $m(m+3/4)\ge(m+1/4)^2$ for $m\ge1$. If $m=K$, (2) forces $j\le K-1$ and $\sqrt{(K-1/4)K}\ge K-1/4$. If $m>K$, use $j\le K$ and $(K-1/4)(K+1)\ge(K+1/4)^2$ for $K\ge2$. Meanwhile the subtracted bonus term $m\sqrt{\lambda_n/(n-m)}$ is uniformly $O((\log t)^{3/2}/\sqrt t)=o(1)$. Thus (1) is strictly positive whenever $m\le32K$. Each action still below that threshold must be selected at every step until it passes it. Both counts therefore exceed $32K$ by time $t$.

For a sufficiently large such $t$, both counts exceed $16\lambda_t$. From then on each stays at least $16\lambda_n$. Indeed, when $16\lambda_n\le m\le n/4$, the bonus contribution in (1) is at least
$$
 4(1-1/\sqrt3)\lambda_n>k_n
$$
eventually, since $k_n/\lambda_n\to1$. The action must be selected and $16(\lambda_{n+1}-\lambda_n)<1$ eventually. When $m>n/4$ it already exceeds $16\lambda_{n+1}$ for large $n$. This proves the invariant by induction.

For any fixed $0<\eta<1/4$, an action with $m\le(1/2-\eta)n$ must now be selected for all sufficiently large $n$. The range up to $n/4$ was just handled. Above $n/4$ the parenthesis in (1) is at least $1-\sqrt{(1/2-\eta)/(1/2+\eta)}>0$, so the bonus contribution grows at least as a positive constant times $\sqrt{n\log n}$, dominating $k_n$. The deficit below $(1/2-\eta)n$ therefore decreases by more than $1/2$ per step while positive and ultimately stays below one. Applying this to both actions and letting $\eta$ decrease to zero gives limiting frequencies $1/2$. Each empirical loss fraction $j/m$ tends to zero because $j\le k_n=O(\log n)$. This proves recovery of both earlier values. The two later values are exact after the first two rounds.

Both possibilities can occur. For example, take $c=1/((1-1/\sqrt2)\sqrt{\log 3})$. Round three selects the good action and its partner since the counts are equal after round two. After round three both states have a score tie. One can depart in round four, or keep choosing paired maximizers at every tie.

## 6. Relation to the source argument

In the proof of [Theorem 1, p. 6, immediately before (3)](https://arxiv.org/pdf/2209.02864v2#page=6), convergence of a successor's full average and infinite sampling of the incoming transition are used to infer convergence of the average along those transition samples. In the two-step example with $b=d=1$, the full average at $y$ is $1-k_n/n\to1$. Along visits preceded by the earlier action paired with 1, every return at $y$ is zero, on an infinite subsequence. Both earlier actions are optimal. The time indices are already encoded by the two different states. This exposes the precise failed inference and contradicts the all-pairs assertion even with no loops, cutoff or unreachable pairs. It does not imply failure of the state-value estimates or of greedy control.

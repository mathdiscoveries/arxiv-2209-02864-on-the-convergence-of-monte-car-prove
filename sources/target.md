# Failure of optimal action-value convergence for Monte Carlo UCB

## Published question

Zixuan Dong, Che Wang and Keith Ross, [arXiv:2209.02864v2](https://arxiv.org/pdf/2209.02864v2#page=4), §3, p. 4, write

> We conjecture that the MC-UCB algorithm also does not converge in general.

In [§6, pp. 10–11](https://arxiv.org/pdf/2209.02864v2#page=11), after recalling failure of Monte Carlo exploring starts in some environments outside their feed-forward class, they write

> We conjecture that this is also the case for MC-UCB.

The question from the abstract is convergence of the estimated action values to the optimal ones. Its negative instance asks for an episodic non-OPFF environment in which the probability of convergence of the whole table to the optimum is less than one. Failure can include convergence to an incorrect value.

## Definitions and update conventions

A finite Markov decision process has a finite state set, a terminal state $\partial$, a common finite action set at nonterminal states, a real reward $r(s,a)$ paid on each action, and a fixed next-state law given the current state and action. Transition draws use fresh randomness. Policies can depend on history and randomize. If $T$ is the first terminal time, the return at step $t$ is $G_t=\sum_{j=t}^{T-1}r(s_j,a_j)$. The terminal value is zero. $V^*(s)$ is the supremum of expected return from $s$ over policies, and $Q^*(s,a)$ imposes first action $a$ and allows optimal continuation. An optimal policy attains $V^*$ from every state. Episodic means almost sure termination from every state under every optimal policy. Optimal policy feed-forward (OPFF) means that under every optimal policy no state is revisited within an episode almost surely.

Training restarts at a fixed state, with initial action at each state arbitrary, all counts $N(s,a)$ and $N(s)=\sum_a N(s,a)$ and estimates zero, and empty return lists. The policy table is fixed during generation except for the repeat rule below. Afterward sweep backward, inserting $G_t$ in the list for $(s_t,a_t)$ at each eligible step, incrementing $N(s_t,a_t)$ and $N(s_t)$ by one, replacing the pair estimate $Q$ by the list mean and setting the state's next action to any maximizer of
$$
 Q(s,a)+b\sqrt{\log N(s)/N(s,a)},\qquad b>0.
$$
The logarithm is natural. Untried actions take priority, including when $N(s)=1$. Ties may be resolved arbitrarily, even differently across states and times, without anticipating future transition draws. Unvisited states retain their policy entries. Estimates are measured after completed sweeps.

Use either of the following readings of the paper.

* Algorithm 1 extended to terminating cyclic episodes uses every step and runs to absorption, with $b=C$.
* Algorithm 2 uses only the chronologically first occurrence of each state-action pair. On a proposed repeated pair one may replace the action by a maximizer of the current $Q$ at that state. Use $b=\sqrt C$. Run to absorption or end the episode after $M$ actions and sweep the observed prefix with zero continuation, for any integer $M\ge5$ in the cyclic example. This specifies a continuation of training after cutoff. In the acyclic examples a cap at least the horizon suffices.

## Theorem

There is **one fixed finite non-OPFF MDP** with two actions, bounded nonnegative rewards and unbounded episode length, with almost sure termination and uniformly bounded expected length under every policy from every state, having the following property. For each $b>0$, either update rule above, every initialization and every allowed tie rule, with probability one every nonterminal pair is sampled infinitely often, yet some optimal action has an estimate permanently equal to 1 after its first sample while its optimal value is at least $5/2$.

Specifically use actions $0,1$, start $s$, two sets of states $x_i,z_i,y_i,h_i$ for $i=1,2$, a state $w$ and terminal $\partial$. Set $d_1=1$ and $d_2=\sqrt[3]{2}$. A star means either action. Two listed successors are equiprobable.

| State | Action | Reward | Next state |
|---|---|---:|---|
| $s$ | $*$ | 0 | $x_1,x_2$ |
| $x_i$ | 0 | 1 | $y_i$ |
| $x_i$ | 1 | 0 | $z_i$ |
| $z_i$ | $*$ | 1 | $y_i$ |
| $y_i$ | 0 | $d_i$ | $h_i,w$ |
| $y_i$ | 1 | 0 | $w$ |
| $h_i$ | $*$ | $d_i$ | $w$ |
| $w$ | $*$ | 0 | $w,\partial$ |

More precisely, for at least one $i$ there is an action $a$ at $x_i$ with
$$
 Q^*(x_i,a)=1+\mu_i,\quad \mu_i=3d_i/2,\qquad
 Q(x_i,a)=1\quad\text{after every sample},\qquad
 N(x_i,a)\sim (b/\mu_i)^2\log n
$$
as the number $n$ of visits to $x_i$ tends to infinity. Here $\sim$ means ratio tending to one. For every positive algebraic $b$ this holds in both branches. The same infinite sampling, error and count assertions hold for the bounded-length OPFF variant replacing the transition at $w$ by certain termination (cap at least six). One may also start directly at $x_1$ and omit the other branch and $s$ for algebraic $b$.

## Exact two-step classification

For each $d>0$ consider just $x,y,\partial$, starting at $x$. Both actions at $x$ pay zero and lead to $y$. Actions 0 and 1 at $y$ pay $d$ and zero respectively and terminate. For either algorithm, every $b>0$ and all allowed initial and tie choices, the following holds pathwise. Let $p$ be the permutation pairing the actions at $x$ with those at $y$ in the first two episodes, so $p(a_x)=a_y$ in each of those episodes.

* If this pairing holds forever, $Q(x,p^{-1}(1))$ stays zero instead of $d$, and the count of that action is asymptotic to $(b/d)^2\log n$ after $n$ episodes.
* If the pairing ever breaks, the whole table converges to $Q^*$ and the two action frequencies at $x$ tend to $1/2$.

For positive algebraic $b/d$ the first case always holds. In particular, $b=d=1$ gives a deterministic fixed-horizon counterexample to the all-pairs assertion in Theorem 1 and its finite-horizon corollary as written.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are grouping strategies optimal for perfect quantum hedging?

## Original statement

    Alice prepares $n$ independent copies of the two-qubit state with vector
    $$
    u_\alpha=\alpha\lvert 00\rangle+\sqrt{1-\alpha^2}\,\lvert 11\rangle.
    $$
    She sends the first qubit of each pair to Bob and keeps the second. Bob applies a joint quantum channel to the received qubits and returns the outputs. Alice measures each returned qubit together with its retained partner using $\{P_{0,\theta},P_{1,\theta}\}$, where
    $$
    v_\theta=\cos\theta\,\lvert 00\rangle+\sin\theta\,\lvert 11\rangle,\qquad
    P_{1,\theta}=v_\theta v_\theta^*,\qquad
    P_{0,\theta}=I-P_{1,\theta}.
    $$
    The outcome for $P_{1,\theta}$ counts as one win.
    
    For every allowed choice of $n,k,\alpha,\theta$, does a joint channel that guarantees at least $k$ wins with probability one exist exactly when there is a partition into $k$ groups such that each group, played separately with the same $\alpha$ and $\theta$, admits a channel that guarantees at least one win with probability one?

## Source or original work

    Srinivasan Arunachalam, Abel Molina and Vincent Russo, Quantum hedging in two-round prover-verifier interactions, fifth arXiv version, March 2017. Section Five, Discussion, third paragraph on printed and PDF page fourteen, from the proposed division into smaller groups through the question of whether its parameter range is optimal.

## Definitions and assumptions

    Let $n,k\in\mathbb{N}$ satisfy $1<k$ and $2k\le n$, and let $0<\alpha\le 1$ and $0\le\theta<2\pi$. Bob may use any completely positive, trace-preserving map from the received register to an output register of the same size. The grouping may depend on the parameters. Its groups are nonempty and disjoint and cover all $n$ repetitions. Each group uses a channel acting on the received qubits of that group.

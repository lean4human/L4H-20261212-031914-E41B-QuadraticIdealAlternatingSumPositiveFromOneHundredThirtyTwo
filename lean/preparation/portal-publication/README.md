# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sun’s positivity hypothesis for ideal sums in the quadratic field of discriminant minus eight

## Original statement

    Let $K=\mathbb{Q}(\sqrt{-2})$. For each real cutoff $x$, define
    $$
    S_K(x)=\sum_{\substack{0\ne A\subseteq\mathcal O_K\\N(A)\le x}}(-1)^{N(A)-\Omega(A)},
    $$
    where the sum runs over nonzero integral ideals of the ring of integers $\mathcal O_K$. Does
    $$
    S_K(x)>0
    $$
    hold for every real $x\ge 132$?

## Source or original work

    Zhi-Wei Sun, On a Pair of Zeta Functions, thirteenth arXiv version, Hypothesis One dot Two, second explicit case.

## Definitions and assumptions

    For a nonzero integral ideal $A$, its absolute ideal norm is $N(A)=\lvert\mathcal O_K/A\rvert$. If $A=\prod_{j=1}^{r}\mathfrak p_j^{e_j}$ is its factorization into powers of distinct prime ideals, set $\Omega(A)=\sum_{j=1}^{r} e_j$. The unit ideal has $N(\mathcal O_K)=1$ and $\Omega(\mathcal O_K)=0$.

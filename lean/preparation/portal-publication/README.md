# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the twenty-four-cell subtheory measurement contextual?

## Original statement

    In the four-dimensional Euclidean state space, let $e_1,\ldots,e_4$ be the standard basis and set
    $$
    V=\{\pm e_i:1\le i\le4\}\cup\{s/2:s\in\{-1,1\}^4\}.
    $$
    The preparations are the vertices and their classical mixtures. Each of the twelve antipodal pairs $\{v,-v\}$ gives one sharp binary measurement. Its outcomes are indexed by $v$ and $-v$. The probability of the event indexed by $v$ on vertex $x$ is
    $$
    p_v(x)=\frac{1+v\cdot x}{2}.
    $$
    Include classical mixtures of measurement events. Write $K=\{\bot,\top\}\sqcup V$ for the labels of the elementary events, using $\bot$ and $\top$ for the impossible and certain events, with probabilities $p_\bot(x)=0$ and $p_\top(x)=1$. An event obtained by classical randomization has a probability vector of weights $a=(a_e)_{e\in K}$ and probability $p_a(x)=\sum_{e\in K}a_e p_e(x)$. Two such events are operationally equivalent when $p_a(x)=p_b(x)$ for every $x\in V$. By linearity this tests every preparation mixture.
    
    Does this subtheory admit a measurement-noncontextual ontological model as specified below? The Lean target is the existence of such a model.

## Source or original work

    Jonte R. Hance, Why three? A two-level system with four mutually unbiased questions, first arXiv version, September 2026. The measurement contextuality question appears in the left column of page four, in the paragraph following the hexagon bound.

## Definitions and assumptions

    A model consists of a measurable space $\Omega$, a countably additive probability measure $\mu_x$ on $\Omega$ for each vertex preparation $x\in V$, and a measurable response $\xi_v:\Omega\to[0,1]$ for each vertex-labelled outcome $v\in V$. For every $v\in V$ and $\omega\in\Omega$, require $\xi_v(\omega)+\xi_{-v}(\omega)=1$. For every $x,v\in V$, require
    $$
    \int_\Omega \xi_v(\omega)\,d\mu_x(\omega)=p_v(x).
    $$
    A classical mixture of preparations uses the corresponding mixture of the measures. The measures for vertex preparations may be chosen independently.
    
    Use $\xi_\bot=0$ and $\xi_\top=1$ and define the response of a mixed event by $\xi_a(\omega)=\sum_{e\in K}a_e\,\xi_e(\omega)$. For every pair of real weight vectors $a,b$ with nonnegative entries and with $\sum_{e\in K}a_e=\sum_{e\in K}b_e=1$, require
    $$
    \bigl(\forall x\in V,\ p_a(x)=p_b(x)\bigr)
    \ \Longrightarrow\ 
    \bigl(\forall\omega\in\Omega,\ \xi_a(\omega)=\xi_b(\omega)\bigr).
    $$

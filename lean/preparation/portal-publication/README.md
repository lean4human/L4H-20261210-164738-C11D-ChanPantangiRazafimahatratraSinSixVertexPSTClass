# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A complete perfect state transfer class of exactly six vertices in an oriented graph

## Original statement

    For a vertex $a$ in an oriented graph $X$, let
    $$
    \mathcal S_a=\bigl\{b\in V(X):\ \exists t>0,\ \exists\lambda\in\{1,-1\},\ U_X(t)e_a=\lambda e_b\bigr\},
    $$
    where $e_a$ and $e_b$ are coordinate unit columns. Does there exist a finite simple unweighted oriented graph $X$ and a vertex $a\in V(X)$ such that $|\mathcal S_a|=6$?

## Source or original work

    Ada Chan, Venkata Raghu Tej Pantangi, Andriaherimanana Sarobidy Razafimahatratra, and Peter Sin, Perfect and Multiple State Transfer in Oriented Cayley Graphs, arXiv:2510.09873v2 (2026). Section 1, the paragraph beginning “In §4 we show”, with the definition of the complete transfer class earlier in Section 1.

## Definitions and assumptions

    An oriented graph has no loops and at most one directed arc on each unordered pair of vertices. Its real skew-adjacency matrix $A$ has $A_{xy}=1$ and $A_{yx}=-1$ for each arc $x\to y$, with all other entries zero. Set $U_X(t)=\exp(tA)$.
    
    The time in the definition of $\mathcal S_a$ can depend on $b$. The class includes every destination from $a$ at a strictly positive time, including $a$ itself when it returns at a positive time.

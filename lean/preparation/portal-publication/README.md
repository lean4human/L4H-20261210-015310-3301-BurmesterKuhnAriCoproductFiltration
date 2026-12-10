# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Burmester–Kühn Conjecture 4.29 on the right-factor level filtration of the ari coproduct

## Original statement

    Let $H=\mathbb Q\langle v_0,v_1,\ldots\rangle$ be the algebra of finite rational word polynomials with concatenation. For a word $w=v_{i_1}\cdots v_{i_d}$ and $k\ge 0$, define its $k$-level by $\lambda_k(w)=d-\#\{j:i_j=k\}$. For $r\ge 0$, let $F_r^k=\operatorname{span}_{\mathbb Q}\{w:\lambda_k(w)\le r\}$ and let $\iota_r^k:F_r^k\to H$ be the inclusion. Prove that for all $k,r\in\mathbb N$ and all $P\in F_r^k$, the original ari coproduct satisfies
    $$
    \Delta_a(P)\in \operatorname{im}\bigl(\mathrm{id}_H\otimes\iota_r^k:H\otimes_{\mathbb Q} F_r^k\longrightarrow H\otimes_{\mathbb Q} H\bigr).
    $$

## Source or original work

    Annika Burmester and Ulf Kühn, On post-Lie structures for free Lie algebras, arXiv:2504.19661v1 (28 April 2025). §4.4, Conjecture 4.29, printed p. 34 (PDF p. 34).

## Definitions and assumptions

    The alphabet includes $v_0$, and the empty word is the unit of $H$. All tensor products are algebraic over $\mathbb Q$. The coproduct $\Delta_a$ is the ordinary word-basis transpose of the ari Grossman–Larson product $\star_a$. For words $A,B$, the coefficient of $A\otimes B$ in $\Delta_a(P)$ is $\langle P,A\star_a B\rangle$, where the word basis is orthonormal for the rational bilinear pairing.

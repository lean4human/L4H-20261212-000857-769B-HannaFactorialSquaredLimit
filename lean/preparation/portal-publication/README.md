# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s factorial-squared limit conjecture for OEIS A397242

## Original statement

    Let $a(n)$ be the integer sequence whose ordinary generating series $A(x)=\sum_{n\ge 0}a(n)x^n$ satisfies
    
    $$
    A(x)=\exp\!\left(x+\sum_{n\ge 2}\frac{n^2-1}{n^2}\,a(n)x^n\right).
    $$
    
    Hanna conjectured that there exists a real number $L\ne 0$ such that
    
    $$
    \lim_{n\to\infty}\frac{a(n)}{(n!)^2}=L.
    $$

## Source or original work

    Paul D. Hanna, OEIS entry A397242, 2026. The fourth comment states the conjecture. The entry name gives the generating equation, and the sixth formula gives the equivalent recurrence.

## Definitions and assumptions

    The generating equation is an identity of formal power series over $\mathbb{Q}$. Equivalently, the sequence is determined by $a(0)=a(1)=1$ and the sixth formula in the entry, with an empty sum equal to zero.
    
    $$
    a(n)=n\,a(n-1)+n\sum_{k=1}^{n-2}\frac{k(k+2)}{k+1}\,a(k+1)a(n-k-1)
    \qquad(n\ge 2).
    $$

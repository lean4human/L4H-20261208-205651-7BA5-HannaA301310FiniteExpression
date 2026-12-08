# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s finite-expression question for OEIS A301310

## Original statement

    Does the sequence A301310 admit a finite expression for every coefficient? More precisely, is the following explicit finite expression valid for every integer $n\ge 0$?
    
    $$a(n)=\sum_{j=0}^{2n}2^j\sum_{i=0}^{j}(-1)^{j-i}\binom ji\binom{i^2}{n}.$$

## Source or original work

    Paul D. Hanna, OEIS A301310, revision 22 (21 March 2018), COMMENTS line 1. Hanna added the question and coefficient definition in revision 2 on 18 March 2018.

## Definitions and assumptions

    For each nonnegative integer $n$, take the coefficient series from FORMULA line 3 in the real numbers:
    
    $$a(n)=\sum_{k=0}^{\infty}\frac{2^k}{3^{k+1}}\binom{k^2}{n}.$$
    
    The binomial coefficients have their usual convention $\binom uv=0$ for $v>u$, and $\binom u0=1$ for every $u\ge 0$. The index $n=0$ is included, so $a(0)=1$. The assertion includes convergence to the displayed finite sum.

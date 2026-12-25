# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Six consecutive prime values of a quadratic iteration

## Original statement

    For a nonnegative integer $n$, start with $x_0=n$. At each step compute
    $$x_{j+1}=\frac{x_j^2+x_j+1}{3}.$$
    Stop at the first result that is not an integer prime, including any nonintegral result. The starting value is never tested. Write $a(n)=k$ if $x_1,\ldots,x_k$ are prime and $x_{k+1}$ fails the test.
    
    One has $a(1547953183)=6$.

## Source or original work

    Paolo Xausa reported this run in Antti Karttunen’s entry. The companion entry by Karttunen and Xausa records the first positions.

## Definitions and assumptions

    Here $a(n)=0$ means the first test fails. An infinite run gives no finite value of $a(n)$. No assumption of termination at every input is needed.

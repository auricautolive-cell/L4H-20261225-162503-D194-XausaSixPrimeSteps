# Six consecutive prime values of a quadratic iteration

## Original statement

For a nonnegative integer $n$, start with $x_0=n$. At each step compute
$$x_{j+1}=\frac{x_j^2+x_j+1}{3}.$$
Stop at the first result that is not an integer prime, including any nonintegral result. The starting value is never tested. Write $a(n)=k$ if $x_1,\ldots,x_k$ are prime and $x_{k+1}$ fails the test.

One has $a(1547953183)=6$.

## Source or original work

Paolo Xausa reported this run in Antti Karttunen’s entry. The companion entry by Karttunen and Xausa records the first positions.

## Definitions and assumptions

Here $a(n)=0$ means the first test fails. An infinite run gives no finite value of $a(n)$. No assumption of termination at every input is needed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Prime run lengths in a quadratic iteration by Karttunen and Xausa

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A401/A401383.seq

Paper 6b2e656f2bb559634f695bfa / 6 / root

SHA-256: f3172832e4bf8703ae263e4b67a37f682291855c6a045879e188d76716513e9d

Antti Karttunen, OEIS A401383, revision twenty seven, lines five through eight, Xausa’s second witness with six successful steps.

%N A401383 a(n) is one less than the number of iterations of map n -> (n^2 + n + 1)/3 needed until a number that is not a prime is encountered, with at least one iteration always performed.
%C A401383 Question: Are there any terms larger than 4?
%C A401383 From _Paolo Xausa_, Nov 03 2026: (Start)
%C A401383 The answer to the above question is yes: a(41041447) = 5 (the first term > 4), and a(1547953183) = 6.

# A Lean-verified counterexample to limit transfer for polynomial continued fractions

[中文说明](README.zh.md)

Two continued fractions with integer-polynomial coefficients have rationally gauge-equivalent companion matrices. Their convergents decrease strictly to $32/\pi-12$ and $-12$, respectively. An invertible rational Möbius transformation sends a rational point to a rational point or to infinity, so none sends the second limit to the first. The Lean theorem proves this for the last-column ratios of the actual matrix products. [Main theorem](IrrationalPair.lean#L105)

This gives a counterexample to Lemma 1 as stated by Raz et al. in *From Euler to AI: Unifying Formulas for Mathematical Constants*. Equation (3) uses a one-based product. Here step $n=0$ is its first factor, and the endpoint after $N$ factors is the same last-column ratio. The algorithm in Appendix C.3 separately assumes input limits already known to be Möbius-related irrational constants. [Lemma 1](https://arxiv.org/html/2502.17533v4#S3.SS5) · [Equation (3)](https://arxiv.org/html/2502.17533v4#S2.SS1) · [Appendix C.3](https://arxiv.org/html/2502.17533v4#A3.SS3)

## Construction

For $j\geq 0$, put $w_j=3/((4j+1)(4j+3))$ and $v_j=(w_j+3)/4$. After $N$ factors the two convergents are

$$
x_N=\frac{12}{\sum_{j=0}^N w_j}-12,\qquad
y_N=\frac{12}{\sum_{j=0}^N v_j}-12.
$$

Both weight sequences are positive. Pairing consecutive terms in the Leibniz series for $\pi/4$ gives $\sum_{j\geq 0}w_j=3\pi/8$. Each $v_j>3/4$, so the second denominator diverges. For a small check, the first nonempty products give $x_1=-18/19$ and $y_1=-162/31$. [Matrix products](Continuants.lean) · [Paired series](Leibniz.lean) · [Endpoint limits](LeibnizEndpoints.lean)

The two step matrices $A(n), B(n)$ and a witness $U(n)$ have entries in $\mathbb Z[n]$. With $e(n)=(4n-3)(4n-1)+1$, they satisfy

$$
e(n)A(n)U(n+1)=e(n+1)U(n)B(n).
$$

The scalar $e(n)$ and all three determinants are positive at every nonnegative integer. This gives the required projective gauge equivalence. [Explicit matrices and witness](LeibnizGauge.lean) · [Positivity and main theorem](IrrationalPair.lean)

## Reproduce the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake update
lake exe cache get
lake build
```

The project pins Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The recorded build checked all nine Lean source files. For `LeibnizPCF.irrational_pair`, Lean lists only `propext`, `Classical.choice`, and `Quot.sound`. The log includes the SHA-256 of each source file. [Audit declarations](EndpointTransferAudit.lean) · [Build and axiom log](verification.log)

The remaining modules cover a constant-coefficient example for a specified witness, a four-point identity with sufficient conditions for limit transfer, and algebraic checks for a separate pair of matrices. [Constant-coefficient example](Parabolic.lean) · [Four-point identity](CrossRatio.lean) · [Additional matrix identities](ManuscriptPair.lean)

An AI agent developed the construction and wrote the Lean proofs and exposition in response to a human research prompt. The comparison with the published lemma has not undergone independent human peer review.

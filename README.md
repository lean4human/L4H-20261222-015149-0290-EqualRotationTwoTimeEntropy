# Exact equal-rotation two-time min-entropy and maximizers

## Original statement

For every real angle $\theta$, let $P_2$ be the maximum over every outcome and all three two-measurement protocols. Then $P_2=(1+\max\{|\cos\theta|,|\cos(2\theta)|\})/4$ and $H^{(2)}_\infty=1-\log_2\max\{\cos^2(\theta/2),\sin^2(\theta/2),\cos^2\theta,\sin^2\theta\}$. Whenever $2\cos\theta(1-\cos\theta)>0$, the entropy is at most $\log_2(8/3)$ with equality if and only if $\cos\theta=1/2$. In one full period the positive-violation equality angles are exactly $\pi/3,5\pi/3$.

## Source or original work

Francesco Carli, Dario Melegari, Paolo Solinas, Three-Time Predictability and Quantum Random Number Generators, arXiv:2612.31219v1 (December 18, 2026). Page 8, Section V.C, displayed two-time min-entropy and maximum paragraph.

## Definitions and assumptions

The maximally mixed qubit and equal y-axis rotations are the same model as in Section V.A. Each probability comes from the corresponding two-act measurement context. The entropy uses the negative base-two logarithm of the maximum of all twelve pair probabilities. The optimality assertion is restricted to positive LGI violation.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Sections V and VI. Single-qubit model, protocol and conclusion

https://arxiv.org/pdf/2612.31219v1

Paper 6b298be0003f8976b915f552 / 16 / single-qubit-model

SHA-256: 2f7be92622ad8f72ddd62ba5bd707d07142ae897d0eb6dd69e9c339e865243e0

Page 8, Section V.C, displayed two-time min-entropy and maximum paragraph

Within the LGI-violating region, this quantity attains its maximum, log2(8/3) ≃ 1.415 bits, at ωτ = π/3 and 5π/3.

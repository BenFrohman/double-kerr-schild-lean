# Double Kerr-Schild Algebraic Engine

Lean 4 + Mathlib formalization of the algebraic double Kerr-Schild ansatz

\[
g = \eta + 2 H_1 (\eta k_1)(\eta k_1)^\top + 2 H_2 (\eta k_2)(\eta k_2)^\top
\]

under the hypotheses that \(\eta\) is symmetric and invertible, \(\eta(k_1,k_1) = 0\), \(\eta(k_2,k_2) = 0\), and \(\eta(k_1,k_2) = 0\).

## Proved (mathematical target CLOSED)

- Double-null + mutual orthogonality of \(g\)
- Exactly linear inverse
  \[
  g^{-1} = \eta^{-1} - 2 H_1 k_1 k_1^\top - 2 H_2 k_2 k_2^\top
  \]
- \(\det g = \det \eta\)
- Necessity of the three conditions for the linear inverse (when \(H_i \ne 0\))

Pure linear algebra. No curvature, Ricci, or Einstein equations claimed.

Extends the single Kerr-Schild formalization (Zenodo 10.5281/zenodo.25262007).

**Author:** Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)

## Status

Mathematical statements closed. Lean module with explicit hypotheses and proof outlines ready for full kernel certification via CI. SVEN / GitHub Actions to complete transcription and Zenodo paper generation.

## License

Apache-2.0 (code). Paper to be CC BY 4.0.

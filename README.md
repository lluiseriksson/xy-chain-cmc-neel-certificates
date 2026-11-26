# XY-CMC-NEEL-CERT-1.0

**Analytical Néel Optimality, Zero-Float Thermal PPT-Bound Entanglement Proofs, and Constructive Lean 4.35.0 Formalization for Symmetric XY-Chain Covariance Criteria**

Author: **Lluis Eriksson** (with Google Antigravity assistance)  
Licenses: **MIT** (Lean 4 proofs, Python verifier, certificates, tests, figure scripts) / **CC-BY-4.0** (manuscript and figures)  
Target reference: Mathé, Usui, Gühne, and Vitagliano, *Structure-factor witnesses of thermal entanglement: exact optimal covariance criteria for the XY chain*, `arXiv:2611.33284v1` (24 Nov 2026).

## Main Contributions

1. **Theorem A (Constructive Lean 4.35.0 Structural Kernel for CMC Duality & BSA):** Machine-checked proofs (without Mathlib) of arbitrary-$N$ Bloch-sphere spin-squeezing & finite-mixture variance concavity (Observation 1), exact 3-variable CMC polyhedron LP optimality & 4-corner attainability (Theorem 1), exact primal–dual separability equivalence with constructive local-noise vector (Corollary 1), and the BSA lower bound (Proposition 1).
2. **Theorem B (Original Analytical Resolution of the 4-Qubit Néel-State Optimality Conjecture):** Proves analytically that for the 4-qubit witness $W'$, every product state $|\phi\rangle = \bigotimes_{i=1}^4 |\phi_i\rangle$ satisfies the exact Bloch-vector singlet bound $p_0 = \frac{1}{24}(3 - \sum_{i<j}\mathbf{r}_i\cdot\mathbf{r}_j + Q) \le \frac{1}{3}$ (attained iff Néel), spin-sector inequality $2p_2 \ge p_0$, and strict secular-function dominance $f_\phi(\mu) \le f_{\mathrm{N\acute{e}el}}(\mu)$ for all $\mu > -\lambda > 0$. Consequently, $\max_{|\phi\rangle\,\mathrm{prod}} \lambda_{\max}(\lambda W' + |\phi\rangle\langle\phi|)$ is **exactly** the largest real root $\mu_{\mathrm{N\acute{e}el}}(\lambda)$ of $\mu^3 - (\lambda+1)\mu^2 + (\lambda - 2\lambda^2)\mu + \lambda^2 = 0$, yielding SDP-free certified analytical lower bounds on the geometric measure of entanglement $E_G(\varrho)$.
3. **Theorem C (Exact 4-Qubit Periodic XX Thermodynamics & Zero-Float Proof of Thermal PPT-Bound Entanglement):** Proves the minimal polynomial $H^5 - 12H^3 + 32H = 0$, exact Vandermonde expansion of $e^{-\beta H}$ in purely rational-series hyperbolic coordinates $(a,b,c,d)$, exact 3-term CMC threshold identity with identical $e^{+2\beta}$ cancellation, and **zero-float exact rational $LDL^\top$ Cholesky + Gershgorin interval proofs** (radius $< 10^{-29}$, and $< 10^{-43}$ at $M=22$) that all 7 nontrivial partial transposes of $\varrho_\beta$ are strictly positive definite while $\omega_{\mathrm{CMC}}(\varrho_\beta) < 1$ across $\beta \in \{289/500, 72/125, 23/40\}$.

## Verification & Reproduction

```bash
# 1. Build 20 constructive Lean 4.35.0 theorems (0 sorry, 0 Classical.choice, 0 warnings)
lake build

# 2. Verify all 16 canonical JSON certificates (zero-float AST-audited engine)
python src/xy_chain_cmc_verifier.py certificates

# 3. Execute full unit + adversarial forgery-rejection test suite
pytest -q
```

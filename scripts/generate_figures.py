"""Generate 3 publication-quality figures for XY-CMC-NEEL-CERT-1.0."""

from __future__ import annotations

import pathlib
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.linewidth": 0.9,
})


def fig1_cmc_polyhedron() -> None:
    """Figure 1: Theorem 1 3-variable CMC polyhedron regimes & mode-switching slice."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), dpi=300)

    # Panel (a): Simplex slice sx + sy + sz = 2 showing the 4 polyhedral optimality regimes
    # Plot in (sx, sy) with sz = 2 - sx - sy >= 0 (triangle sx>=0, sy>=0, sx+sy<=2)
    n = 400
    sx = np.linspace(0.0, 2.0, n)
    sy = np.linspace(0.0, 2.0, n)
    SX, SY = np.meshgrid(sx, sy)
    SZ = 2.0 - SX - SY
    mask = SZ < -1e-9

    # Regimes:
    # 0: 3-axis isotropic (1/2,1/2,1/2): sx <= sy+sz, sy <= sz+sx, sz <= sx+sy => all <= 1
    # 1: x-dropped (0,1,1): sx > sy+sz => sx > 1
    # 2: y-dropped (1,0,1): sy > sz+sx => sy > 1
    # 3: z-dropped (1,1,0): sz > sx+sy => sx+sy < 1
    reg = np.zeros_like(SX)
    reg[SX > 1.0] = 1
    reg[SY > 1.0] = 2
    reg[SZ > 1.0] = 3
    reg[mask] = np.nan

    cmap = matplotlib.colors.ListedColormap(["#dceaf7", "#fde2d2", "#d9f2e6", "#f3e1f7"])
    ax1.imshow(reg, origin="lower", extent=[0, 2, 0, 2], cmap=cmap, aspect="equal", vmin=0, vmax=3)

    # Draw triangle boundary and regime boundaries
    ax1.plot([0, 2, 0, 0], [0, 0, 2, 0], "k-", lw=1.3)
    ax1.plot([1, 1], [0, 1], "k--", lw=1.1)
    ax1.plot([0, 1], [1, 1], "k--", lw=1.1)
    ax1.plot([0, 1], [1, 0], "k--", lw=1.1)
    # XX U(1) symmetry line sx = sy
    ax1.plot([0, 1], [0, 1], color="#1f5aa6", lw=2.0, label=r"XX $U(1)$ line ($s_x = s_y$)")

    ax1.text(0.75, 0.44, "3-axis\n$(1/2,1/2,1/2)$", ha="center", va="center", fontsize=8.2, weight="bold", color="#1a3b5c")
    ax1.text(1.38, 0.28, "2-axis\n$(0,1,1)$", ha="center", va="center", fontsize=8.5, weight="bold", color="#8c3b1a")
    ax1.text(0.32, 1.44, "2-axis\n$(1,0,1)$", ha="center", va="center", fontsize=8.5, weight="bold", color="#1d6b45")
    ax1.text(0.24, 0.50, "2-axis\n$(1,1,0)$", ha="center", va="center", fontsize=8.2, weight="bold", color="#5e2a6e")

    # Mark certified points projected onto simplex sx+sy+sz=2 (loaded directly from C01-C03)
    import json
    def _load_s(fname: str) -> tuple[float, float, float]:
        d = json.loads((ROOT / "certificates" / fname).read_text(encoding="utf-8"))
        return (d["s_x"][0] / d["s_x"][1], d["s_y"][0] / d["s_y"][1], d["s_z"][0] / d["s_z"][1])

    pts = [
        ("C01 (XX)", *_load_s("C01_cmc_three_mode_xx_T01.json"), "#d62728"),
        ("C02 (Ising)", *_load_s("C02_cmc_three_mode_ising_T01.json"), "#2ca02c"),
        ("C03 (Planar)", *_load_s("C03_cmc_planar_noncritical_05_05.json"), "#9467bd"),
    ]
    for lbl, x0, y0, z0, col in pts:
        tot = x0 + y0 + z0
        px, py = 2.0 * x0 / tot, 2.0 * y0 / tot
        ax1.scatter([px], [py], s=42, color=col, edgecolor="black", zorder=5)
        if "C01" in lbl:
            tx, ty = (1.16, 1.06)
        elif "C02" in lbl:
            tx, ty = (0.43, 0.90)
        else:
            tx, ty = (0.30, 1.15)
        ax1.annotate(lbl, (px, py), xytext=(tx, ty), fontsize=8, weight="bold",
                     color=col, arrowprops=dict(arrowstyle="->", lw=0.85, color=col))

    ax1.set_xlim(-0.06, 2.08)
    ax1.set_ylim(-0.06, 2.08)
    ax1.set_xlabel(r"Normalized $2 s_x / (s_x + s_y + s_z)$")
    ax1.set_ylabel(r"Normalized $2 s_y / (s_x + s_y + s_z)$")
    ax1.set_title("(a) Exact 4-Corner CMC Polyhedron Regimes")
    ax1.legend(loc="upper right", frameon=True)

    # Panel (b): Mode-switching transition along planar anisotropy sweep (C03 slice: sx=0.111, sz=0.667, varying sy)
    sx0, sy_c03, sz0 = _load_s("C03_cmc_planar_noncritical_05_05.json")
    sy_vals = np.linspace(0.20, 1.35, 300)
    om_3axis = 0.5 * (sx0 + sy_vals + sz0)
    om_2axis_y = sx0 + sz0 + np.zeros_like(sy_vals)
    om_opt = np.minimum(om_3axis, om_2axis_y)

    ax2.plot(sy_vals, om_3axis, "--", color="#1f77b4", lw=1.6, label=r"3-axis branch $\frac{1}{2}(s_x+s_y+s_z)$")
    ax2.plot(sy_vals, om_2axis_y, ":", color="#d62728", lw=1.7, label=r"2-axis branch $s_x+s_z$")
    ax2.plot(sy_vals, om_opt, "-", color="black", lw=2.3, label=r"Optimal $\omega_{\mathrm{CMC}}$ (Thm. A)")
    ax2.fill_between(sy_vals, om_opt, 1.0, where=(om_opt < 1.0), color="#d9f2e6", alpha=0.65,
                     label=r"Certified BSA margin $1-\omega_{\mathrm{CMC}}$")
    ax2.axhline(1.0, color="#666666", lw=1.0, ls="-.")
    ax2.axvline(sx0 + sz0, color="#9467bd", lw=1.3, ls="--")
    ax2.scatter([sy_c03], [sx0 + sz0], s=48, color="#9467bd", edgecolor="black", zorder=6)
    ax2.annotate(rf"C03 ($s_y={sy_c03:.3f}$)" + "\n2-axis optimal!", (sy_c03, sx0 + sz0), xytext=(0.86, 1.06),
                 fontsize=8.2, weight="bold", color="#5e2a6e",
                 arrowprops=dict(arrowstyle="->", lw=0.95, color="#5e2a6e"))
    ax2.text(sx0 + sz0 - 0.02, 1.06, r"Transition $s_y = s_x + s_z$", rotation=90, va="center", ha="right",
             fontsize=8, color="#5e2a6e")

    ax2.set_xlim(0.20, 1.35)
    ax2.set_ylim(0.45, 1.24)
    ax2.set_xlabel(r"Structure-factor variance $s_y$ (fixed $s_x=0.111, s_z=0.667$)")
    ax2.set_ylabel(r"Witness value $\omega_{\mathrm{CMC}}$")
    ax2.set_title("(b) Planar Mode-Switching & BSA Margin")
    ax2.legend(loc="lower right", frameon=True, fontsize=8)
    ax2.grid(alpha=0.25)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig1_cmc_polyhedron_regimes.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def fig2_neel_optimality() -> None:
    """Figure 2: Original Theorem B — 4-qubit Néel secular dominance and analytical E_G bound."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), dpi=300)

    # Panel (a): Secular curves f_phi(mu) at lambda = -1 for certified product states
    lam = -1.0
    mu = np.linspace(1.05, 1.85, 400)
    curves = [
        (r"Néel $(\uparrow\uparrow\downarrow\downarrow)$: $(p_0,p_1,p_2)=(\frac{1}{3},\frac{1}{2},\frac{1}{6})$",
         1/3, 1/2, 1/6, "#d62728", "-", 2.3),
        (r"Pythagorean C07: $(\frac{43}{169},\frac{209}{338},\frac{43}{338})$",
         43/169, 209/338, 43/338, "#1f77b4", "--", 1.7),
        (r"Orthogonal square C06: $(\frac{1}{4},\frac{5}{8},\frac{1}{8})$",
         1/4, 5/8, 1/8, "#2ca02c", "-.", 1.6),
        (r"Unbalanced C08 $(\uparrow\uparrow\uparrow\downarrow)$: $(0,\frac{3}{4},\frac{1}{4})$",
         0.0, 3/4, 1/4, "#9467bd", ":", 1.8),
    ]
    for lbl, p0, p1, p2, col, ls, lw in curves:
        fval = p0 / (mu + lam) + p1 / mu + p2 / (mu - 2 * lam)
        ax1.plot(mu, fval, ls=ls, color=col, lw=lw, label=lbl)

    ax1.axhline(1.0, color="black", lw=1.0, ls="--", alpha=0.7)
    # Exact Néel root at lam=-1: mu^3 - 3mu + 1 = 0 -> largest root ~ 1.53208889...
    roots = np.roots([1.0, -(lam + 1.0), lam - 2.0 * lam**2, lam**2])
    mu_neel = float(np.max(np.real(roots[np.abs(np.imag(roots)) < 1e-10])))
    ax1.scatter([mu_neel], [1.0], s=55, color="#d62728", edgecolor="black", zorder=6)
    ax1.annotate(rf"Exact $\mu_{{\mathrm{{Neel}}}}(-1) \approx {mu_neel:.4f}$",
                 (mu_neel, 1.0), xytext=(mu_neel + 0.04, 1.85),
                 fontsize=8.3, weight="bold", color="#d62728",
                 arrowprops=dict(arrowstyle="->", lw=1.0, color="#d62728"))

    ax1.set_xlim(1.05, 1.85)
    ax1.set_ylim(0.5, 4.0)
    ax1.set_xlabel(r"Spectral parameter $\mu > -\lambda = 1$")
    ax1.set_ylabel(r"Secular function $f_\phi(\mu)$")
    ax1.set_title(r"(a) Exact Secular Dominance $f_\phi(\mu) \leq f_{\mathrm{Neel}}(\mu)$")
    ax1.legend(loc="upper right", frameon=True, fontsize=7.6)
    ax1.grid(alpha=0.25)

    # Panel (b): Analytical E_G lower bound max_{lam<0} [1 - mu_Neel(lam) - lambda*(1 - omega)]
    # Wait: W' = (1/2) J^2 - 2 has expectation 2*(omega - 1)? Check verifier formula:
    # Verifier uses E_G >= 1 - mu_Neel(lam) + lam*(omega - 1) = 1 - mu_Neel(lam) - lam*(1 - omega) for W' with eigenvalues {-1, 0, +2}!
    om_grid = np.linspace(0.05, 1.0, 200)
    lam_grid = np.linspace(-6.0, -0.005, 600)
    mu_neel_grid = np.array([
        float(np.max(np.real(np.roots([1.0, -(l + 1.0), l - 2.0 * l**2, l**2]))))
        for l in lam_grid
    ])
    eg_opt = np.zeros_like(om_grid)
    for idx, om in enumerate(om_grid):
        vals = 1.0 - mu_neel_grid + lam_grid * (om - 1.0)
        eg_opt[idx] = max(0.0, float(np.max(vals)))

    ax2.plot(om_grid, eg_opt, "-", color="#1f5aa6", lw=2.3, label=r"Analytical $E_G$ lower bound (Thm. B)")
    import json
    c05 = json.loads((ROOT / "certificates" / "C05_thm2_neel_attains_one_third_XX_T01.json").read_text(encoding="utf-8"))
    om5 = c05["witness_omega_cmc"][0] / c05["witness_omega_cmc"][1]
    lam5 = c05["lambda_neg"][0] / c05["lambda_neg"][1]
    mu5 = float(np.max(np.real(np.roots([1.0, -(lam5 + 1.0), lam5 - 2.0 * lam5**2, lam5**2]))))
    eg5 = 1.0 - mu5 + lam5 * (om5 - 1.0)

    c08 = json.loads((ROOT / "certificates" / "C08_thm2_unbalanced_spin_slack_ising_EG.json").read_text(encoding="utf-8"))
    om8 = c08["witness_omega_cmc"][0] / c08["witness_omega_cmc"][1]
    lam8 = c08["lambda_neg"][0] / c08["lambda_neg"][1]
    mu8 = float(np.max(np.real(np.roots([1.0, -(lam8 + 1.0), lam8 - 2.0 * lam8**2, lam8**2]))))
    eg8 = 1.0 - mu8 + lam8 * (om8 - 1.0)

    ax2.plot(om_grid, np.maximum(0.0, 1.0 - mu5 + lam5 * (om_grid - 1.0)), "--", color="#d62728", lw=1.3,
             label=rf"Fixed $\lambda={lam5:.1f}$ tangent (C05)")
    ax2.plot(om_grid, np.maximum(0.0, 1.0 - mu8 + lam8 * (om_grid - 1.0)), ":", color="#2ca02c", lw=1.6,
             label=rf"Fixed $\lambda={lam8:.1f}$ tangent (C08)")

    eg5_trunc = math.floor(eg5 * 10000) / 10000.0
    eg8_trunc = math.floor(eg8 * 10000) / 10000.0
    ax2.scatter([om5, om8], [eg5, eg8], s=55, color=["#d62728", "#2ca02c"], edgecolor="black", zorder=6)
    ax2.annotate(rf"C05 (XX $T=0.1$)" + "\n" + rf"$E_G \geq {eg5_trunc:.4f}$",
                 (om5, eg5), xytext=(om5 + 0.14, eg5 + 0.02),
                 fontsize=8.2, weight="bold", color="#d62728",
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#d62728"))
    ax2.annotate(rf"C08 (Ising $T=0.1$)" + "\n" + rf"$E_G \geq {eg8_trunc:.4f}$",
                 (om8, eg8), xytext=(om8 + 0.12, eg8 + 0.09),
                 fontsize=8.2, weight="bold", color="#2ca02c",
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#2ca02c"))

    ax2.set_xlim(0.05, 1.02)
    ax2.set_ylim(-0.02, 0.58)
    ax2.set_xlabel(r"Observed CMC witness $\omega_{\mathrm{CMC}}(\varrho)$")
    ax2.set_ylabel(r"Certified lower bound on $E_G(\varrho)$")
    ax2.set_title(r"(b) SDP-Free Analytical $E_G(\varrho)$ Lower Bound ($N=4$)")
    ax2.legend(loc="upper right", frameon=True, fontsize=8)
    ax2.grid(alpha=0.25)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig2_neel_singlet_secular_optimality.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def fig3_xx4_ppt_window() -> None:
    """Figure 3: Theorem C — Exact 4-qubit periodic XX thermodynamics & zero-float PPT-bound window."""
    # Exact 16x16 H_XX for N=4 periodic chain
    sx = np.array([[0, 1], [1, 0]], dtype=float)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)

    def kron4(a, b, c, d):
        return np.kron(np.kron(a, b), np.kron(c, d))

    H = np.zeros((16, 16), dtype=complex)
    for i in range(4):
        j = (i + 1) % 4
        for op in (sx, sy):
            ops = [I2, I2, I2, I2]
            ops[i] = op
            ops[j] = op
            H -= 0.5 * kron4(*ops)
    H = np.real(H)
    evals, evecs = np.linalg.eigh(H)

    def min_pt_eig(beta: float) -> float:
        w = np.exp(-beta * evals)
        rho = (evecs * (w / np.sum(w))) @ evecs.T
        rho_t = rho.reshape(2, 2, 2, 2, 2, 2, 2, 2)
        min_e = 1.0
        for bp in ([0], [0, 1], [0, 2]):  # symmetry classes of the 7 bipartitions
            perm = list(range(8))
            for q in bp:
                perm[q], perm[q + 4] = perm[q + 4], perm[q]
            pt = np.transpose(rho_t, perm).reshape(16, 16)
            e0 = float(np.min(np.linalg.eigvalsh(pt)))
            if e0 < min_e:
                min_e = e0
        return min_e

    def omega_exact(beta: float) -> float:
        a = math.cosh(2 * beta)
        b = math.sinh(2 * beta)
        c = math.cosh(2 * math.sqrt(2) * beta)
        d = math.sqrt(2) * math.sinh(2 * math.sqrt(2) * beta)
        Z = 10.0 + 4.0 * a + 2.0 * c
        Z_om = 13.0 + 8.0 * a - 4.0 * b + 3.0 * c - 2.0 * d
        return Z_om / Z

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), dpi=300)

    # Panel (a): Global thermal phase profile T in [0.4, 2.0]
    T_vals = np.linspace(0.45, 2.0, 250)
    om_vals = np.array([omega_exact(1.0 / t) for t in T_vals])
    pt_vals = np.array([min_pt_eig(1.0 / t) for t in T_vals])

    ax1.plot(T_vals, om_vals, "-", color="#1f5aa6", lw=2.2, label=r"$\omega_{\mathrm{CMC}}(T)$ (entangled if $< 1$)")
    ax1.axhline(1.0, color="#1f5aa6", lw=1.0, ls="--", alpha=0.6)
    ax1.set_xlabel(r"Temperature $T = 1/\beta$")
    ax1.set_ylabel(r"CMC witness $\omega_{\mathrm{CMC}}(T)$", color="#1f5aa6")
    ax1.tick_params(axis="y", labelcolor="#1f5aa6")
    ax1.set_ylim(0.25, 1.12)
    ax1.set_xlim(0.45, 2.0)

    ax1b = ax1.twinx()
    ax1b.plot(T_vals, pt_vals, "-", color="#d62728", lw=2.0, label=r"$\min_{A} \lambda_{\min}(\varrho_\beta^{T_A})$ (PPT if $\geq 0$)")
    ax1b.axhline(0.0, color="#d62728", lw=1.0, ls=":", alpha=0.7)
    ax1b.set_ylabel(r"Minimum partial-transpose eigenvalue", color="#d62728")
    ax1b.tick_params(axis="y", labelcolor="#d62728")
    ax1b.set_ylim(-0.42, 0.08)

    # Mark C09 and C10
    ax1.scatter([0.5, 1.47], [omega_exact(2.0), omega_exact(100/147)], s=42, color="#1f5aa6", edgecolor="black", zorder=6)
    ax1.annotate("C09 ($T=0.5$)", (0.5, omega_exact(2.0)), xytext=(0.64, 0.34), fontsize=8, weight="bold",
                 arrowprops=dict(arrowstyle="->", lw=0.8))
    ax1.annotate("C10 ($T=1.47$)", (1.47, omega_exact(100/147)), xytext=(1.02, 0.96), fontsize=8, weight="bold",
                 arrowprops=dict(arrowstyle="->", lw=0.8))
    ax1.axvspan(1.7280, 1.7402, color="#2ca02c", alpha=0.25)
    ax1.set_title("(a) 4-Qubit Periodic XX Thermal Entanglement")
    ax1.grid(alpha=0.25)

    # Combined legend on panel (a)
    lines1, labels1 = ax1.get_legend_handles_labels()
    lines2, labels2 = ax1b.get_legend_handles_labels()
    ax1.legend(lines1 + lines2, labels1 + labels2, loc="lower right", frameon=True, fontsize=7.6)

    # Panel (b): Zoom into the PPT-bound entanglement window T in [1.724, 1.746]
    Tz = np.linspace(1.724, 1.746, 200)
    margin_cmc = np.array([1.0 - omega_exact(1.0 / t) for t in Tz]) * 1e3  # in units of 10^-3
    min_pt_z = np.array([min_pt_eig(1.0 / t) for t in Tz]) * 1e3          # in units of 10^-3

    ax2.axvspan(1.7280, 1.7402, color="#d9f2e6", alpha=0.75, label="PPT-bound entangled window")
    ax2.plot(Tz, margin_cmc, "-", color="#1f5aa6", lw=2.2, label=r"$10^3 (1 - \omega_{\mathrm{CMC}})$ ($>0 \Rightarrow$ entangled)")
    ax2.plot(Tz, min_pt_z, "-", color="#d62728", lw=2.2, label=r"$10^3 \min_A \lambda_{\min}(\varrho^{T_A})$ ($>0 \Rightarrow$ all 7 PT PD)")
    ax2.axhline(0.0, color="black", lw=1.0, ls="--")

    # Mark certified zero-float points C14, C13/C16, C15
    cert_pts = [
        ("C14", 500/289, "#2ca02c"),
        ("C13/C16", 125/72, "#9467bd"),
        ("C15", 40/23, "#e377c2"),
    ]
    for lbl, t0, col in cert_pts:
        m_c = (1.0 - omega_exact(1.0 / t0)) * 1e3
        m_p = min_pt_eig(1.0 / t0) * 1e3
        ax2.axvline(t0, color=col, lw=1.1, ls=":")
        ax2.scatter([t0, t0], [m_c, m_p], s=42, color=col, edgecolor="black", zorder=6)
        y_lbl = max(m_c, m_p) + 0.35 if lbl != "C13/C16" else max(m_c, m_p) + 0.45
        ax2.text(t0, y_lbl, lbl, ha="center", va="bottom", fontsize=8, weight="bold", color=col)

    ax2.set_xlim(1.724, 1.746)
    ax2.set_ylim(-1.2, 3.6)
    ax2.set_xlabel(r"Temperature $T = 1/\beta$")
    ax2.set_ylabel(r"Margin ($\times 10^{-3}$)")
    ax2.set_title(r"(b) Zero-Float Certified PPT-Bound Window ($T \in (1.728, 1.740)$)")
    ax2.legend(loc="lower left", frameon=True, fontsize=7.6)
    ax2.grid(alpha=0.25)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig3_xx4_ppt_bound_entanglement_window.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_cmc_polyhedron()
    fig2_neel_optimality()
    fig3_xx4_ppt_window()
    print("Generated all 3 figures in", FIG_DIR)

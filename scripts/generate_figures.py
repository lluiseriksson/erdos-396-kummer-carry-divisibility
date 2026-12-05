"""Generate 3 publication-quality 300-DPI PNG figures from verified certificates."""

import json
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERTS_DIR = os.path.join(ROOT, "artifacts", "certificates")
ASSETS_DIR = os.path.join(ROOT, "assets")
os.makedirs(ASSETS_DIR, exist_ok=True)


def load_cert(cid):
    with open(os.path.join(CERTS_DIR, f"{cid}.json"), "r", encoding="utf-8") as fh:
        return json.load(fh)["payload"]


def style_axes(ax):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(axis="y", linestyle="--", alpha=0.35, color="#94a3b8")


def fig1_kummer_carry_profile():
    """Fig 1: Required v_p(descFact(8178,4)) vs Kummer carries v_p(C(16356,8178))."""
    c09 = load_cert("C09")
    row = [r for r in c09["rows"] if r["n"] == 8178][0]
    audit = row["prime_audit"]
    primes = sorted(int(p) for p in audit.keys())
    req = [audit[str(p)]["required"] for p in primes]
    car = [audit[str(p)]["carries"] for p in primes]

    fig, ax = plt.subplots(figsize=(9.5, 4.8), dpi=300)
    x = np.arange(len(primes))
    w = 0.36
    bars1 = ax.bar(x - w / 2, req, width=w, color="#1e3a8a", label=r"Required $v_p(\mathrm{descFact}(8178, 4))$")
    bars2 = ax.bar(x + w / 2, car, width=w, color="#0d9488", label=r"Available Kummer carries $v_p\binom{16356}{8178}$")

    for b in bars1:
        h = b.get_height()
        ax.text(b.get_x() + b.get_width() / 2, h + 0.18, f"{int(h)}", ha="center", va="bottom", fontsize=8.5, color="#1e3a8a", fontweight="bold")
    for b in bars2:
        h = b.get_height()
        ax.text(b.get_x() + b.get_width() / 2, h + 0.18, f"{int(h)}", ha="center", va="bottom", fontsize=8.5, color="#0f766e", fontweight="bold")

    # Shade cube-root window p > (2*8178)^(1/3) ~ 25.38
    split_idx = next(i for i, p in enumerate(primes) if p > 25)
    ax.axvline(split_idx - 0.5, color="#b45309", linestyle="--", linewidth=1.3)
    ax.text(
        split_idx - 0.35,
        5.8,
        r"Cube-root regime ($p^3 > 2n$): $v_p = 1$, $2(q\ \mathrm{mod}\ p) \geq p$",
        fontsize=9.2,
        color="#92400e",
        ha="left",
        va="center",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#fffbeb", edgecolor="#f59e0b", alpha=0.95),
    )

    ax.set_xticks(x)
    ax.set_xticklabels([f"p={p}" for p in primes], fontsize=9)
    ax.set_ylabel("p-adic valuation / carry count", fontsize=10.5)
    ax.set_ylim(0, max(car) + 2.2)
    ax.set_title(
        r"Erdős Problem 396 Witness $n = 8178$ ($k = 3$): Prime-by-Prime Kummer Carry Dominance",
        fontsize=12,
        fontweight="bold",
        pad=12,
    )
    style_axes(ax)
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=9)

    out_path = os.path.join(ASSETS_DIR, "fig1_kummer_carry_profile.png")
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)
    return out_path


def fig2_barrier_failure_taxonomy():
    """Fig 2: Failure taxonomy across all 8,174 non-solutions n=4..8177 before k=3 witness."""
    c10 = load_cert("C10")
    counts = c10["mode_counts"]

    # Order cleanly from largest to smallest
    labels_map = [
        ("smoothness_p2_gt_2n", r"Smoothness barrier ($p^2 > 2n$)"),
        ("cube_root_square_or_digit_fail", r"Cube-root digit/square ($p^3 > 2n$)"),
        ("small_prime_deficit", r"Small-prime deficit ($p \leq 2k$)"),
        ("medium_prime_deficit", r"Medium-prime deficit ($p^3 \leq 2n$)"),
    ]
    labels = [lbl for _, lbl in labels_map]
    vals = [counts[k] for k, _ in labels_map]
    total = c10["total_non_solutions"]
    colors = ["#dc2626", "#d97706", "#2563eb", "#7c3aed"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.6), dpi=300, gridspec_kw={"width_ratios": [1.25, 1.1]})

    y = np.arange(len(labels))
    bars = ax1.barh(y, vals, color=colors, height=0.56)
    ax1.set_yticks(y)
    ax1.set_yticklabels(labels, fontsize=9.5)
    ax1.invert_yaxis()
    ax1.set_xlabel("Failed candidates in n = 4..8177", fontsize=10)
    ax1.set_xlim(0, max(vals) * 1.32)
    ax1.set_title("Highest Failing Prime Classification (k = 3)", fontsize=11, fontweight="bold", pad=10)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.grid(axis="x", linestyle="--", alpha=0.35, color="#94a3b8")

    for b, v_num in zip(bars, vals):
        pct_num = (100 * v_num) / total
        ax1.text(v_num + 90, b.get_y() + b.get_height() / 2, f"{v_num:,} ({pct_num:.1f}%)", va="center", ha="left", fontsize=9, fontweight="bold", color="#1e293b")

    # Right panel: Smoothness tightest certified ratios p^2 / (2n) from C04
    c04 = load_cert("C04")
    k_vals = [r["k"] for r in c04["k_barriers"]]
    ratios = [r["tightest_ratio_p2_over_2n"]["num"] / r["tightest_ratio_p2_over_2n"]["den"] for r in c04["k_barriers"]]
    w_labels = [f"k={r['k']}\np={r['tightest_witness']['p']}\nn={r['tightest_witness']['n']}" for r in c04["k_barriers"]]

    bars_r = ax2.bar(np.arange(len(k_vals)), ratios, width=0.52, color="#0f766e")
    ax2.axhline(1.0, color="#dc2626", linestyle="--", linewidth=1.4, label=r"Theorem threshold $p^2 = 2n$")
    for b, rat in zip(bars_r, ratios):
        ax2.text(b.get_x() + b.get_width() / 2, rat - 0.08, f"{rat:.3f}", ha="center", va="top", fontsize=9, fontweight="bold", color="white")

    ax2.set_xticks(np.arange(len(k_vals)))
    ax2.set_xticklabels(w_labels, fontsize=8.2)
    ax2.set_ylim(0, 1.18)
    ax2.set_ylabel(r"Max certified ratio $p^2 / (2n)$ ($p > 2k$)", fontsize=9.5)
    ax2.set_title(r"Sharp $\sqrt{2n}$ Smoothness Bound", fontsize=11, fontweight="bold", pad=10)
    style_axes(ax2)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.5)

    fig.suptitle(
        r"Erdős Problem 396 Obstruction Anatomy: Why 8,174 Candidates Fail Below $n = 8178$",
        fontsize=12.5,
        fontweight="bold",
        y=1.03,
    )
    plt.tight_layout()
    out_path = os.path.join(ASSETS_DIR, "fig2_barrier_failure_taxonomy.png")
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)
    return out_path


def fig3_crt_slack_density():
    """Fig 3: CRT Small-Prime Carry Slack vs Rational Density & Sieve Survivor Margin."""
    c03 = load_cert("C03")
    c13 = load_cert("C13")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.4), dpi=300)

    # Left panel: Small-prime CRT slacks at k=6
    k6 = [r for r in c03["k_records"] if r["k"] == 6][0]
    ps = [item["p"] for item in k6["small_prime_checks"]]
    req = [item["descFact_vp"] for item in k6["small_prime_checks"]]
    car = [item["kummer_carries"] for item in k6["small_prime_checks"]]

    x = np.arange(len(ps))
    w = 0.36
    b1 = ax1.bar(x - w / 2, req, width=w, color="#475569", label=r"Required $v_p(7!)$")
    b2 = ax1.bar(x + w / 2, car, width=w, color="#0284c7", label=r"CRT carries ($\geq L_p$)")
    for b in b1:
        ax1.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.15, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=9, fontweight="bold", color="#334155")
    for b in b2:
        ax1.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.15, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=9, fontweight="bold", color="#0369a1")

    ax1.set_xticks(x)
    ax1.set_xticklabels([f"p={p}" for p in ps], fontsize=9.5)
    ax1.set_ylabel("p-adic carries / valuation", fontsize=10)
    ax1.set_ylim(0, max(car) + 2.2)
    ax1.set_title(r"CRT Small-Prime Dominance ($k=6, p \leq 7$)", fontsize=11, fontweight="bold", pad=10)
    style_axes(ax1)
    ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.5)

    # Right panel: Sieve survivor lower bound fraction from C13
    regs = c13["regimes"]
    ks = [r["k"] for r in regs]
    surv_pct = [100.0 * r["survivor_fraction"]["num"] / r["survivor_fraction"]["den"] for r in regs]
    excl_pct = [100.0 - s for s in surv_pct]

    xr = np.arange(len(ks))
    ax2.bar(xr, surv_pct, width=0.5, color="#16a34a", label="Certified survivor lower bound (%)")
    ax2.bar(xr, excl_pct, width=0.5, bottom=surv_pct, color="#fca5a5", label="Sieve exclusion upper bound (%)")
    for idx_r, sp in enumerate(surv_pct):
        ax2.text(idx_r, sp / 2, f"{sp:.2f}%", ha="center", va="center", fontsize=9.5, color="white", fontweight="bold")
        ax2.text(idx_r, sp + excl_pct[idx_r] / 2, f"{excl_pct[idx_r]:.2f}%", ha="center", va="center", fontsize=8.5, color="#7f1d1d", fontweight="bold")

    ax2.set_xticks(xr)
    ax2.set_xticklabels([f"k={k}\n(T={r['T']:,})" for k, r in zip(ks, regs)], fontsize=8.5)
    ax2.set_ylim(0, 108)
    ax2.set_ylabel("Share of CRT block [0, T)", fontsize=10)
    ax2.set_title("Constructive Sieve Survivor Margin (C13)", fontsize=11, fontweight="bold", pad=10)
    style_axes(ax2)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.2)

    fig.suptitle(
        r"Small-Prime CRT Guarantee and Constructive Sieve Window Margin",
        fontsize=12.5,
        fontweight="bold",
        y=1.03,
    )
    plt.tight_layout()
    out_path = os.path.join(ASSETS_DIR, "fig3_crt_slack_density.png")
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)
    return out_path


if __name__ == "__main__":
    p1 = fig1_kummer_carry_profile()
    p2 = fig2_barrier_failure_taxonomy()
    p3 = fig3_crt_slack_density()
    print("GENERATED_FIGURES:")
    for p in (p1, p2, p3):
        print(" ", p, os.path.getsize(p))

# Erdos Problem 396: Kummer Carry Conservation, Smoothness Barriers, & CRT Dominance

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Pure%20Constructive-blue)]()
[![Zero-Float Exact Q/Z](https://img.shields.io/badge/Arithmetic-Zero%20Float%20Exact%20%E2%84%A4%2F%E2%84%9A-teal)]()
[![Pytest](https://img.shields.io/badge/Pytest-107%2F107%20Passed-brightgreen)]()

Formal constructive Lean 4.36.0 kernel and zero-float exact-integer/rational verification suite for **Erdős Problem 396**:

$$\forall k \in \mathbb{N}, \quad \exists n > k \quad \text{such that} \quad \prod_{i=0}^{k} (n - i) \;\Big|\; \binom{2n}{n}.$$

## Key Results

1. **Exact Carry-Shift Conservation (`kummerCarries_shift_conservation`):** Whenever $p > 2k$ and $n = p^e q + i$ with $0 \le i \le k$, every base-$p$ digit position $1 \le j \le e$ contributes zero carries and
   $$\kappa_p(p^e q + i, e + D) = \kappa_p(q, D).$$
2. **Sharp Smoothness & Cube-Root Obstructions:** Any $p > 2k$ dividing $\operatorname{descFact}(n, k+1)$ must satisfy $p \le \sqrt{2n}$; moreover, if $p^3 > 2n$, then $v_p(n-i) = 1$ and the quotient middle digit satisfies $2(\lfloor (n-i)/p \rfloor \bmod p) \ge p$. Together these two barriers reject **99.95%** ($8{,}169 / 8{,}174$) of all integers below the minimal $k=3$ witness $n = 8178$.
3. **CRT Small-Prime Dominance (`small_prime_kummer_ge`, `crt_dvd_transfer`):** Congruence blocks $p^L \mid n+1$ force $v_p(n-i) = v_p(i+1)$ and guarantee $\kappa_p(n, B) \ge L > v_p((k+1)!)$ with positive carry slack, yielding certified CRT witnesses up to **$k = 5$ ($n = 147{,}949{,}199 = 41097 \cdot 3600 - 1$)**.
4. **Constructive Sieve Survivor Inequality (`density_balance_bound`):** Pure `Nat` proof (`0` reals, `0` `Classical.choice`) of $D \cdot 2(k+1)(\lfloor T/B \rfloor + s + 1) < T$ when $s^2 \le MT$.

## Repository Structure

- [`lean/Erdos396KummerCarry.lean`](lean/Erdos396KummerCarry.lean) — Pure Lean 4.36.0 constructive kernel (`36` theorems, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 Mathlib`).
- [`scripts/verify_erdos396.py`](scripts/verify_erdos396.py) — AST-pure zero-float verifier generating 16 SHA-256 JSON certificates (`C01`–`C16`) + `MANIFEST.json`.
- [`tests/test_adversarial.py`](tests/test_adversarial.py) — Adversarial `pytest` suite (`107` tests) checking AST purity, SHA-256 hashes, boundary transitions, and $k=0\dots 5$ solutions.
- [`scripts/generate_figures.py`](scripts/generate_figures.py) & [`assets/`](assets/) — 3 inspected 300-DPI PNG figures.
- [`paper/main.tex`](paper/main.tex) & [`paper/main.pdf`](paper/main.pdf) — Clean 3-page publication PDF compiled with Tectonic.

## Quick Reproduction

```powershell
C:\Users\lluis\.elan\bin\lean.exe -DwarningAsError=true lean\Erdos396KummerCarry.lean
C:\Users\lluis\tools\venv\Scripts\python.exe scripts\verify_erdos396.py
C:\Users\lluis\tools\venv\Scripts\pytest.exe -q tests\test_adversarial.py
C:\Users\lluis\tools\tectonic\tectonic.exe --keep-logs paper\main.tex
```

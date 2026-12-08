# TriBody Special Series Vol. III - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0 (`TriBodyVol3` + `TriBodyVol3Audit`) 100% standalone formal verification archive for *TriBody Celestial Mechanics Special Series - Volume III: Relativistic Chaos Separators: SALI, FTLE, and Frame-Dragging Artin Braids* (`v1.5-Quad-Final`):

- **Preprint DOI:** https://doi.org/10.5281/zenodo.24935391
- **Companion Software DOI:** https://doi.org/10.5281/zenodo.24974257
- **Upstream Lean Archives:** Vol. I https://doi.org/10.5281/zenodo.24915900 (`40/40`) | Vol. II https://doi.org/10.5281/zenodo.24961793 (`80/80`) | Foundry Anchor https://doi.org/10.5281/zenodo.24883898
- **Archive Role:** 100% standalone Lean 4.36.0 verification repository (zero Mathlib and zero cross-volume dependencies)
- **Kernel Audit:** **63 / 63 audited `TriBodyVol3` theorems (`KERNEL_ONLY`, 0 `sorry`, 0 `SAT_LRAT_CERT`, 0 `native_decide`)**

## Two Core Paper Contracts (Table 5.2)
1. `TriBodyVol3.sali_tangency_exponential_collapse` (`TriBodyVol3.SaliAndPoincare`)
2. `TriBodyVol3.poincare_symplectic_crossing_determinism` (`TriBodyVol3.SaliAndPoincare`)

## Modules (4 Submodules + Audit)
- `TriBodyVol3.Core`: `Vec3`, `Vec4`, `Mat2`, `Block4` (`j4Form`), `minRat`, rational square/division inequalities, Knuth `twoSum_algebraic` and Dekker `twoProd_algebraic` EFT closure.
- `TriBodyVol3.SaliAndPoincare`: `Vec4` parallelogram identity, unit-sphere `SALI^2 in [0, 2]` collinear/orthogonal equivalences (`sali_tangency_exponential_collapse`), 1PN+Henon Hessian symmetry and harmonic tidal tracelessness, inductive `Sp(4,R)` Yoshida-4 monodromy + `det = 1` + explicit `-J4 M^T J4` inverse, linear Poincare crossing bounds `alpha_n in (0, 1]` (`poincare_symplectic_crossing_determinism`), `H0 = -3359/9140 in (-0.367506, -0.367505)`, `C3`/reflection symmetry and escape threshold, and `Q[2^(1/3)]` Yoshida-4 cancellation.
- `TriBodyVol3.BurauAndSquier`: `Mat3`, multiplicative `det2`/`det3Mat`, universal `B3/B4` Burau inverse and Artin braid relations, `P_N` commutator `Lk = 0` and `det = 1`, exact cyclotomic `QI`/`QZeta` `B3/B4` matrices, traces (`0, -2, 0, 3`), and squared Frobenius norms (`6, 8, 12, 32`) of Cor. 4.2, and symbolic Squier Hermitian unitarity `rho(w)^dag H_Sq(s) rho(w) = H_Sq(s)` for all `B3/B4` words and all `s != 0`.
- `TriBodyVol3.AutomatonAndChronometry`: Anti-Zeno `B_N-DFA` hysteresis deadbands across `S0..S4` (Prop. 4.4), 5-epoch canonical trace (`S0->S1->S1->S0->S3`), prograde Lense-Thirring zero-work orthogonality, polar 2:1 equatorial ratio, and IERS 2010 Eq. (10.12) equivalence, IAU 2024 `L_TCL = +56.020896 us/d` and `87Sr` margins (`0.2715 mm` over `27.28 d`, `> 2.569e10` solar / `> 1.687e9` `L_TCL`), and `2^-106` vs `2^-53` parity floor.
- `TriBodyVol3Audit` (`tribody_vol3_audit`): Lake executable auditing all 63 `TriBodyVol3` theorems via `Lean.collectAxioms` into `generated/proof-manifest.json`.

## Formal Scope (Strict Scope Boundary)
- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** All discrete, rational (`Q^4/Z^4`), block-symplectic `Sp(4)`, algebraic cyclotomic (`Q[zeta]`, `Q[i]`), symbolic Squier `S^1`, `B_N-DFA` hysteresis, vector-torque, and rational IAU 2024 / `87Sr` chronometric contracts listed above.
- **Outside Lean Scope (Verified Classically & Numerically):** Continuous 1PN+Henon ODE trajectory propagation over `T = 6.03` / `T = 60.0`, finite-time Lyapunov collapse rates `lambda_FTLE`, Poincare crossing counts (`2,3,4,4,2`), and runtime `Float64x2` / `V8` execution (`verify_tb_vol3.py` and Companion Software DOI `10.5281/zenodo.24974257`).
- **OPSEC / IP Governance:** Public CC-BY-4.0 formal verification artifacts only; proprietary production applets and internal operational scripts remain excluded.

## Build & Verify
    lake build && lake exe tribody_vol3_audit && lake env leanchecker -v TriBodyVol3
    sha256sum -c SHA256SUMS
# TriBody-Vol3-Lean-Verification-Final

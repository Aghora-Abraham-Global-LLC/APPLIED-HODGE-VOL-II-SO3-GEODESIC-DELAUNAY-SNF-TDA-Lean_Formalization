# Applied Hodge-Jacobi Computational Physics Special Series Vol. II - Lean 4.36.0 Formal Verification Archive

**Mathlib-free Lean 4.36.0 / Lake 5.0 (`AppliedHodgeVol2` + `AppliedHodgeVol2Audit` + `verify_applied_hodge_vol2.py`)**
100% standalone formal + numerical verification archive for *Applied Hodge--Jacobi Computational Physics Special Series --- Volume II: Topological Attitude Obstructions on SO(3) = RP^3, Multi-Level Geodesic Delaunay Cotangent DEC, Exact-SNF Persistent Homology, and Discrete Variational Mechanics* (`v2.0-Lean-Quad-Final`):

- **Preprint DOI (Live):** https://doi.org/10.5281/zenodo.25195497
- **Companion Software DOI (Live):** https://doi.org/10.5281/zenodo.25234955
- **Upstream Live Lean Anchors:** Applied Hodge Vol. I https://doi.org/10.5281/zenodo.25195064 (63/63, Preprint `10.5281/zenodo.25158842`, SW `10.5281/zenodo.25190363`) | Hodge Vol. IV https://doi.org/10.5281/zenodo.25158601 (74/74) | Hodge Vol. III https://doi.org/10.5281/zenodo.25123807 (157/157) | Hodge Vol. II https://doi.org/10.5281/zenodo.25094684 (84/84) | Hodge Vol. I https://doi.org/10.5281/zenodo.25046523 (50/50) | TriBody Vol. IV https://doi.org/10.5281/zenodo.25009624 (66/66; Vols. I--IV: 249/249) | Foundry Anchor (`QdVol7Core`) https://doi.org/10.5281/zenodo.24883898 (95/95; Core + QD Vols. I--VII: 562/562) | Applied Vol. VIII https://doi.org/10.5281/zenodo.24626629
- **Archive Role:** 100% standalone single-file Lean 4.36.0 verification repository (zero Mathlib, zero cross-volume imports, zero theorem overlap with `QdVol7Core`, `TriBodyVol1..4`, `HodgeVol1..4`, or `AppliedHodgeVol1`), bundled with `verify_applied_hodge_vol2.py` under `BDS-POLICY-NO-RAW-PYTHON-IN-PAPERS-2026-12-14`
- **Kernel Audit:** Audited via `lake exe applied_hodge_vol2_audit` (**76/76 `KERNEL_ONLY`** theorems in `generated/proof-manifest.json`, `0 sorry`, `0 Classical.choice`, `0 SAT_LRAT_CERT`, `0 native_decide`, replayed clean via `lake env leanchecker -v AppliedHodgeVol2`)

## Core Paper Contracts (Appendix A Blueprint & Monograph Gates)

- `AppliedHodgeVol2.cayley_rodrigues_full_ortho` & `AppliedHodgeVol2.discrete_euler_poincare_invariant` (`IVV-APPHODGE-V2-01`, Eq. 2.1 & Thm. 2.1(4))
- `AppliedHodgeVol2.s3_double_cover_antipodal_and_norm` & `AppliedHodgeVol2.trace_potential_morse_indices` (`IVV-APPHODGE-V2-01`, Thm. 2.1(1--3))
- `AppliedHodgeVol2.geodesic_icosahedron_euler_inductive` & `AppliedHodgeVol2.geodesic_gauss_bonnet_combinatorial` (`IVV-APPHODGE-V2-02`, Thm. 3.1(1))
- `AppliedHodgeVol2.icosahedron_k0_lambda1_and_lambda2_exact` & `AppliedHodgeVol2.delaunay_cotangent_dirichlet_nonneg` (`IVV-APPHODGE-V2-02`, Thm. 3.1(2--3))
- `AppliedHodgeVol2.rp2_k3_boundary_nilpotent_and_torsion2` (`IVV-APPHODGE-V2-03`, Sec. 4 & Prop. 4.1(1))
- `AppliedHodgeVol2.snf_filtration_and_planar_green` & `AppliedHodgeVol2.morton_roundtrip_universal` (`IVV-APPHODGE-V2-04`, Prop. 4.1(2))
- `AppliedHodgeVol2.ivv_apphodge_v2_01_gate` .. `AppliedHodgeVol2.ivv_apphodge_v2_04_gate` & `AppliedHodgeVol2.applied_hodge_v2_master_closure` (Table 4.1 Master Gates)

## Formalized Architecture (`AppliedHodgeVol2.lean` + `AppliedHodgeVol2Audit` + `verify_applied_hodge_vol2.py`)

1. **SO(3) = RP^3 Obstruction, S^3 Double Cover, & Discrete Euler--Poincare Mechanics (`IVV-APPHODGE-V2-01`, Sec. 2):** Full row/column orthogonality $N^\top N = N N^\top = d^2 I_3$ and $\det N = d^3$, algebraic classification of $K R = R^\top K$ into the 4-element Klein-4 subgroup $\mathcal{C}_K$, exact second-variation Morse Hessian trace formula and indices $\{0,3,2,1\}$, critical energy ordering, $S^3$ antipodal invariance $R(-q) = R(q)$, Euler four-square multiplicativity, hysteresis $\pi$-enclosure bounds, and 1-step/2-step discrete Euler--Poincare spatial momentum & Casimir conservation.
2. **Geodesic Icosahedral Subdivisions S^2_k, Voronoi DEC, & Pines Harmonics (`IVV-APPHODGE-V2-02`, Sec. 3):** Universal inductive Euler law, $3F_k = 2E_k$, combinatorial Gauss--Bonnet $2V_k - F_k = 4$, valence split, pointwise & vertex-star Voronoi radial projection $2\mathbf{p}_i\cdot(L_{\mathrm{cot}}\mathbf{p})_i = 4 A_{\mathrm{Vor}}(i)$, exact $k=0$ eigenvalues $\lambda_1^{(0)} = 2$ and $\lambda_2^{(0)} = 3 + 3/\sqrt{5}$ in $\Z[\sqrt{5}]$, acute law-of-cosines Dirichlet positivity, $I_h$ Schur $P_2^2$ decomposition, Pines Bonnet/upward/ODE identities, universal $\mathbf{r}\cdot\mathbf{E}=\mathbf{r}\cdot\mathbf{B}=\mathbf{E}\cdot\mathbf{B}=0$, 3D harmonic Laplacians ($\Delta_h=0$ for $\ell \le 3$, $\Delta=0$ for $\ell=4$), and exact polar $A_{\ell,m}(\pm 1)$ factorial identity verified across all 91 pairs $0 \le m \le \ell \le 12$.
3. **Exact-SNF Persistent Homology & UCT Cohomology on RP^2 (`IVV-APPHODGE-V2-03`, Sec. 4):** Chain complex nilpotency $\partial_1\partial_2=0$, $K_1$ five cycles, $K_2$ chord residue, explicit unimodular $(U,V)$ SNF certificates across $K_0 \subset K_1 \subset K_2 \subset K_3$ and dual coboundary $\delta^1 = \partial_2^\top$, full $15\times 15$ rank-5 $\partial_1(K_3)$ extension, explicit `star` generator mapping to $e_9$, mod-2 cocycle pairing for $H^2(K_3;\Z) \cong \Z/2\Z$, SNF divisibility, and $\R P^2$ vs $\R P^3$ Betti--Euler contrast.
4. **Planar Cellular Partitions, Divergence, Winding, & Universal Morton-30 (`IVV-APPHODGE-V2-04`, Sec. 4):** Universal 4-triangle fan Green cancellation, universal discrete divergence for arbitrary linear fields $\mathbf{F}(x,y)=(ax,by)$, explicit $6V$--$9E$--$4P$ witness ($\mathrm{Area}=37/2$, flux $=111/2$), integer determinant winding $1/0$ & orientation antisymmetry, and full two-sided universal Morton bijection $[0,2^k)^3 \leftrightarrow [0,2^{3k})$ including all 12 Morton-30 octree vectors.
5. **Standalone Pure-Python IV&V Verifier (`verify_applied_hodge_vol2.py`):** Zero-dependency Python 3 verifier exercising IEEE-754 `Float64` vs Dekker 106-bit `D106` trajectories (+16 decades gain on 500-step EP Cayley and Pines $\ell \le 32$), dense $42\times 42$ $k=1$ Voronoi vs barycentric Jacobi eigenvalues, exact `int` SNF across $K_0..K_3$ and $\delta^1$, exact `Fraction` planar Green/poles, and `--run-lean` parity.

## Formal Scope (Strict Scope Boundary & Governance)

- **Governance (`ZERO_PRIZE_OR_CLAY_INSTITUTE_AFFILIATION`):** Strictly finite-lattice DEC, algebraic/polynomial identities, exact integer SNF, and bitwise octree bijections; zero Millennium Problem or Clay Mathematics Institute claims.
- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** All 76 audited theorems recorded in `generated/proof-manifest.json` (`0 sorry`, `0 Classical.choice`, `0 native_decide`).
- **Outside Lean Scope (Verified Numerically):** Floating-point vs Dekker-106 `D106` trajectories, continuous ODE unwinding vs $S^3$ hysteresis integration, and dense Jacobi eigensolvers verified independently in `verify_applied_hodge_vol2.py` and the Quad-Directorate TypeScript kernels.
- **Unified Foundry Baseline:** Advances the Unified Purist Foundry from 1,239 verified theorems (24 live archives) by +76 verified theorems to **1,315 `KERNEL_ONLY` theorems across 25 archives**.

## Build & Verify

```bash
sha256sum -c SHA256SUMS
lake build && lake exe applied_hodge_vol2_audit && lake env leanchecker -v AppliedHodgeVol2
python3 verify_applied_hodge_vol2.py --run-lean
# APPLIED-HODGE-VOL-II-SO3-GEODESIC-DELAUNAY-SNF-TDA-Lean_Formalization

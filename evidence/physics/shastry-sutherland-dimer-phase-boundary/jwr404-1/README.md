# shastry-sutherland-dimer-phase-boundary: certified enclosure

Problem: https://lefttosolve.com/physics/p/shastry-sutherland-dimer-phase-boundary

## Summary

`run.py` certifies the exact lower bound $g_d \ge 0.6315 = 1263/2000$ (above the $0.63$ progress threshold) and outputs the rigorous closed interval:

```json
{"interval": ["0.6315", "1"]}
```

where the upper bound $g_d \le 1$ is the rigorous Néel product-state bound noted in the problem statement ($e_0(g) \le 1/8 - g/2 < -3/8$ for $g > 1$).

## Proof Architecture

### 1. Finite-Cluster Decomposition ($C_{7a}$: 7 Dimers, 14 Sites, 16 Internal Square Bonds)

We use the 7-dimer (14-site) cluster $C_{7a}$ on $\mathbb{Z}^2$ formed by two adjacent empty square plaquettes plus one neighboring dimer, with dimers
`((-1, 0), (0, -1)), ((-1, 2), (0, 1)), ((0, 0), (1, 1)), ((0, 2), (1, 3)), ((1, 0), (2, -1)), ((1, 2), (2, 1)), ((2, 0), (3, 1))`,
spanning $x, y \in [-1, 3]$ (coordinate width $4$) and admitting the $D_4$-derived diagonal reflection symmetry $\mathrm{Aut}(C_{7a}) = \{\mathrm{id}, (x, y) \mapsto (y, x)\}$.

`run.py` embeds a rational cluster Hamiltonian $H_C^{\mathrm{eff}}$ (expressed via integer coefficients over $Q = 448{,}000{,}000$ for the constant term $c_{\mathrm{const}} = 3/16$, 87 two-spin operators $4\mathbf{S}_a\cdot\mathbf{S}_b$, and 2,068 disjoint four-spin operators $16(\mathbf{S}_a\cdot\mathbf{S}_b)(\mathbf{S}_c\cdot\mathbf{S}_d)$).

### 2. Exact Torus & Thermodynamic Lattice Identity

In exact `fractions.Fraction` arithmetic, `verify_torus_identity` constructs the $10 \times 10$ periodic Shastry-Sutherland torus $T_{10}$ (100 sites, 50 dimers, 200 square bonds) and all 200 elements of its space group ($\mathrm{D}_4$ reflections/rotations + sublattice shifts preserving the dimer covering). Averaging $H_C^{\mathrm{eff}}$ over all 200 space-group images on $T_{10}$ is checked identically:
- every dimer bond has exact weight $1$,
- every square-lattice nearest-neighbor bond has exact weight $a = 1263/2000 = 0.6315$,
- every non-Hamiltonian 2-spin term and every 4-spin term cancels to exact `Fraction(0)`,
- the identity constant sums to $200 \cdot (3/16) = 300/8 = \frac{3}{8} |V(T_{10})|$.

Because $C_{7a}$ has coordinate span $4 < 10/2$ in both coordinates, its embedding and all pairwise cluster overlaps in $T_{10}$ are identical to those in $T_L$ for every even $L \ge 10$ (and in $\mathbb{Z}^2$). Thus $H_C^{\mathrm{eff}} \succeq 0$ implies $H_{T_L}(0.6315) \succeq -\frac{3}{8} L^2 I$ for all even $L \ge 10$, giving $e_0(0.6315) = -3/8$ and $g_d \ge 0.6315$.

### 3. Exact $SU(2)$ & Symmetry Block-Diagonalization and Integer Gershgorin PSD Proof

Every term in $H_{\mathrm{int}} := Q \cdot H_C^{\mathrm{eff}}$ commutes with global $SU(2)$ rotations $\mathbf{S}_{\mathrm{tot}}$, so by $N=14$ evenness every total-spin irrep ($S \in \{0,\dots,7\}$) intersects the $S^z_{\mathrm{tot}} = 0$ subspace ($\dim = \binom{14}{7} = 3{,}432$). Thus $H_{\mathrm{int}} \succeq 0$ on $S^z_{\mathrm{tot}} = 0$ implies $H_C^{\mathrm{eff}} \succeq 0$ on the entire $2^{14}$-dimensional Hilbert space.

1. **Exact dimer kernel:** `certify_cluster_psd` verifies in exact `int` arithmetic that $H_{\mathrm{int}} |D\rangle_C = 0$ on all 3,432 $S^z=0$ basis states.
2. **Orthogonal symmetry sectors:** Using $G = \mathrm{Aut}(C_{7a}) \times \mathbb{Z}_2^{\mathrm{spin\text{-}flip}}$ ($|G|=4$), the $3{,}432$-dimensional space splits orthogonally into 4 integer sectors of dimensions $[868, 848, 868, 848]$ ($\sum m_s = 3{,}432$). Assembling $M_s = V_s^T H_{\mathrm{int}} V_s$ in exact integer arithmetic (verified symmetric) and adding the exact integer rank-1 kernel lift $\theta d_{\mathrm{proj}} d_{\mathrm{proj}}^T$ ($\theta = Q/512$) on the dimer sector moves the unique zero eigenvalue on $|D\rangle_C$ strictly above zero without altering $|D\rangle_C^\perp$.
3. **Exact integer PSD certificate (zero float trust):** With $S = 2^{22}$ and $\Delta = \lfloor Q / 20000 \rfloor S^2$, `run.py` computes a float Cholesky guide $\tilde{L}$ solely to choose an integer lower-triangular factor $L = \mathrm{round}(\tilde{L})$, then evaluates the full residual matrix
   $$E = (S^2 M_s - \Delta I) - L L^T$$
   in exact Python `int` arithmetic via `math.sumprod` and asserts $\|E\|_\infty = \max_i \sum_j |E_{ij}| < \Delta$ (empirically $\|E\|_\infty / \Delta \approx 5\times 10^{-5}$ across all 4 blocks). By Gershgorin's circle theorem, $\Delta I + E \succ 0$, hence $S^2 M_s = L L^T + \Delta I + E \succ 0$ rigorously in exact integer arithmetic.

## Runtime & Environment

- Pure Python 3.12 standard library only (zero external packages).
- Measured runtime under `python3 -I`: ~13 seconds on a single core (`math.sumprod` for $m \le 868$), `< 50 MB` RAM.

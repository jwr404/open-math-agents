# square-lattice-heisenberg-ground-state-energy: certified enclosure

Problem: https://lefttosolve.com/physics/p/square-lattice-heisenberg-ground-state-energy

## Summary

`run.py` certifies the thermodynamic-limit lower bound $\epsilon_0 \ge -0.6799705$ (strictly above the $-0.68$ progress threshold) for the spin-1/2 nearest-neighbor Heisenberg antiferromagnet on $\mathbb{Z}^2$ ($J = 1$, $H_L = \sum_{\langle ij\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$), and outputs the rigorous closed interval:

```json
{"interval": ["-0.6799705", "-0.5"]}
```

where the upper bound $\epsilon_0 \le -1/2$ is the Néel product-state bound noted in the problem statement.

## Proof Architecture

### 1. Real-Pauli Algebra & Finite-Torus-to-Thermodynamic-Limit Reduction

Let $|\psi_0\rangle$ be any ground eigenstate of $H_L$ on the periodic torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$. Averaging $|\psi_0\rangle\langle\psi_0|$ uniformly over lattice translations, $D_4$ point symmetries, global $SU(2)$ rotations, and time reversal (complex conjugation, $\rho_L^T = \rho_L$) yields a real symmetric ground-state density matrix $\rho_L$ with $\omega_L(H_L) = E_0(L)$ and $\omega_L(H_L / L^2) = \frac{3}{2} \omega_L(Z_{(0,0)} Z_{(1,0)})$.

In the real Pauli basis $\tilde{\sigma}^0 = I, \tilde{\sigma}^1 = X, \tilde{\sigma}^2 = iY, \tilde{\sigma}^3 = Z$, multiplication $\tilde{P}_a \tilde{P}_b = \pm \tilde{P}_c$ is purely integer, $\tilde{P}^T = (-1)^{\#Y} \tilde{P}$, and:
- By $X, Y, Z$ $\pi$-rotations and time reversal $\rho_L^T = \rho_L$, $\omega_L(\tilde{P}) = 0$ unless $\#X, \#Y, \#Z$ are all even, and $\omega_L(P) = (-1)^{\#Y/2}\omega_L(\tilde{P})$ is invariant under $(\mathbb{Z}^2 \text{ trans}) \times D_4 \times S_3(X, Y, Z)$.
- All raw operator supports, operator products, and commutators have maximum coordinate span `max_span <= 12` (`2 * max_span + 2 = 26`, checked `<= 14 -> L_0 = 30`). Therefore on every periodic torus $\Lambda_L$ with even $L \ge L_0$, every operator embeds injectively with zero wrap-around, so the dual identity proves $E_0(L)/L^2 \ge a_{\text{exact}}$ identically for all even $L \ge L_0$, hence $\epsilon_0 = \lim_{L\to\infty} E_0(L)/L^2 \ge a_{\text{exact}}$.

### 2. Positivity & Symmetry Constraints

`run.py` constructs the exact integer/rational operator constraints:
1. **Mixed-weight-parity Pauli SOS blocks (`B0`, `B1`):**
   - `B0` ($\#X \equiv \#Y \equiv \#Z \pmod 2$): identity, anchored 2-body (`[-6,6]^2` from `(0,0)` + short `[-1,1]^2` pairs), connected 3-body chiral trominoes (`|x|+|y|<=2`), and connected dimer-paired 4-body tetrominoes (`|x|+|y|<=2`).
   - `B1` ($\#X \equiv \#Y \not\equiv \#Z \pmod 2$): 1-body $Z_v$ on `[-6,6]^2`, 2-body $i X_u Y_v$, connected 3-body `ZXX/ZYY/ZZZ` trominoes, and dimer-paired 4-body `i XYZZ` tetrominoes.
   - Closed under $D_4$ around $(0,0)$ and decomposed into 5 exact integer orthogonal blocks (`A1, A2, B1, B2, E_+`).
2. **Exact $SU(2)$-invariant Cluster RDM Positivity:** Five 8/9-site clusters (`3x3`, `2x4`, `Cross9`, `Swiss8`, `Diag8`) in their highest-weight $S_C^z \in \{0, 1/2\}$ sector (containing every $SU(2)$ multiplet of $\rho_C$), $D_2$-/spin-flip-blocked and expanded in exact integer Pauli expectations $2^{|C|} R_{C, s}(\omega_L) \succeq 0$.
3. **Continuous $SU(2)$ Ward Identities (`y = P_su2 z`):** Exact `Fraction` sparse RREF over $\omega_L(\frac{1}{i}[S_{\text{tot}}^z, B]) = 0$ eliminates dependent Pauli moments exactly ($\mathbf{y} = P_{\text{su2}} \mathbf{z}$).
4. **Schwinger-Dyson Ground-State Stationarity:** Exact commutators $\omega_L([4 H_L, A]) = 0$ on scalene chiral 3-body operators $A$ inside $|x|+|y|\le 3$ (whose $[4H_L, A]$ survives $D_4 \times S_3$ reduction), reduced to 19 independent `Fraction` equations (`indep_sd`). (Araki-Sewell `K0/K1` key support is also included for consistency with the dual solution; its dual matrices have rank `0` and are omitted.)

### 3. Exact Integer Certification & Error Accounting

The embedded certificate stores exact integer low-rank factors $F_k \in \mathbb{Z}^{m_k \times r_k}$ at scale $S = 10^9$ (`SCALE_S2 = 10^{18}`), so $Z_k = \frac{1}{S^2} F_k F_k^T \succeq 0$ by algebraic tautology (zero `LDL^T` or float trust), together with exact integer numerators `U_SD_INTS` for $u_{\text{sd}}$. Using exact Python `int`/`Fraction` arithmetic (`math.sumprod` over rows of $F_k$), `run.py` computes the constant $c_{\text{const}} \approx -0.6799653238$ and the exact reduced Pauli residual $\delta = \sum_{j} |g_{\text{red}}[j]| \approx 5.175 \times 10^{-6}$. Because every canonical Pauli string $P_{\text{free}[j]}$ satisfies $\|P_{\text{free}[j]}\|_{\text{op}} = 1$, $|\omega_L(P_{\text{free}[j]})| \le 1$, giving $\epsilon_0 \ge c_{\text{const}} - \delta \approx -0.6799704985 \ge -0.6799705$.

## Runtime & Environment

- Pure Python 3.12 standard library only (zero external packages, zero floating-point arithmetic in the proof).
- File size of `run.py`: ~410 KB (`< 500 KB` limit).
- Expected runtime under `python3 -I`: ~35 seconds on a single core (`< 600s` limit).

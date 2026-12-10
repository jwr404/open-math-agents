# Certified Lower Bound for the Simple Cubic Dimer Constant

Problem: https://lefttosolve.com/physics/p/cubic-lattice-dimer-constant

## Claimed Enclosure

$$\ell_3 \in [0.446805970793,\; 0.4576].$$

- **Lower endpoint (`0.446805970793`)**: Certified from first principles in `run.py` using pure Python exact integer and `fractions.Fraction` arithmetic (no floating-point operations in the verification or integration path). This improves on the Minc–Schrijver baseline ($\frac{1}{2}\log(5^5/6^4) \approx 0.4400758426$), Csikvári's lower bound ($\approx 0.4410758426$), and Lavi's analytic lower bound ($\approx 0.4447758426$).
- **Upper endpoint (`0.4576`)**: Lundow (2001) upper bound ($\ell_3 \le 0.457547 < 0.4576$), used as the permitted one-sided companion endpoint.

---

## Method and Proof of Rigor

### 1. Heilmann–Lieb / Csikvári Entropy-Gap Identity

For any even $n \ge 6$, let $\Lambda_n = (\mathbb{Z}/n\mathbb{Z})^3$ be the 6-regular bipartite cubic torus with monomer-dimer partition function $M(\Lambda_n, t) = \sum_{M} t^{|M|}$ ($t > 0$) and monomer-dimer probability measure $\mathbb{P}_t$. Let $p = p_n(t) \in (0, 1)$ be the vertex occupation density, so each edge $e = (u,v)$ has $\mathbb{P}_t(e \in M) = p/6$ and each vertex has $\mathbb{P}_t(u \text{ unmatched}) = 1 - p$.

Applying the Heilmann–Lieb path identity at a fixed edge $e = (u,v)$:
$$M(\Lambda_n, t) M(\Lambda_n - u - v, t) - M(\Lambda_n - u, t) M(\Lambda_n - v, t) = \sum_{\substack{P: u \to v \\ \text{simple path}}} t^{|E(P)|} M(\Lambda_n - V(P), t)^2.$$
Dividing by $M(\Lambda_n, t)^2$ and moving the length-$1$ path $P = \{e\}$ to the left-hand side, every longer path $P$ pairs with $e$ to form a unique simple even cycle $C = P \cup \{e\}$ of length $|C| \ge 4$ with alternating matching $M_{\mathrm{out}}(C)$ covering $V(C)$ off $e$, giving:
$$\frac{p(6-p)}{36 t} - (1-p)^2 = \frac{1}{t} S_{\Lambda_n}(t), \qquad S_{\Lambda_n}(t) := \sum_{\substack{C \ni e \\ |C| \ge 4}} \mathbb{P}_t\big(M_{\mathrm{out}}(C) \subseteq M\big)^2.$$
With the 6-regular tree activity $t_{\mathbb{T}_6}(p) = \frac{p(6-p)}{36(1-p)^2}$, this rearranges to $\frac{t_{\mathbb{T}_6}(p)}{t_n(p)} = \big(1 - \frac{36}{p(6-p)} S_{\Lambda_n}(t_n(p))\big)^{-1}$. Integrating the entropy-density derivative $\lambda_n'(p) = -\frac{1}{2}\log t_n(p)$ from $p=0$ to $p=1$ gives, for every even $n \ge 6$:
$$\frac{1}{n^3} \log M(\Lambda_n) = \frac{1}{2}\log\frac{5^5}{6^4} + \frac{1}{2} \int_0^1 \left(-\log\!\left(1 - \frac{36}{p(6-p)} S_{\Lambda_n}(t_n(p))\right)\right) dp.$$

### 2. Restriction to $\Omega_{12} = 2\times 2\times 3$ and Exact Marginal Constraints

For every even $n \ge 6$, the box $\Omega_{12} = \{0,1\} \times \{0,1\} \times \{0,1,2\}$ embeds injectively as an induced subgraph of $\Lambda_n$. `run.py` constructs $\Omega_{12}$ ($12$ vertices, $20$ edges, $1{,}511$ matchings, $145$ $D_{4h}$-symmetry orbits) and enumerates all $1{,}648$ distinct undirected simple cycles through $e = ((0,0,0),(1,0,0))$ that fit inside $\Omega_{12}$ under a coordinate permutation and translation:
- $4$ cycles of length $4$,
- $44$ cycles of length $6$,
- $496$ cycles of length $8$,
- $840$ cycles of length $10$,
- $264$ cycles of length $12$.

Dropping all longer or non-fitting cycles gives $S_{\Lambda_n}(t) \ge S_{\Omega_{12}}(\mu) = \sum_{c=1}^{42} m_c q_c(\mu)^2$, where $\mu \in \mathbb{R}_{\ge 0}^{145}$ is the $D_{4h}$-orbit marginal probability vector ($x_i = \mathbb{P}_t(M \cap E(\Omega_{12}) = \omega)$ for each $\omega \in \mathcal{O}_i$). Every valid torus marginal at density $p$ satisfies:
1. **Simplex**: $x_i \ge 0$ and $\sum_{i=0}^{144} |\mathcal{O}_i| x_i = 1$.
2. **Edge marginal**: $e_0(x) := \mathbb{P}_t(e_0 \in M) = p/6$.
3. **$\mathbb{Z}^3$-isometry invariance (C2)**: For every matching pattern $A \subseteq E(\Omega_{12})$ and every Euclidean isometry $g$ of $\mathbb{Z}^3$ mapping $A$ into $E(\Omega_{12})$, $\mathbb{P}_t(A \subseteq M) = \mathbb{P}_t(g(A) \subseteq M)$.
4. **Exact disjoint-switch equalities (C3)**: For every even vertex subset $W \subseteq V(\Omega_{12})$, any two perfect matchings $M_1, M_2$ of $\Omega_{12}[W]$, and any configuration $\tau$ on edges of $\Omega_{12}$ disjoint from $W$, swapping $M_1 \leftrightarrow M_2$ is a weight-preserving bijection on $\Lambda_n$, so $\mathbb{P}_t(M_1 \subseteq M, M \cap E_{\mathrm{out}}(W) = \tau) = \mathbb{P}_t(M_2 \subseteq M, M \cap E_{\mathrm{out}}(W) = \tau)$.
5. **Bond-plane reflection positivity (C4)**: The planes $x = 1/2$ and $x = n/2 + 1/2$ bisect $\Lambda_n$ into two isometric halves $\Lambda_n^\pm$ swapped by $\Theta(x,y,z) = (1-x,y,z) \pmod n$. Conditioned on the cut matching $B$ across these planes, the two halves are independent and identically distributed. Marginalizing to $\Omega_{12}$ and fixing $S = B \cap E_{\mathrm{cut}}(\Omega_{12})$ yields $P^{(S)}(x) = \sum_{B \cap E_{\mathrm{cut}}(\Omega_{12}) = S} \mathbb{P}_t(B) v_B v_B^T \succeq 0$ for each of the $36$ distinct cut matrices.

### 3. Weak-Duality Verification of Exact Affine Lower Bounds

`run.py` embeds $K = 40$ rational dual certificates $(\hat{q}_j, \nu_j, \{(\lambda_{j,b,r}, v_{j,b,r})\})$. Because $q_c(x)^2 \ge 2 \hat{q}_{j,c} q_c(x) - \hat{q}_{j,c}^2$ everywhere, each certificate defines a linear objective $g_j^T x$, a constant $C_j = \sum_c m_c \hat{q}_{j,c}^2$, equality multipliers $\nu_{j,e}$ (on $e_0(x) = p/6$) and $\nu_{j,\ell}$ (on $78$ C2+C3 homogeneous equalities $h_\ell(x) = 0$), and PSD matrix multipliers $W^{(b)}_j = \sum_r \lambda_{j,b,r} v_{j,b,r} v_{j,b,r}^T \succeq 0$ ($\lambda_{j,b,r} > 0$). Computing the exact integer residual
$$r_j = g_j - \nu_{j,e} e_0 - \sum_{\ell=1}^{78} \nu_{j,\ell} h_\ell - \sum_b \nabla_x \mathrm{Tr}\!\left(W^{(b)}_j P^{(b)}(x)\right)$$
and setting $m_j = \min_{0 \le i < 145} \frac{r_{j,i}}{|\mathcal{O}_i|}$, exact weak duality yields for **every** $p \in (0, 1)$ and **every** even $n \ge 6$:
$$S_{\Lambda_n}(t_n(p)) \ge \big(m_j - C_j\big) + \frac{\nu_{j,e}}{6} p =: a_j + b_j p.$$

### 4. Exact Rational Integration and Error Accounting

- **Baseline $B_0 = \frac{1}{2}\log\frac{3125}{1296}$**: Evaluated via $\sum_{k=0}^{39} \frac{y^{2k+1}}{2k+1}$ with $y = \frac{1829}{4421}$. Every omitted term ($k \ge 40$) is strictly positive, so the partial sum is a strict rational lower bound (error $< 10^{-30}$).
- **Interval $[0, 1]$ quadrature**: Partitioned into $M_{\mathrm{grid}} = 4{,}000$ uniform subintervals $[p_l, p_r]$. On $[0, 1/M_{\mathrm{grid}}]$ the integrand is $\ge 0$. On $[p_l, p_r]$ ($p_l > 0$):
  - If $a_j \le 0$ and $b_j \ge 0$, then $\frac{d}{dp}\big(\frac{a_j + b_j p}{p(6-p)}\big) = \frac{b_j p^2 - a_j(6-2p)}{p^2(6-p)^2} \ge 0$ on $(0, 1]$, so $u_j(p) \ge u_j(p_l)$.
  - Otherwise, if $\min(a_j+b_j p_l, a_j+b_j p_r) > 0$, since $p(6-p) \le p_r(6-p_r)$ on $(0, 1]$, $u_j(p) \ge \frac{36 \min(a_j+b_j p_l, a_j+b_j p_r)}{p_r(6-p_r)}$.
- The maximum non-negative $u_i < 1$ is floored to $10^{-12}$ (`u_fl`) and $-\frac{1}{2}\log(1 - u_{\mathrm{fl}})$ is lower-bounded by the $12$-term positive Taylor sum $\frac{1}{2}\sum_{m=1}^{12} \frac{u_{\mathrm{fl}}^m}{m}$.
- Finally, the total exact rational sum `lo_exact` is floored to $12$ decimal places (`0.446805970793 <= lo_exact`).

### Parameters and Runtime

- Block: $\Omega_{12} = 2\times 2\times 3$ ($145$ orbits, $78$ C2+C3 equality constraints, $36$ C4 PSD blocks, $1{,}648$ cycles).
- Dual certificates: $K = 40$ tangent points; exact integer/Fraction residual check.
- Integration grid: $M_{\mathrm{grid}} = 4{,}000$, $12$-term Taylor bound on $-\log(1-u)$, $40$-term series on $B_0$.
- Measured single-core runtime (`python3 -I run.py`): **~1.3 seconds** (188,900 bytes).

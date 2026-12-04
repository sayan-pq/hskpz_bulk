# Lean proof blueprint for Half-space KPZ equation in the bulk

**Targets** Theorem 1.3 and all three parts of Theorem 1.4 of Das, He, and Tao.  
**Source** [my_v5.pdf](/Users/sayan/Downloads/my_v5.pdf), 28 pages. Page numbers below are the manuscript's printed pages.  
**Source SHA-256** `acbfd13041208678192f5b2af77806ed1d2fa5de2a348e52e9c1bd1ec9bb8db9`  
**Mathlib surveyed** `f32678fb6cd34a4a6cd8eb0f89cab6197b079716` from the local `mathlib4` checkout.

## How to read the graph

An arrow runs from a prerequisite to its consumer. In the tables, **Needs** lists the immediate prerequisites of the proposed proof. Several prerequisites can share one Lean file or construction. Node IDs are planning references. This document does not certify any Lean declaration or proof.

The main graph follows the manuscript's proof routes. The final Lean results should use only Mathlib and the project's proved declarations. An external paper supplies a proof to reconstruct or a result to derive by a complete alternative argument. Each external obligation below stays open until its exact statement, normalization, and transitive proof inputs are accounted for. General probability and analysis lemmas can be discharged by existing Mathlib theorems once their statements have been matched.

## Exact targets

Use $\mathcal D=\{(x,s;y,t)\in\mathbb R^4:s<t\}$. The half-space kernel additionally requires $x,y\ge0$. In the manuscript's convention, the SHE Robin coefficient is $\alpha-\tfrac12$, the diffusion coefficient is $\tfrac12$, and the white-noise coefficient is one. The delta is a unit mass, including at the wall. Define $\mathcal H_\alpha=\log\mathcal Z^{H_\alpha}$ after establishing positivity on the relevant domain.

| ID | Statement to formalize | Needs |
| --- | --- | --- |
| T13 | **Theorem 1.3, pp. 2–3.** For deterministic real-indexed parameters $\beta_T>0$ and $\mu_T\in\mathbb R$ with $\beta_T\to\infty$ and $(-\mu_T)^+/\beta_T\to0$, put $\alpha_T=\mu_TT^{-1/3}$. Under $e_T(x,s;y,t)=(T^{2/3}(\beta_T+2^{1/3}x),Ts;T^{2/3}(\beta_T+2^{1/3}y),Tt)$, the field $2^{1/3}T^{-1/3}[\mathcal H_{\alpha_T}(e_T)+T(t-s)/24]$ converges in law to the directed landscape in the compact-open topology, with the expanding-domain interpretation below. | BULK, FULL4, LIMIT |
| T14A | **Theorem 1.4(a), p. 3.** Fix $c>0$ and any deterministic $\beta_T>0$ with $\beta_T\to\infty$. Set $d_T=\beta_TT^{2/3}$ and $X_T(t)=T^{-1/3}[\mathcal H_{-c\beta_TT^{-1/3}}(d_T,0;d_T,Tt)+Tt/24]$. For fixed $0<t<4/c$, $X_T(t)\Rightarrow(t/2)^{1/3}\mathrm{TW}_{\mathrm{GUE}}$. | AVOID, TOUCH, MIX, ORDER, LIMIT |
| T14B | **Theorem 1.4(b), p. 3.** With the same parameters, for fixed $t>4/c$, $(X_T(t)-\tfrac c2(ct-4)\beta_T^2)/\sqrt{(ct-2)\beta_T}\Rightarrow N(0,1)$ and $X_T(t)\to+\infty$ in probability. | AVOID, TOUCH, MIX, LIMIT |
| T14C | **Theorem 1.4(c), p. 3.** With the same parameters and $\beta_T^{3/2}(t_T-4/c)\to\kappa\in\mathbb R$, $X_T(t_T)/\sqrt{2\beta_T}\Rightarrow\max\{G,0\}$ for $G\sim N(c^2\kappa/(2\sqrt 2),1)$. The duration is positive eventually. | AVOID, TOUCH, MIX, LIMIT |

For T13 the valid rescaled domain is $x,y\ge-2^{-1/3}\beta_T$. Fix the interpretation before transcribing the statement in Lean. One concrete construction is to extend each field by clipping its spatial arguments at the left endpoint, using the continuous Robin kernel at physical coordinate zero. Prove that restrictions of this extension agree with the manuscript's field eventually on each compact, and that the limiting law is independent of the chosen continuous extension. Keep all positive time differences available. For T14, keep the moving duration in part (c), the exact Gaussian centering in part (b), and the same $\beta_T$ quantifier in all parts.

~~~mermaid
flowchart TD
    S["SHE construction and regularity"] --> J["JOINT · Theorem 2.1"]
    L["Log-gamma paths and gRSK"] --> J
    L --> LOU["Lou's tower shift"]
    J --> SHIFT["SHIFT · Proposition 5.1"]
    LOU --> SHIFT
    J --> CROSS["Crossing and Dirichlet comparison"]
    S --> CROSS
    S --> PATH["Full-space polymer path bound"]
    S --> HALF["Integrated half-space identity and stationary inputs"]
    L --> HALF
    HALF --> UPPER["UPPER · Proposition 3.2"]
    HALF --> BOUND["BOUND · Proposition 3.5"]
    F["Full-space one-point asymptotics and estimates"] --> UPPER
    F --> BOUND
    F --> PATH
    SHIFT --> BULK["BULK · uniform half/full comparison"]
    CROSS --> BULK
    PATH --> BULK
    UPPER --> BULK
    BULK --> T13["Theorem 1.3"]
    LAND["Airy sheet, directed landscape, and Wu's full-space limit"] --> T13
    CROSS --> AVOID["AVOID · boundary-avoiding contribution"]
    PATH --> AVOID
    F --> AVOID
    SHIFT --> TOUCH["TOUCH · boundary-touching contribution"]
    BOUND --> TOUCH
    AVOID --> T14["Theorem 1.4 (a), (b), (c)"]
    TOUCH --> T14
~~~

## Probability, heat kernels, and the coupled SHE

| ID | Obligation and proof route | Needs |
| --- | --- | --- |
| LIMIT | General law and probability limit tools. Cover equal laws via pushforwards, finite-dimensional laws on continuous path spaces, Portmanteau and closed-order limits, convergence in probability and tightness, Slutsky and the continuous mapping theorem, convergence together for coupled fields, and a countable compact exhaustion for $\mathcal D$. Use Mathlib's Prokhorov theorem with finite-dimensional laws to identify weak limits of tight families. | Mathlib weak convergence, topology, and probability measures |
| BROWNIAN | One- and two-sided standard Brownian motions, Brownian bridges with specified endpoints and diffusion coefficient, reflection, the bridge minimum law, scaling, drift and independent increments. Prove the exponential law of $\sup_{z\ge0}(B_z-bz/2)$ and the free-bridge lower-barrier probability used on p. 13. | Mathlib Brownian motion and Gaussian measures |
| NOISE | Space-time white noise on $L^2(\mathbb R^2)$ with Lebesgue covariance. Prove independent restrictions to disjoint time slabs, invariance under translation, reflection, time reversal and time-dependent spatial shear, and use restriction to put all three SHEs on a common noise. | Mathlib Gaussian measures, $L^2$, measure-preserving maps |
| HEAT | Full-line Gaussian, killed half-line and reflected/Robin heat kernels, with semigroup laws and the correct boundary and unit-delta limits. Derive Dirichlet reflection and the Robin local-time formula or an equivalent kernel construction. Prove Gaussian bounds and increment estimates sufficient for the chaos estimates and regularity. | BROWNIAN |
| CHAOS | Construct time-ordered white-noise integrals on disjoint rectangles and extend by isometry. Prove orthogonality across orders, factorial/Gamma bounds for the chain of heat kernels, stochastic Fubini and the splicing identities for products on independent time slabs. | NOISE, HEAT |
| SHE | Equations (2.5)–(2.8), pp. 7–8. Construct the full, Dirichlet, and Robin kernels from the chaos series and prove equivalence to the mild SHE, uniqueness in the chosen class, and measurable versions with the specified delta and boundary behavior. Establish expectation $p^O$, superposition for the Brownian initial data used below, and the boundary-zero extension for Dirichlet. | CHAOS, HEAT |
| REG | Lemma 2.3, p. 11, and Definition 1.1, p. 2. Establish joint continuity in the four endpoints, on the relevant boundary faces as well as the interior. Prove Chapman–Kolmogorov at deterministic intermediate times and the joint versions actually used by the crossing and polymer arguments. Track local Hölder bounds on compact subsets away from $s=t$. | SHE, CHAOS, HEAT, LIMIT |
| POS | Strict positivity of the full and Robin kernels on a common endpoint event for each parameter used, and of the Dirichlet kernel in the interior. Prove mollified Feynman–Kac convergence and control the overlap-weighted second moment by weighted chaos bounds. Derive the Gaussian lower-tail bound used in Gu–Tao Appendix A.3. Make the inverse moments uniform as $\alpha\uparrow\infty$ on interior compacts using the deterministic Neumann and Dirichlet bounds. Pass to Dirichlet by strong $L^2$ convergence on the common noise. Use sufficiently high inverse moments and local Hölder control on a grid for simultaneous positivity. | SHE, REG, HEAT, BROWNIAN |
| SYM | Kernel transformation laws in the required joint versions. Common space/time translations for the full kernel, time translation for the half-space kernels, full-space reflection and time reversal, independence on disjoint time slabs, and the parabolic shear correction. In particular prove the drift-shift formula after integrating against independent Brownian initial data, with the full quadratic and linear terms. | NOISE, SHE, REG, POS, LIMIT |

Sources for this layer include the manuscript's [AKQ14b][akq], [Parekh][par], [Alberts–Janjigian–Rassoul-Agha–Seppäläinen][ajras], and [Gu–Tao, Lemma 2.5, Proposition 2.7 and Appendix A][gt]. Use the corresponding estimates and identifications. The well-posedness results for other initial data classes can stay outside this layer.

### Lean implementation status

The local Lake library `HalfSpaceKPZ` uses the pinned `mathlib4` checkout. Run `lake build +HalfSpaceKPZ:olean` from the project root. The table records the proof coverage of the current Lean declarations.

| ID | Implemented | Status |
| --- | --- | --- |
| LIMIT | Countable compact exhaustion of directed endpoints, Portmanteau for eventually almost-sure closed constraints on varying probability spaces, and simultaneous order from a countable dense set and sample continuity. Continuous-path laws are determined by their finite-dimensional marginals, and Mathlib's Prokhorov theorem gives weak convergence when the laws are tight and the finite-dimensional marginals converge. Both convergence-together theorems allow varying probability spaces. The continuous mapping theorem and Slutsky's theorem are available in Mathlib. | Covered. |
| BROWNIAN | Canonical continuous one-sided Brownian path law, continuous two-sided Brownian motion with independent branches, and almost-sure sublinear growth. Bridge endpoints, mean, covariance, independence from the endpoint, and continuous reflection with the terminal point. The minimum law covers every real barrier and every positive diffusion coefficient. The supremum of $B_z-bz/2$ has exponential law of rate $b$. | Covered. |
| NOISE | Canonical centered Gaussian law indexed by real Lebesgue $L^2$, first-integral isometry, independent restrictions on disjoint sets, joint reindexing laws for Lebesgue-preserving maps, and zero-extension restriction on the common noise space. | Covered. |
| HEAT | Full-space, Dirichlet, Neumann, and Robin formulas, semigroups, and weak unit-delta limits. The full-space, Dirichlet, and Robin formulas solve the differential heat equation with coefficient $1/2$. The Robin formula satisfies the inward Robin derivative and the reflection identity. Gaussian domination holds on bounded time intervals, and the spatial and temporal increment bounds include the wall for all half-line kernels. Integrated heat-chain bounds allow different terminal times. The deterministic full-space shear factor and the Neumann-to-Robin ratio bound are proved. | Covered. |
| CHAOS | $L^2$ products on arbitrary ordered time intervals, density and compatible isometric extension on the ordered simplex, and orthogonality across orders. The Gamma formula gives the exact full-space product-measure square integral, also with an extra power of the final gap, and summable half-line bounds. Wiener integration commutes with Bochner integration, and time-cut splicing holds for square-integrable ordered tests. The Itô map on square-summable adapted chaos coefficients agrees with predictable products across a cut. Every ordered Wiener integral satisfies an even-moment estimate whose constant grows geometrically with its order. The infinite series has the corresponding $L^p$ bound when the weighted coefficient norms are summable. | Covered. |
| SHE | The three delta-to-delta series converge in $L^2$ on the common noise space, have jointly measurable representatives, and have means equal to the deterministic kernels. The weak $L^2$ unit-delta limits include Robin at the wall. The Dirichlet series vanishes at either wall endpoint. Brownian superposition agrees almost surely with the integral of a jointly measurable version. The mild identity and uniqueness hold in the ordered-chaos class. The field Itô isometry identifies the square-integrable mild integrand with its adapted chaos realization and agrees with elementary predictable products. The one-sided stochastic Robin trace holds after pairing with the mean and with ordered Wiener tests on compact time-separated supports. Those tests are dense in each corresponding half-line time-slab test space. | Covered. |
| REG | Stochastic Chapman–Kolmogorov holds at every fixed deterministic cut and endpoint pair, both in $L^2$ and almost surely for the jointly measurable and continuous versions. Even-moment estimates control the four endpoint parameters together. The three SHE kernels have continuous modifications with local Hölder bounds on a single event, including the Dirichlet and Robin boundary faces. Uniform spatial envelopes on bounded endpoint windows make the composition integral continuous. Chapman–Kolmogorov holds simultaneously for all endpoints and intermediate cuts. | Covered. |
| POS | The normalized finite-time heat-kernel bridge laws extend to a jointly measurable bridge with continuous paths on the open time interval. The mollified Wick bridge average equals the spatially smoothed ordered-chaos series and converges in $L^2$. The weighted chaos estimates control the second moment and the overlap-weighted moment uniformly in the mollification scale. A dimension-independent Gaussian rotation estimate gives inverse moments of every positive integer order. These estimates are uniform for $\alpha\ge 1/2$ on bounded positive time windows with a positive lower bound on the Dirichlet heat kernel, and pass to the Dirichlet limit on the common noise. The grid argument gives strict positivity on one event at all full-line endpoints, all Robin endpoints including the wall, and all interior Dirichlet endpoints. | Covered. |
| SYM | Time translation, time reversal, spatial translation and reflection, and the full-line shear factor hold at every endpoint on one event for each deterministic transformation. The Brownian superposition formula includes the induced drift and the parabolic factor. Continuous kernel fields restricted to pairwise disjoint time slabs are jointly independent, including when different deterministic kernels are used. | Covered. |

## Discrete polymers, intermediate disorder, and shift invariance

| ID | Obligation and proof route | Needs |
| --- | --- | --- |
| LATTICE | Define finite up-right path sums with both endpoint weights included, path weights shared across models, empty and killed cases, and the even endpoint lattice. Construct independent inverse-gamma weights, a quantile coupling monotone in $\alpha$, and the symmetrized environment with *half* diagonal weights. Prove the moment formulas for $\theta_N=\sqrt N+\tfrac12$ and the rescaled bulk and boundary variables. | Mathlib finite paths, product probability, Gamma density and integration |
| RW | Recover (2.13)–(2.14) by counting ordinary $\tfrac12$ steps and forced $0\to1$ steps, then inserting the terminal weight. Derive the killed and reflecting transition formulas and express the boundary tilt as a discrete local-time weight. Track $\sqrt N/2$ for positive endpoints and $\sqrt N$ at a Robin terminal endpoint equal to zero. | LATTICE, HEAT |
| LOCAL | Prove parity-sensitive local limits and discrete Gaussian bounds in all three settings. Establish convergence for arbitrary converging endpoints, including Robin sequences that hit zero for some $N$ and approach it from positive sites for others. In the Robin case justify convergence of the tilted kernel and domination of the tilt. Include the zero-time first leg when a noise mark is the starting vertex. | RW, HEAT, BROWNIAN |
| WEIGHTS | Replace random boundary weights by their means in $L^2$, uniformly along the allowed endpoint sequences. Verify $\sqrt N(1-m_N)\to\alpha-\tfrac12$ and $\operatorname{Var}(X^\alpha)=O(N^{-1/2})$. Prove the required boundary-visit second-moment estimates and the vanishing independent terminal-weight correction. | LATTICE, RW, LOCAL |
| ARRAY | Prove that the discrete chaos integrals built from the *same* bulk triangular array converge jointly to Wiener integrals of one white noise. Start with disjoint time-ordered rectangles and a multivariate Lindeberg CLT, then extend by $L^2$ bounds and chaos-tail truncation. The inverse-gamma bulk weights have bounded fourth moments for large $N$. | LATTICE, CHAOS, LIMIT |
| JOINT | **Theorem 2.1, pp. 8–10.** Prove the walk chaos expansion (2.16)–(2.18), $L^2$ convergence and the summable uniform-in-$N$ bound (2.19). Combine with ARRAY and WEIGHTS. The joint list can mix full, Dirichlet and multiple Robin parameters at different endpoints, and still has one common limit noise. | LOCAL, WEIGHTS, ARRAY, SHE |
| ORDER | Lemma 2.3 inequalities (2.21). Pass the coupled finite lattice order through JOINT. Extend endpoint comparisons to a common event using REG. For the Dirichlet limit as $\alpha\uparrow\infty$, use monotonicity and the heat-kernel expectations, specifying the version and quantifiers required downstream. | LATTICE, JOINT, REG, HEAT, LIMIT |
| FOLD | Equations (5.2)–(5.3), p. 22. Count reflection choices between successive visits to the diagonal. The factor from half diagonal weights leaves one overall factor of two for a diagonal start. Decompose at the first diagonal visit, omitting its weight in the prefix, to prove $Z^{H_\alpha}(p_k;q_k)-Z^D(p_k;q_k)=2Z^S(p_k;q_k^\top)$. Check the case $k=0$ and endpoint weights explicitly. | LATTICE |
| GRSK | Build the finite geometric RSK correspondence for the shapes used here, including the symmetric specialization, multipath partition-function identities, invertibility, geometric type/energy and the log-volume change of variables. Use the multipath identities for the corresponding rectangle and boundary data. | LATTICE, Mathlib real change of variables and finite combinatorics |
| ANCHOR | Lou Theorem 3.1, log-gamma case. Prove the equality of the conditional rectangle boundary-data kernels given the diagonal-square multipath shape, by gRSK and the full/symmetric pushforward densities. Prove the required anchor-plus-exterior decoupling using independence outside the anchor and identify the reflected-box geometry where that independence applies (Lou §3.2, especially Theorem 3.7). | GRSK, LATTICE, LIMIT |
| TOWER | Lou Proposition 3.12(1) and Theorem 3.13 in the homogeneous log-gamma case. Prove the full-space tower shift via the gRSK isometry for the needed crossing rectangles. Transfer it using the anchor conditional law with the anchor held fixed, then take the desired joint one-path marginal. Verify nested intervals for $U_k,V_k$ and the common square $[P,Q]^2$ from p. 23. | ANCHOR, GRSK, LIMIT |
| SHIFT | **Proposition 5.1, pp. 22–23.** Pass (5.5) through JOINT at the parity-correct endpoints, including the boundary start on the shifted side and the displacement $2r$. Finite-dimensional equality plus continuity gives $(\mathcal Z^{H_\alpha}(r,s;r,t)-\mathcal Z^D(r,s;r,t))_{r\ge0}\stackrel d=(\mathcal Z^{H_\alpha}(0,s;2r,t))_{r\ge0}$. Derive the one-point equality used by both roots and strict positivity of the touching contribution at those fixed points. | FOLD, TOWER, JOINT, REG, POS, LIMIT |

For LOCAL, WEIGHTS and ARRAY, the proof inputs are [AKQ14b, §4 and Appendix A][akq], [BC23, §5, including Lemma 5.7 and (5.53)][bc], [CSZ16, §7][csz], and [Wu20, Robin kernel estimates][wu20]. The Robin estimate must cover the manuscript's moving-endpoint formulation. For GRSK, ANCHOR and TOWER, use the positive-temperature specialization of [Lou §2–3][lou] and the relevant full-space [Dauvergne isometry and tower shift][dau]. [Barraquand–Wang §2.1][bw] gives the fold formula.

## Polymer paths and comparison

| ID | Obligation and proof route | Needs |
| --- | --- | --- |
| PATH | Construct the quenched full-space polymer probability kernel on continuous paths with the finite-dimensional densities (4.4), p. 19. Prove consistency, joint measurability as needed, path continuity via increment estimates, and decomposition into independent *conditional path segments* when intermediate locations are fixed. This last statement is at fixed noise and is distinct from independence of the noise in time slabs. | SHE, REG, POS, BROWNIAN, LIMIT |
| DIRPATH | **Lemma 4.3, pp. 19–20.** Use Chapman–Kolmogorov and ORDER on dyadic time grids. First show that the quenched law averaged with weight $\mathcal Z^F(u)$ equals $p^F_{t-s}(x,y)$ times Brownian bridge law, by independence of the noise in the cylinder densities. The bridge minimum has no atom at zero for $x,y>0$. This removes paths with minimum zero from the dyadic comparison and proves $\mathcal Z^D(u)=\mathcal Z^F(u)P^{F,\xi}_u(\min X>0)$. Use conditional path segments for (4.14). | PATH, REG, ORDER, SYM, BROWNIAN |
| CROSS | **Lemma 4.1, pp. 18–19.** Exchange the segments between the first and last meeting vertices of an avoiding path and a touching path. Prove planarity forces both meetings, the exchange is injective, and the product weight is preserved. Choose compatible endpoint lattice approximations with the ordered horizontal rows used in (4.2). Apply JOINT and extend the cross-multiplied inequality by continuity. | LATTICE, JOINT, REG, ORDER, LIMIT |
| TOTAL2 | Robin two-by-two total positivity for same-time start/end pairs, used in (3.23)–(3.24). Reconstruct [GT26, Lemma 5.1][gt], or prove the equivalent crossed-path swap on the lattice and pass the product inequality through JOINT. Track the order of both endpoints and the direction when integrating to the left versus the right of $x$. | LATTICE, JOINT, REG, LIMIT |
| COMP | **Proposition 4.2, pp. 19–21.** Cut the reference bridge at $s,t$. Restrict intermediate locations to $(0,c)$, apply CROSS to the middle ratio and identify the remaining integral by DIRPATH. Prove the simultaneous version over $a,b\ge c$ and $T_1<s<t<T_2$, using a countable dense set and continuity. | CROSS, DIRPATH, REG, POS, ORDER, LIMIT |
| LOGCOMP | **Corollary 4.4, pp. 21–22.** On $p^\xi>0$, bound $H^F-H^D$ by $-\log p^\xi$ and $H^{H_\alpha}-H^D$ by $\log(1+\gamma^\xi/p^\xi)$. Combine the nonnegative differences. Derive measurability of the supremum by continuity and countable approximation. | COMP, POS, ORDER, LIMIT |
| PATHTAIL | The point-to-point long-time bound used in (5.8), (5.9), and (5.16). Reprove Das–Zhu Corollary 3.5 from its two-time increment estimate (Proposition 3.1), dyadic modulus step (Proposition 3.3), and translation/scaling. Trace the numerator of the path-event probability through SHE kernel tail bounds and the denominator through the free-energy lower bound. Deduce that for a centered bridge of duration $u\to\infty$, the quenched probability of leaving a window of radius $m_u u^{2/3}$ tends to zero in probability when $m_u\to\infty$. | PATH, SYM, FTAIL, LIMIT |

Source proofs for polymer construction and continuous versions are [AKQ14a][akq-poly] and [AJRAS26][ajras]. For the path estimate use [Das–Zhu, §3][dz]. For DIRPATH the Brownian bridge identity concerns the weighted average of the quenched polymer law.

## The integrated identity, Brownian stationarity, and half-space Gibbs inputs

The two one-point estimates use the same identity from Das–Serio §9.1. It comes from a *different* discrete law from the tower shift. Establish both laws in their actual environment and endpoint geometry.

| ID | Obligation and proof route | Needs |
| --- | --- | --- |
| WHIT | Establish the Whittaker function and measure facts used by the chosen log-gamma proofs. For the Barraquand–Wang route this includes the integral representations and transforms of the gRSK pushforward densities, the required Whittaker Plancherel identity and integrability/contour justifications. For the stationarity route isolate the specific half-space Whittaker symmetry used by BC23, or prove the needed one-parameter stationarity by a direct gamma algebra argument. | GRSK, LATTICE |
| BWLAW | [Barraquand–Wang Theorem 1.4][bw] in the specialization in [Das–Serio (9.1)][ds]. Match the half-space endpoint sum with the full-space rectangle partition function with one inverse-gamma boundary row. Prove equality of the relevant Laplace transforms and uniqueness for nonnegative laws. Reconstruct the rectangular and trapezoidal formulas and their identification from BW §§2–4. | WHIT, GRSK, LATTICE, LIMIT |
| INIT | Extend intermediate disorder to the windows of initial or terminal points actually used in DS §9.1 and BC23 §4–5. Prove compact-window convergence or a direct integrated convergence statement, with a uniform bound on discarded tails. JOINT supplies finite-dimensional laws. Spatial tightness or a separate integration argument is additional. Account for the parity mesh in converting endpoint sums to integrals. | JOINT, LOCAL, SHE, REG, LIMIT |
| ROW | Split the full-space partition function in BWLAW at its first departure from the exceptional row. Prove the functional CLT for the row log-weights to $B(y)-\alpha y$, with the correct centering and independent bulk. Check the subsequent time/space convention and truncation when the row exit location is unbounded. | LATTICE, INIT, BROWNIAN, LIMIT |
| INTEGRATED | [Das–Serio Proposition 1.3 and §9.1][ds]. Match units and reflect from their negative half-line to the manuscript's positive half-line. For fixed $\alpha\in\mathbb R$, $x\ge0$, $t\ge1$, prove $\int_x^\infty\mathcal Z^{H_\alpha}(0,0;y,t)\,dy\stackrel d=2\int_0^\infty e^{B(z)-\alpha z}\mathcal Z^F(z,0;-x,t)\,dz$. Establish finiteness and removal of spatial truncations using the fixed-time tail or expectation estimates in the proof. Track the factor two from the continuum normalizations and endpoint integration. Apply the pointwise-in-parameters theorem at deterministic parameters that vary with the large-time index. | BWLAW, ROW, INIT, SHE, POS, SYM, LIMIT |
| DSTAT | Discrete stationarity input from [BC23, Theorem 1.8][bc]. Prove the specialization whose stationary increments converge to Brownian drift $-b$. Under the Whittaker route, reconstruct the discrete ratio identities, row evolution and relevant law-preserving symmetry. Under a direct gamma route, establish the invariant product ratio law including the diagonal update and independence from fresh noise. | LATTICE, WHIT |
| STAT | Continuum Brownian increment stationarity from [BC23, Theorems 1.4 and 4.1][bc]. Start the half-space SHE with $e^{W(w)-bw}$ independently of its noise. Prove that the profile $\log P_{-b}(y,t)-\log P_{-b}(0,t)$ has the Brownian-with-drift $-b$ law, for every $b>0$ and time used. Pass DSTAT through the random-initial-data limit and prove joint spatial laws. The random additive height at the wall cancels in all ratios. | DSTAT, INIT, SHE, POS, BROWNIAN, LIMIT |
| HGDIS | Construct the relevant fixed-time half-space log-gamma Gibbs ensemble and identify its top line. Prove the density from symmetric gRSK/half-space Whittaker data, its conditional law on blocks of curves, and the soft-interaction and boundary factors. This is the construction underlying the Das–Serio input. | GRSK, WHIT, LATTICE |
| HGIBBS | For each $\alpha\in\mathbb R$ and $t\ge1$, prove the [Das–Serio Theorem 1.2 and Lemma 5.4(b)][ds] input. Take the intermediate-disorder limit of HGDIS using log-gamma walk/bridge invariance, tightness at fixed continuum time, and convergence of the resampling densities. Obtain a top curve with the half-space KPZ law and the two-sided conditional resampling at interior stopping domains. Prove the monotone comparison to a free bridge by lowering the lower neighbor, as in their Lemma 4.13 and the continuum construction. | HGDIS, INIT, SHE, REG, POS, BROWNIAN, LIMIT |

The line-ensemble sources for HGDIS and HGIBBS are [Barraquand–Corwin–Das, half-space log-gamma Gibbs construction][bcd] and [Das–Serio §§2, 4–8][ds]. The needed continuum result here is the finite-$t$ resampling law at a moving window. Later large-time convergence of the entire half-space ensemble does not enter the proof of the two roots.

## Full-space one-point inputs and the manuscript's §3

| ID | Obligation and proof route | Needs |
| --- | --- | --- |
| TW | Define the canonical GUE Tracy–Widom probability law via the Airy kernel Fredholm determinant and prove that it is a probability law. Develop the determinant series, kernel estimates and convergence tools required by the selected formulas. | Mathlib probability laws, real/complex integration and finite determinants |
| ASEP | Construct the exclusion process and its height/current with step data. Prove the needed transition/particle formulas and the Fredholm reorganization from the [Tracy–Widom step-ASEP calculation][tw-asep]. Include the Bernoulli-step versions only if taking the CQ formula route. | Mathlib Markov and Poisson constructions, complex integration and determinants |
| WASEP | Prove the weak-asymmetry limit after the microscopic Hopf–Cole transform, with the delta initial condition of ACQ. Identify its martingale limit with the SHE in this project, including the normalization of mass, noise and time. Include the half-Brownian initial-data specialization if using CQ. | ASEP, SHE, NOISE, LIMIT |
| ACQFORM | Reconstruct the [Amir–Corwin–Quastel][acq] finite-time law from the ASEP Fredholm formula. Justify the weak-asymmetry contour estimates, interchange of limits and determinant operations, and the match to the WASEP height. | ASEP, WASEP, TW, LIMIT |
| ACQ | Full-space narrow-wedge one-point limit $u^{-1/3}[H^F(0,0;0,u)+u/24]\Rightarrow 2^{-1/3}\mathrm{TW}_{\mathrm{GUE}}$. Pass the continuum crossover expression to the Airy determinant, with tightness and uniqueness of the limiting law. | ACQFORM, TW, LIMIT |
| FTAIL | Uniform long-time one-point upper and lower tails of the centered, scaled full-space narrow-wedge height, including the ranges used by the cited path and line-ensemble proofs. Extend to other endpoints by the parabolic shift. Reconstruct the quantitative estimates invoked by [CGH21][cgh] and [DZ24b][dz], including the relevant [Corwin–Ghosal tail bounds][cg-tail], or prove a substitute with the needed ranges. | ACQFORM, SYM, LIMIT |
| FGIBBS | Entire full-space KPZ line ensemble at a fixed time, with top curve the same full-space SHE height and soft Brownian Gibbs resampling. [Corwin–Hammond][ch-kpz] construct it using O'Connell–Yor polymer/Toda, a semi-discrete-to-SHE limit, one-point bounds and tightness. Prove the Gibbs and comparison tools needed for spatial increments and upper envelopes. | SHE, REG, POS, FTAIL, BROWNIAN, LIMIT |
| FMOD | [CGH21, Theorem 1.3 and Proposition 4.2][cgh]. Prove the scaled spatial modulus near zero for the full-space narrow-wedge profile and upper tightness of its supremum on the half-line, keeping the parabolic correction explicit. For the landscape branch retain the compact-uniform increment bounds used in Wu Proposition 5.3. | FGIBBS, FTAIL, SYM, LIMIT |
| CQ | Upper and lower tightness of $u^{-1/3}[\log\int_0^\infty e^{B(z)}\mathcal Z^F(z,0;0,u)\,dz+u/24]$. The manuscript cites [Corwin–Quastel, Corollary 8][cq]. For its formula route, use Bernoulli-step ASEP and convergence to half-Brownian initial data independent of white noise, then prove the Airy-crossover Fredholm limit. Reflect for the other half-line. Only tightness is consumed by the manuscript. | ASEP, WASEP, TW, SHE, SYM, BROWNIAN, LIMIT |
| UINT | **Lemma 3.4, pp. 13–14.** For each bounded deterministic $z_u$, apply INTEGRATED and the drift-shift identity with $\lambda=(\mu_u+x_u+z_u)u^{-1/3}$. Show $\lambda u^{1/3}\to\infty$. Split the integral at $\sqrt{u/\lambda}$. On the first part, use scaled Brownian and KPZ moduli on a shrinking spatial interval. On the second part, reserve half of the tilt and bound the remaining Brownian-drift supremum and KPZ supremum. Deduce (3.12) and the GUE limit with the stated affine and parabolic terms. | INTEGRATED, SYM, FMOD, ACQ, BROWNIAN, LIMIT |
| UWIN | **Lemma 3.3, pp. 12, 15.** Put $r_u=x_u^{-1/2}$. Rewrite the integrated height as the weighted tail integral of $e^{u^{1/3}V_u(y)}$. UINT at $z$ and $z+r_u$ makes their difference tight, whereas $x_ur_u\to\infty$. Bound the mass on the short interval above and below by its extremes to get (3.3)–(3.4). | UINT, LIMIT |
| UPPER | **Proposition 3.2, pp. 11–13.** Apply UWIN at $z=0,1$. The last point in the second window exceeding the lower threshold defines a stopping domain. Prove exterior measurability, apply HGIBBS and compare to a free Brownian bridge with the required endpoint values, giving (3.7)–(3.8). Deduce upper tightness under Assumption 3.1, with a fixed eventual ratio bound strictly less than one and no upper growth bound on $x_u$. | UWIN, HGIBBS, BROWNIAN, LIMIT |
| BINT | Proposition 3.5, integrated step (3.20)–(3.22), p. 16. Set $a=bu-x>0$, shear to the maximizer of the deterministic quadratic and isolate $B(a)$. Bound the remaining integral between the positive-half integral and the sum of the positive and negative half integrals, using CQ. Since $a\ge\eta bu$ and $bu^{1/3}\to\infty$, the $O_{\mathbb P}(u^{1/3})$ remainder is $o_{\mathbb P}(\sqrt a)$. The centered normal term is $B(a)/\sqrt a$. | INTEGRATED, SYM, CQ, BROWNIAN, LIMIT |
| BRATIO | Proposition 3.5, comparison steps (3.23)–(3.28), pp. 16–17. Integrate TOTAL2 against the independent stationary initial profile. Put $\ell=(1+b)^{-1}$ and use STAT to turn the two stationary ratios into Brownian integrals on $[0,\infty)$ and $[0,\ell]$. Bound the logarithms using Brownian suprema, $b\ell\le1$, and the exponential supremum law. Prove $o_{\mathbb P}(\sqrt{bu-x})$ under the full moving-$b$ hypotheses. | TOTAL2, STAT, SHE, POS, BROWNIAN, LIMIT |
| BOUND | **Proposition 3.5, pp. 16–17.** Squeeze the point height between the integrated heights at $x$ and $x-\ell$, with the BRATIO errors. Show the shifts of the centering and standard deviation are negligible. Justify the distributional squeeze through CDF inequalities even though the integrated variables and errors can be dependent. Obtain the point-height normal limit for any $x\to\infty$, $bu^{1/3}\to\infty$, $x\le(1-\eta)bu$. | BINT, BRATIO, LIMIT |

## Full-space KPZ to the directed landscape

FULL4 is a separate formalization project. A limiting Airy process at one spatial point, an Airy sheet at one time interval, and a four-parameter landscape are three different convergence statements.

| ID | Obligation and proof route | Needs |
| --- | --- | --- |
| AIRY | Construct the canonically normalized parabolic Airy line ensemble. The source route uses the extended Airy determinantal process, Brownian/Dyson edge convergence and Brownian Gibbs resampling. Prove the continuous version and first-line normalization $\mathcal A_2(x)-x^2$ in the target scaling. Identify the top one-point law at zero with TW via the Airy kernel gap probability. | TW, BROWNIAN, LIMIT |
| AIRYSHEET | [DOV §§6, 8–9][dov]. Build Brownian last-passage and its multi-path/line-ensemble representation. Establish the high-line estimates (including the Theorem 6.3 input to Wu), tightness and stabilization of the last-passage differences. Prove existence, joint coupling with AIRY, and uniqueness in law of the two-variable Airy sheet with the source characterization, including spatial shift invariance. Establish the parabolic bounds used for composition over all intermediate locations. | AIRY, BROWNIAN, LIMIT |
| LANDSCAPE | [DOV §10][dov]. Construct scaled independent Airy sheets on time slabs, prove consistency via the metric composition law, extend from a countable dense set of endpoints, and prove existence and uniqueness *in law* with the three properties of Definition 1.2 in this manuscript. Include the measurability and finiteness of the supremum over the intermediate spatial location. | AIRYSHEET, LIMIT |
| OY | [Wu26 §§2–4][wu26]. Define the O'Connell–Yor semi-discrete paths, multi-path partition functions and geometric transforms. Prove the intermediate-disorder and coupling results for the line ensemble and sheet, including the needed Nica multilayer convergence and the identification with the SHE kernel. Establish the path decomposition and comparison inequalities linking sheet increments to ensemble increments. | FGIBBS, SHE, REG, BROWNIAN, LIMIT |
| FIXMARG | The fixed-point input to [Wu26 Proposition 5.1][wu26]. Prove the needed convergence of the full-space KPZ narrow-wedge spatial profile using a selected route from [Quastel–Sarkar][qs] or [Virág][virag]. Construct the fixed-point marginal used by that route and identify it with the AIRY top line in the same units. For Quastel–Sarkar, the source chain includes the TASEP construction of the fixed point and the needed KPZ/exclusion comparison. For Virág, trace the semi-discrete polymer and criteria for convergence of the associated variational transforms. Audit the source prerequisites of the selected route. | AIRY, SHE, SYM, LIMIT |
| GIBBSLIMIT | Prove tightness of the scaled full-space KPZ line ensemble and limit preservation of the Brownian Gibbs property with the required ordering. Formalize the uniqueness or characterization step for the parabolic Airy ensemble used in Wu Proposition 5.1. Use the relevant statements of [Dimitrov–Matetski][dm] and [Aggarwal–Huang][ah], with their exact characterization hypotheses verified for the subsequential limit. | FGIBBS, AIRY, FTAIL, BROWNIAN, LIMIT |
| FLINE | [Wu26 Proposition 5.1][wu26]. Identify every subsequential ensemble limit with AIRY using FIXMARG and GIBBSLIMIT. Prove convergence in the topology of local uniform convergence on each finite set of lines. | FIXMARG, GIBBSLIMIT, AIRY, LIMIT |
| SHEET | [Wu26 Theorem 1.7, Propositions 5.3–5.7][wu26]. Prove compact-open tightness of the scaled two-endpoint field. Use the joint coupling with FLINE, the OY comparison inequalities, and the high-line asymptotic estimates from AIRYSHEET to identify subsequential increments and the field with the Airy sheet law. | OY, FLINE, AIRYSHEET, ACQ, FMOD, SYM, LIMIT |
| TMOD | [Das–Ghosal Propositions 5.1–5.2][dg] and [Wu26 Proposition 6.3 and Appendix][wu26]. Prove the needed scaled temporal increment estimates, using kernel composition, spatial bounds and one-point tails at the appropriate durations. Combine spatial, temporal and symmetry estimates for all four endpoints on compacts separated from $s=t$. | REG, FTAIL, FGIBBS, FMOD, SYM, LIMIT |
| MAXCOMP | [Wu26 Lemma 6.1][wu26]. Pass Chapman–Kolmogorov to max composition on finite time sets. Prove the compact Laplace principle and the spatial tail estimates needed to remove the compact truncation. Transport disjoint-time independence and the duration-scaled sheet laws to the limit, then use the LANDSCAPE characterization to identify the joint law. | SHEET, REG, SYM, FTAIL, FMOD, AIRYSHEET, LANDSCAPE, LIMIT |
| FULL4 | [Wu26 Theorem 1.6 and Proposition 6.2][wu26]. Prove four-parameter compact-open tightness using TMOD and an anchor marginal. Identify all subsequential limits by MAXCOMP and their restrictions to a countable determining family. Match $2^{1/3}T^{2/3}$ in space, $2^{1/3}T^{-1/3}$ in height, and centering $T(t-s)/24$. | TMOD, MAXCOMP, SHEET, LANDSCAPE, ACQ, LIMIT |

Primary sources for the upstream ensemble branch include [Corwin–Hammond on Airy line ensembles][ch-airy], [Corwin–Hammond on the KPZ line ensemble][ch-kpz], and the proofs and references attached to [Wu26, Proposition 5.1][wu26]. The table expands the main transitive proof blocks. Individual source lemmas inside these blocks still need to be traced when choosing the exact derivation.

## Assemble the manuscript theorems

| ID | Obligation and proof route | Needs |
| --- | --- | --- |
| BULK | Proof of T13, pp. 23–24. For a given compact choose $B>1$, reference $r=\beta_TT^{2/3}/2$, strip upper wall $3\beta_TT^{2/3}/4$, and reference times $\pm(B+1)T$. Check every rescaled endpoint is in COMP's comparison region eventually. PATHTAIL gives $p^\xi\to1$. SHIFT and UPPER applied at duration $2(B+1)T$ give the upper touching bound in (5.10), first replacing $\alpha_T$ by $\min(\alpha_T,0)$ via ORDER. The full-space lower bound from ACQ gives (5.11). Their ratio tends to zero by the $-\beta_T^2T^{1/3}/[4(B+1)]$ term in (5.12). Use LOGCOMP to get (5.13) on the whole compact. | SHIFT, UPPER, PATHTAIL, ACQ, ORDER, LOGCOMP, SYM, LIMIT |
| AVOID | Proof of T14, (5.15)–(5.16), p. 24. Define $A_T=T^{-1/3}[\log\mathcal Z^D(d_T,0;d_T,Tt)+Tt/24]$. DIRPATH and PATHTAIL imply $\mathcal Z^D/\mathcal Z^F\to1$ in probability. Prove this along any deterministic $t_T\to t_\ast\in(0,\infty)$ since the scaled wall distance is $\beta_T/t_T^{2/3}$. ACQ and translation then give $A_T\Rightarrow(t_\ast/2)^{1/3}\mathrm{TW}_{\mathrm{GUE}}$. | DIRPATH, PATHTAIL, POS, ACQ, SYM, LIMIT |
| TOUCH | Proof of T14, (5.18), p. 25. Define $B_T(c)$ by taking the log of $\mathcal Z^{H_{-c\beta_TT^{-1/3}}}-\mathcal Z^D$ with the same centering/scaling as $A_T$. Use SHIFT to replace its law by a wall-start kernel ending at $2d_T$. Apply BOUND with $u=Tt_T$, $x=2d_T$ and $b=c\beta_TT^{-1/3}$ in the stated parameter range $t_T\ge3/c$. This gives centering $\tfrac c2(ct_T-4)\beta_T^2$ and scale $\sqrt{(ct_T-2)\beta_T}$. Prove the monotonicity of $B_T(c)$ in $c$ separately using ORDER. | SHIFT, BOUND, ORDER, POS, SYM, LIMIT |
| MIX | Prove the pointwise log-sum inequality (5.17), $0\le X_T-\max(A_T,B_T(c))\le T^{-1/3}\log 2$. It is a pathwise relation for the two contributions in the original common environment. Use the law identity only for their marginal analysis. | SHE, ORDER, SHIFT, POS |

- **T13.** Translate the spatial window in the full-space comparison field back to zero in law, apply FULL4, and use BULK and compact-open Slutsky. This step needs the joint comparison in the same noise for each $T$.
- **T14A.** Choose $c'$ with $\max(c,3/t)<c'<4/t$. TOUCH at $c'$ gives $B_T(c')/\beta_T^2\to c'(c't-4)/2<0$ in probability. ORDER transfers $B_T(c)\to-\infty$. This lets AVOID determine the limit via MIX.
- **T14B.** TOUCH gives $B_T(c)/\beta_T^2\to c(ct-4)/2>0$. AVOID is tight, so the touching term wins in probability. MIX and Slutsky give the normal law and divergence.
- **T14C.** With $t_T\to4/c$, the AVOID estimate gives $A_T/\sqrt{2\beta_T}\to0$ in probability. The TOUCH centering divided by $\sqrt{2\beta_T}$ tends to $c^2\kappa/(2\sqrt2)$, and the ratio of the Gaussian scale to $\sqrt{2\beta_T}$ tends to one. Apply continuity of max after Slutsky. The maximum has an atom at zero. No independence of the two contributions is needed.

The sharpness claim following T13 can be recovered as a corollary of T14B and ORDER. If $(-\mu_T)^+/\beta_T$ fails to converge to zero, choose a subsequence with $\mu_T\le-c\beta_T$. For fixed $t>4/c$, the marginal at $(0,0;0,t)$ diverges to positive infinity in probability. This corollary is downstream of the requested roots.

## Choices that could shorten the proof

These are alternatives to named routes in the graph. Each suggested replacement has its own proof obligations.

- **Use one-point shift invariance for both roots.** The assembly uses SHIFT only at deterministic $r,s,t,\alpha$. Restrict the discrete law to one rectangle and one anchor, and prove a one-point limit. Keep the full TOWER and process-equality steps if also targeting Proposition 5.1 as stated. The conditional log-gamma identity and the boundary-start continuum limit are still needed on this route.
- **Keep the comparison cross-multiplied.** For the main T13 route, extend §4's comparison by applying continuity to
  $p^\xi\mathcal Z^F(u)M^O(e)\le M^O(u)\mathcal Z^D(e)$
  with $M^O=\mathcal Z^O-\mathcal Z^D$. For $O=F$, use $M^F(u)\le(1-p^\xi)\mathcal Z^F(u)$ to obtain $\mathcal Z^D(e)\ge p^\xi\mathcal Z^F(e)$ simultaneously. On $p^\xi>0$ this supplies the positive denominator needed for LOGCOMP. This removes the separate simultaneous Dirichlet-positivity argument from that route, while retaining the other kernel positivity and fixed-point facts needed elsewhere. Proving Lemma 2.3 in its full stated form still requires its own positivity argument.
- **Derive the half-Brownian tightness from inputs already needed for T13.** Set $h_u(v)=u^{-1/3}[H^F(u^{2/3}v,0;0,u)+u/24]$ and $B_u(v)=u^{-1/3}B(u^{2/3}v)$. FMOD via [CGH Proposition 4.2][cgh] gives upper tightness of $\sup_v(h_u(v)+a v^2)$ for $0<a<1/2$. Bound $B_u(v)\le\sup_{w\ge0}(B_u(w)-aw^2/2)+a v^2/2$ and integrate the remaining Gaussian weight. For the lower bound restrict the scaled integral to $[0,1]$, where the Brownian minimum, the KPZ increment modulus and the height at zero give a tight lower bound. The Jacobian contributes only $O(\log u)$. This proves the tightness consumed by BINT from FMOD, ACQ, SYM and BROWNIAN and can replace the CQ formula branch.
- **Use a weaker long-time path estimate if available.** For PATHTAIL, tightness in the annealed law of the equal-endpoint rescaled polymer supremum is enough by Markov's inequality. The root proofs use the resulting convergence to zero of the quenched mass outside windows with diverging rescaled radius.
- **Avoid circular shortcuts.** Extracting ACQ's one-point limit from FULL4 is only a substitute if a chosen proof of FULL4 and its auxiliary estimates no longer depend on ACQ. The Wu route above uses ACQ for tightness and has other inputs built from full-space narrow-wedge estimates. Similarly, using the Airy marginal of the landscape does not by itself prove the determinant identification needed on a separate one-point branch.

The half-space directed landscape, its conjectured SHE scaling limit near the wall, and the half-space depinning laws cited in the introduction are outside the graph unless a later alternative proof actually consumes them.

## Mathlib starting points and order of work

The local checkout contains the following candidate foundations. These are module-level checks. Matching exact lemma signatures, and proving any missing specialization, remains part of the project.

| Work | Mathlib starting point |
| --- | --- |
| Continuous Brownian motion and Gaussian covariance/independence | `Mathlib.Probability.BrownianMotion.Basic`, `Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic`, Kolmogorov extension and continuity |
| Quenched kernels, conditioning and product measures | `Mathlib.Probability.Kernel.CondDistrib`, the `Kernel/Disintegration` and `Kernel/IonescuTulcea` modules |
| Weak/probability convergence and compactness | `Mathlib.MeasureTheory.Function.ConvergenceInDistribution`, `Mathlib.MeasureTheory.Function.ConvergenceInMeasure`, `Mathlib.MeasureTheory.Measure.Prokhorov`, spaces of continuous maps |
| Inverse-gamma weights, Gaussian estimates and CLTs | `Mathlib.Probability.Distributions.Gamma`, Gamma functions/integrals, `Mathlib.Probability.CentralLimitTheorem`. Check the additional forms for triangular arrays and functional convergence. |

1. **Pin the statement and basic objects.** Resolve the expanding-domain formulation and normalize the white noise, heat kernels, Tracy–Widom law and landscape. Organize early proofs around LIMIT, BROWNIAN and LATTICE.
2. **Build the common models.** Prove SHE, REG and the required positivity, then JOINT. In parallel as mathematical workstreams, prove the finite path swaps and the discrete gRSK/anchor identities. JOINT plus the discrete inputs unlocks SHIFT and the continuum crossing lemmas.
3. **Build the one-point and path inputs.** Work on INTEGRATED, STAT and the quantitative full-space estimates. UPPER needs the half-space Gibbs branch. BOUND instead needs stationary Brownian increments and half-Brownian tightness. AVOID, TOUCH and MIX give a natural first end-to-end milestone for T14.
4. **Build the full-space landscape branch for T13.** AIRY, AIRYSHEET and LANDSCAPE supply the target law. OY, FLINE, SHEET, TMOD and MAXCOMP supply the convergence. Combine FULL4 with the half-space comparison in BULK.
5. **Verify closure for both roots.** Check the exact source-facing declarations and all imports, including the dependencies of every result attributed to another paper. The finished dependency closure should contain no unproved literature inputs, project axioms or `sorry`. The five existing top-level Lean files were left outside this assessment of proof status.

[acq]: https://arxiv.org/abs/1003.0443
[ajras]: https://arxiv.org/abs/2208.11255
[akq]: https://arxiv.org/abs/1202.4398
[akq-poly]: https://arxiv.org/abs/1202.4403
[ah]: https://arxiv.org/abs/2308.11908
[bc]: https://arxiv.org/abs/2203.11037
[bcd]: https://arxiv.org/abs/2310.10019
[bw]: https://arxiv.org/abs/2108.08737
[cg-tail]: https://arxiv.org/abs/1802.03273
[cgh]: https://arxiv.org/abs/1907.09317
[ch-airy]: https://arxiv.org/abs/1108.2291
[ch-kpz]: https://arxiv.org/abs/1312.2600
[cq]: https://arxiv.org/abs/1006.1338
[csz]: https://arxiv.org/abs/1312.3357
[dau]: https://arxiv.org/abs/2002.09459
[dg]: https://arxiv.org/abs/2101.00730
[dm]: https://arxiv.org/abs/2002.00684
[dov]: https://arxiv.org/abs/1812.00309
[ds]: https://arxiv.org/html/2506.07939v2
[dz]: https://arxiv.org/abs/2205.05670
[gt]: https://arxiv.org/abs/2410.01653
[lou]: https://arxiv.org/abs/2610.37694
[par]: https://arxiv.org/abs/1901.09449
[qs]: https://arxiv.org/abs/2008.06584
[tw-asep]: https://arxiv.org/abs/0807.1713
[virag]: https://arxiv.org/abs/2008.07241
[wu20]: https://arxiv.org/abs/1804.09815
[wu26]: https://arxiv.org/abs/2301.00547

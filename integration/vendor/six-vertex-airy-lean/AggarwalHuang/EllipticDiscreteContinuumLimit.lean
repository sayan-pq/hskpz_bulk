import AggarwalHuang.EllipticDiscreteHoleFilling
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum limit of discrete inverse-height solutions (`C^{1,α}_{loc} ∩ W^{2,2}_{loc}`)

This module bridges the discrete Widman hole-filling / discrete Morrey estimates
(`EllipticDiscreteHoleFilling`) to the continuum Campanato Schauder theory:
1. Elementary diagonal extraction (`exists_subseq_tendsto_of_bdd`), Arzelà–Ascoli
   for uniformly bounded equicontinuous sequences on compact rectangles, and
   weak sequential compactness in any separable real Hilbert space (via
   `InnerProductSpace.toDual`, with zero `WeakSpace` topology boilerplate).
2. Piecewise-bilinear and piecewise-constant grid embeddings on `[t₁, t₂] × [y₁, y₂]`.
3. Definition of `IsWeakDivElliptic` and passage from a dyadic sequence of
   discrete solutions `discEL ht_k hy_k u_k = 0` with uniform gradient bounds
   to a continuum solution `F ∈ C^0(R) ∩ C^{1,α}_{loc}(R°)` whose partial
   derivatives `F_t, F_y ∈ C^{0,α}_{loc}(R°) ∩ W^{1,2}_{loc}(R°)` solve
   `div(diag(1, π² F_y⁻⁴) ∇w) = 0` weakly on `R°`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace

noncomputable section

/-! ### Part 1: Diagonal extraction, Arzelà–Ascoli, and Separable Hilbert Weak Compactness -/

/-- Cantor diagonal extraction for a countable family of bounded real sequences:
if `x : ℕ → ℕ → ℝ` satisfies `∀ j, ∃ B, ∀ n, |x j n| ≤ B`, then there exists
a strictly increasing subsequence `φ : ℕ → ℕ` along which `n ↦ x j (φ n)` converges
for every `j : ℕ`. -/
theorem exists_subseq_tendsto_of_bdd (x : ℕ → ℕ → ℝ)
    (hBdd : ∀ j : ℕ, ∃ B : ℝ, ∀ n : ℕ, |x j n| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, ∃ L : ℝ, Tendsto (fun n => x j (φ n)) atTop (𝓝 L) := by
  -- Step 1: inductively build nested strictly increasing subsequences `ψ k`
  -- such that `ψ (k + 1)` is a subsequence of `ψ k` and `x k ∘ ψ (k + 1)` converges.
  have hStep : ∀ (k : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ L : ℝ, Tendsto (fun n => x k (σ (τ n))) atTop (𝓝 L) := by
    intro k σ _
    obtain ⟨B, hB⟩ := hBdd k
    have hMem : ∀ n, x k (σ n) ∈ Icc (-B) B := fun n => abs_le.mp (hB (σ n))
    obtain ⟨L, _, τ, hτMono, hτLim⟩ := isCompact_Icc.tendsto_subseq hMem
    exact ⟨τ, hτMono, L, hτLim⟩
  choose stepSub stepMono stepLim using hStep
  -- Build a recursive tower `tower k : {σ : ℕ → ℕ // StrictMono σ}`
  let tower : ℕ → {σ : ℕ → ℕ // StrictMono σ} := fun k =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun m acc => ⟨acc.1 ∘ stepSub m acc.1 acc.2, acc.2.comp (stepMono m acc.1 acc.2)⟩) k
  have hTowerSub : ∀ k m : ℕ, k ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (tower m).1 = (tower k).1 ∘ ρ := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => exact ⟨id, strictMono_id, by simp⟩
    | succ d ih =>
      obtain ⟨ρ, hρMono, hρEq⟩ := ih (Nat.le_add_right k d)
      refine ⟨ρ ∘ stepSub (k + d) (tower (k + d)).1 (tower (k + d)).2,
        hρMono.comp (stepMono (k + d) (tower (k + d)).1 (tower (k + d)).2), ?_⟩
      change (tower (k + d)).1 ∘ stepSub (k + d) (tower (k + d)).1 (tower (k + d)).2 = _
      funext n
      exact congrArg (fun f => f (stepSub (k + d) (tower (k + d)).1 (tower (k + d)).2 n)) hρEq
  have hTowerLim (j : ℕ) : ∃ L : ℝ, Tendsto (fun n => x j ((tower (j + 1)).1 n)) atTop (𝓝 L) :=
    stepLim j (tower j).1 (tower j).2
  let φ : ℕ → ℕ := fun n => (tower n).1 n
  have hφMono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨ρ, hρMono, hρEq⟩ := hTowerSub n (n + 1) (Nat.le_succ n)
    have hLe : n ≤ ρ n := hρMono.id_le n
    have hLt : n < ρ (n + 1) := lt_of_le_of_lt hLe (hρMono (Nat.lt_succ_self n))
    change (tower n).1 n < (tower (n + 1)).1 (n + 1)
    rw [hρEq, Function.comp_apply]
    exact (tower n).2 hLt
  refine ⟨φ, hφMono, fun j => ?_⟩
  obtain ⟨L, hL⟩ := hTowerLim j
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨max N (j + 1), fun n hn => ?_⟩
  have hj1 : j + 1 ≤ n := (le_max_right N (j + 1)).trans hn
  obtain ⟨ρ, hρMono, hρEq⟩ := hTowerSub (j + 1) n hj1
  have hρn : N ≤ ρ n := ((le_max_left N (j + 1)).trans hn).trans (hρMono.id_le n)
  change dist (x j ((tower n).1 n)) L < ε
  rw [hρEq, Function.comp_apply]
  exact hN (ρ n) hρn

/-- Weak sequential compactness in any real Hilbert space (using
`Submodule.orthogonalProjection` onto the closed span of `{u n}`, `InnerProductSpace.toDual`,
and diagonal extraction — zero weak-topology or separability boilerplate). -/
theorem exists_weak_hilbert_subseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℕ → H) {M : ℝ} (hM : 0 ≤ M) (hBdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : H), StrictMono φ ∧ ‖g‖ ≤ M ∧
      ∀ v : H, Tendsto (fun n => ⟪v, u (φ n)⟫_ℝ) atTop (𝓝 ⟪v, g⟫_ℝ) := by
  have hCoordBdd (j : ℕ) : ∃ B : ℝ, ∀ n : ℕ, |⟪u j, u n⟫_ℝ| ≤ B :=
    ⟨M * M, fun n => (abs_real_inner_le_norm (u j) (u n)).trans
      (mul_le_mul (hBdd j) (hBdd n) (norm_nonneg _) hM)⟩
  obtain ⟨φ, hφMono, hφLim⟩ := exists_subseq_tendsto_of_bdd (fun j n => ⟪u j, u n⟫_ℝ) hCoordBdd
  let S₀ : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  let S : Submodule ℝ H := S₀.topologicalClosure
  haveI : CompleteSpace S := S₀.isClosed_topologicalClosure.completeSpace_coe
  have hSpanConv (w : H) (hw : w ∈ S₀) : ∃ L : ℝ, Tendsto (fun n => ⟪w, u (φ n)⟫_ℝ) atTop (𝓝 L) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩; exact hφLim j
    · exact ⟨0, by simp only [inner_zero_left]; exact tendsto_const_nhds⟩
    · rintro x y _ _ ⟨Lx, hLx⟩ ⟨Ly, hLy⟩
      exact ⟨Lx + Ly, by simpa only [inner_add_left] using hLx.add hLy⟩
    · rintro c x _ ⟨Lx, hLx⟩
      exact ⟨c * Lx, by simpa only [real_inner_smul_left] using hLx.const_mul c⟩
  have hClosConv (w : H) (hw : w ∈ S) : ∃ L : ℝ, Tendsto (fun n => ⟪w, u (φ n)⟫_ℝ) atTop (𝓝 L) := by
    suffices hC : CauchySeq (fun n => ⟪w, u (φ n)⟫_ℝ) from cauchySeq_tendsto_of_complete hC
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (3 * (M + 1))
    have hδPos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨w₀, hw₀S, hw₀Dist⟩ := Metric.mem_closure_iff.mp hw δ hδPos
    obtain ⟨L₀, hL₀⟩ := hSpanConv w₀ hw₀S
    rw [Metric.tendsto_atTop] at hL₀
    obtain ⟨N, hN⟩ := hL₀ (ε / 6) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : |⟪w - w₀, u (φ m)⟫_ℝ| ≤ δ * M := by
      have hCS := abs_real_inner_le_norm (w - w₀) (u (φ m))
      have hNorm : ‖w - w₀‖ < δ := by rwa [← dist_eq_norm]
      exact hCS.trans (mul_le_mul hNorm.le (hBdd (φ m)) (norm_nonneg _) hδPos.le)
    have h2 : |⟪w - w₀, u (φ n)⟫_ℝ| ≤ δ * M := by
      have hCS := abs_real_inner_le_norm (w - w₀) (u (φ n))
      have hNorm : ‖w - w₀‖ < δ := by rwa [← dist_eq_norm]
      exact hCS.trans (mul_le_mul hNorm.le (hBdd (φ n)) (norm_nonneg _) hδPos.le)
    have h3 : |⟪w₀, u (φ m)⟫_ℝ - ⟪w₀, u (φ n)⟫_ℝ| < ε / 3 := by
      have hm1 := hN m hm
      have hn1 := hN n hn
      rw [Real.dist_eq] at hm1 hn1
      have hTri := abs_sub_le (⟪w₀, u (φ m)⟫_ℝ) L₀ (⟪w₀, u (φ n)⟫_ℝ)
      rw [abs_sub_comm L₀ (⟪w₀, u (φ n)⟫_ℝ)] at hTri
      linarith only [hTri, hm1, hn1]
    have hSplit : ⟪w, u (φ m)⟫_ℝ - ⟪w, u (φ n)⟫_ℝ =
        ⟪w - w₀, u (φ m)⟫_ℝ + (⟪w₀, u (φ m)⟫_ℝ - ⟪w₀, u (φ n)⟫_ℝ) - ⟪w - w₀, u (φ n)⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [hSplit]
    have hTri1 := abs_sub (⟪w - w₀, u (φ m)⟫_ℝ + (⟪w₀, u (φ m)⟫_ℝ - ⟪w₀, u (φ n)⟫_ℝ)) ⟪w - w₀, u (φ n)⟫_ℝ
    have hTri2 := abs_add_le ⟪w - w₀, u (φ m)⟫_ℝ (⟪w₀, u (φ m)⟫_ℝ - ⟪w₀, u (φ n)⟫_ℝ)
    have hδM : δ * M < ε / 3 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith only [hε, hM]
    linarith only [hTri1, hTri2, h1, h2, h3, hδM]
  have hAllConv (v : H) : ∃ L : ℝ, Tendsto (fun n => ⟪v, u (φ n)⟫_ℝ) atTop (𝓝 L) := by
    let p : S := S.orthogonalProjection v
    obtain ⟨L, hL⟩ := hClosConv (p : H) p.property
    refine ⟨L, ?_⟩
    have hEq (n : ℕ) : ⟪v, u (φ n)⟫_ℝ = ⟪(p : H), u (φ n)⟫_ℝ := by
      have huS : u (φ n) ∈ S := S₀.le_topologicalClosure (Submodule.subset_span ⟨φ n, rfl⟩)
      exact (Submodule.inner_orthogonalProjection_eq_of_mem_right ⟨u (φ n), huS⟩ v).symm
    simpa only [hEq] using hL
  choose L hL using hAllConv
  -- Verify `L` is a bounded linear functional `H →L[ℝ] ℝ` with norm `≤ M`.
  have hAdd (x y : H) : L (x + y) = L x + L y := by
    refine tendsto_nhds_unique (hL (x + y)) ?_
    have hEq : (fun n => ⟪x + y, u (φ n)⟫_ℝ) = (fun n => ⟪x, u (φ n)⟫_ℝ + ⟪y, u (φ n)⟫_ℝ) := by
      funext n; exact inner_add_left x y (u (φ n))
    rw [hEq]; exact (hL x).add (hL y)
  have hSmul (c : ℝ) (x : H) : L (c • x) = c * L x := by
    refine tendsto_nhds_unique (hL (c • x)) ?_
    have hEq : (fun n => ⟪c • x, u (φ n)⟫_ℝ) = (fun n => c * ⟪x, u (φ n)⟫_ℝ) := by
      funext n; exact real_inner_smul_left x (u (φ n)) c
    rw [hEq]; exact (hL x).const_mul c
  have hBound (x : H) : ‖L x‖ ≤ M * ‖x‖ := by
    refine le_of_tendsto (hL x).norm (Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, mul_comm M]
    exact (abs_real_inner_le_norm x (u (φ n))).trans (mul_le_mul_of_nonneg_left (hBdd (φ n)) (norm_nonneg x))
  let fLin : H →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := L, map_add' := hAdd, map_smul' := fun c x => by simpa [smul_eq_mul] using hSmul c x }
    M hBound
  -- Apply Riesz representation (`InnerProductSpace.toDual`)!
  let g : H := (InnerProductSpace.toDual ℝ H).symm fLin
  have hgInner (v : H) : ⟪v, g⟫_ℝ = L v := by
    rw [real_inner_comm]
    change ((InnerProductSpace.toDual ℝ H) g) v = L v
    simp [g, fLin]
  have hgNorm : ‖g‖ ≤ M := by
    have hEq : ‖g‖ = ‖fLin‖ := by
      simpa [g] using (InnerProductSpace.toDual ℝ H).symm.norm_map fLin
    rw [hEq]
    exact ContinuousLinearMap.opNorm_le_bound fLin hM hBound
  exact ⟨φ, g, hφMono, hgNorm, fun v => by rw [hgInner v]; exact hL v⟩

/-- Elementary Arzelà–Ascoli on a bounded set `K ⊆ ℝ × ℝ`: given uniformly bounded
and uniformly equicontinuous functions `f : ℕ → ℝ × ℝ → ℝ` on `K`, there exists a
strictly increasing subsequence `φ : ℕ → ℕ` and a function `F : ℝ × ℝ → ℝ` with
the same modulus of continuity such that `f (φ n) → F` uniformly on `K`. -/
theorem exists_subseq_uniform_limit_on_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (f : ℕ → ℝ × ℝ → ℝ) {B : ℝ} (hB : ∀ n, ∀ p ∈ K, |f n p| ≤ B)
    (hEqui : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → |f n p - f n q| ≤ ε) :
    ∃ (φ : ℕ → ℕ) (F : ℝ × ℝ → ℝ), StrictMono φ ∧ ContinuousOn F K ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ K, |f (φ n) p - F p| ≤ ε) := by
  by_cases hKne : K.Nonempty
  · -- Choose a countable dense subset of the subtype `K` (since `ℝ × ℝ` is second-countable).
    haveI : Nonempty K := hKne.to_subtype
    obtain ⟨d, hdDense⟩ := TopologicalSpace.exists_dense_seq K
    have hCoordBdd (j : ℕ) : ∃ C : ℝ, ∀ n : ℕ, |f n (d j).1| ≤ C :=
      ⟨B, fun n => hB n (d j).1 (d j).2⟩
    obtain ⟨φ, hφMono, hφLim⟩ := exists_subseq_tendsto_of_bdd (fun j n => f n (d j).1) hCoordBdd
    -- Prove uniform Cauchy on `K` using finite `δ`-cover of compact `K`!
    have hUnifCauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ K,
        |f (φ m) p - f (φ n) p| ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδPos, hδ⟩ := hEqui (ε / 3) (by positivity)
      -- Cover `K` by balls `B(d j, δ)` (every `p ∈ K` is within `δ` of some `d j` by density!).
      have hCov : K ⊆ ⋃ j : ℕ, Metric.ball (d j).1 δ := by
        intro p hp
        obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hdDense ⟨p, hp⟩) δ hδPos
        exact Set.mem_iUnion.mpr ⟨j, by simpa only [Metric.mem_ball, Subtype.dist_eq] using hj⟩
      obtain ⟨J, hJ⟩ := hK.elim_finite_subcover (fun j : ℕ => Metric.ball (d j).1 δ)
        (fun _ => Metric.isOpen_ball) hCov
      have hEach (j : ℕ) : ∃ N_j : ℕ, ∀ m ≥ N_j, ∀ n ≥ N_j, |f (φ m) (d j).1 - f (φ n) (d j).1| ≤ ε / 3 := by
        obtain ⟨L, hL⟩ := hφLim j
        rw [Metric.tendsto_atTop] at hL
        obtain ⟨Nj, hNj⟩ := hL (ε / 6) (by positivity)
        refine ⟨Nj, fun m hm n hn => ?_⟩
        have h1 := hNj m hm; have h2 := hNj n hn
        rw [Real.dist_eq] at h1 h2
        have hTri := abs_sub_le (f (φ m) (d j).1) L (f (φ n) (d j).1)
        rw [abs_sub_comm L (f (φ n) (d j).1)] at hTri
        linarith only [hTri, h1, h2]
      choose Nj hNj using hEach
      let N := J.sup Nj
      refine ⟨N, fun m hm n hn p hp => ?_⟩
      obtain ⟨j, hjJ, hjp⟩ := Set.mem_iUnion₂.mp (hJ hp)
      have hDist : dist p (d j).1 < δ := Metric.mem_ball.mp hjp
      have h1 := hδ (φ m) p hp (d j).1 (d j).2 hDist
      have h2 := hδ (φ n) p hp (d j).1 (d j).2 hDist
      have h3 := hNj j m ((Finset.le_sup hjJ).trans hm) n ((Finset.le_sup hjJ).trans hn)
      have hTri1 := abs_sub_le (f (φ m) p) (f (φ m) (d j).1) (f (φ n) p)
      have hTri2 := abs_sub_le (f (φ m) (d j).1) (f (φ n) (d j).1) (f (φ n) p)
      rw [abs_sub_comm (f (φ n) (d j).1) (f (φ n) p)] at hTri2
      linarith only [hTri1, hTri2, h1, h2, h3]
    -- Pointwise limits on `K` exist by completeness of `ℝ`!
    have hPtLim (p : ℝ × ℝ) (hp : p ∈ K) : ∃ L : ℝ, Tendsto (fun n => f (φ n) p) atTop (𝓝 L) := by
      apply cauchySeq_tendsto_of_complete
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hUnifCauchy (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      exact (hN m hm n hn p hp).trans_lt (half_lt_self hε)
    classical
    let F : ℝ × ℝ → ℝ := fun p => if hp : p ∈ K then (hPtLim p hp).choose else 0
    have hFLim (p : ℝ × ℝ) (hp : p ∈ K) : Tendsto (fun n => f (φ n) p) atTop (𝓝 (F p)) := by
      simpa only [F, dif_pos hp] using (hPtLim p hp).choose_spec
    have hUnif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ K, |f (φ n) p - F p| ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hUnifCauchy ε hε
      refine ⟨N, fun n hn p hp => ?_⟩
      have hLimSub : Tendsto (fun m => |f (φ n) p - f (φ m) p|) atTop (𝓝 |f (φ n) p - F p|) :=
        (tendsto_const_nhds.sub (hFLim p hp)).abs
      exact le_of_tendsto hLimSub (eventually_atTop.mpr ⟨N, fun m hm => hN n hn m hm p hp⟩)
    have hCont : ContinuousOn F K := by
      rw [Metric.continuousOn_iff]
      intro p hp ε hε
      obtain ⟨δ, hδPos, hδ⟩ := hEqui (ε / 3) (by positivity)
      obtain ⟨N, hN⟩ := hUnif (ε / 4) (by positivity)
      refine ⟨δ, hδPos, fun q hq hqp => ?_⟩
      rw [Real.dist_eq]
      have h1 := hN N le_rfl q hq
      have h2 := hN N le_rfl p hp
      have h3 := hδ (φ N) q hq p hp hqp
      have hTri1 := abs_sub_le (F q) (f (φ N) q) (F p)
      have hTri2 := abs_sub_le (f (φ N) q) (f (φ N) p) (F p)
      rw [abs_sub_comm (F q) (f (φ N) q)] at hTri1
      linarith only [hTri1, hTri2, h1, h2, h3, hε]
    exact ⟨φ, F, hφMono, hCont, hUnif⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨id, fun _ => 0, strictMono_id, continuousOn_empty _, fun _ _ => ⟨0, fun _ _ _ hp => hp.elim⟩⟩

/-! ### Part 2: Piecewise-Bilinear and Piecewise-Constant Grid Embeddings -/

/-- Canonical 1D piecewise-linear interpolation on `[0, M + 1]` in index coordinates. -/
def eval1D {M : ℕ} (f : Fin (M + 2) → ℝ) (s : ℝ) : ℝ :=
  let k : ℕ := min M ⌊s⌋₊
  let θ : ℝ := s - (k : ℝ)
  (1 - θ) * f ⟨k, by omega⟩ + θ * f ⟨k + 1, by omega⟩

lemma eval1D_eq_on_cell {M : ℕ} (f : Fin (M + 2) → ℝ) {k : ℕ} (hk : k ≤ M) {s : ℝ}
    (hs1 : (k : ℝ) ≤ s) (hs2 : s ≤ ((k + 1 : ℕ) : ℝ)) :
    eval1D f s = (1 - (s - (k : ℝ))) * f ⟨k, by omega⟩ + (s - (k : ℝ)) * f ⟨k + 1, by omega⟩ := by
  by_cases hlt : s < ((k + 1 : ℕ) : ℝ)
  · have hfl : ⌊s⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hs1)).mpr ⟨hs1, by exact_mod_cast hlt⟩
    have hmin : min M ⌊s⌋₊ = k := by rw [hfl]; omega
    unfold eval1D; dsimp only; simp only [hmin]
  · have heq : s = ((k + 1 : ℕ) : ℝ) := le_antisymm hs2 (not_lt.mp hlt)
    subst heq
    have hfl : ⌊((k + 1 : ℕ) : ℝ)⌋₊ = k + 1 := Nat.floor_natCast (k + 1)
    rcases lt_or_eq_of_le hk with hkm | rfl
    · have hmin : min M ⌊((k + 1 : ℕ) : ℝ)⌋₊ = k + 1 := by rw [hfl]; omega
      unfold eval1D; dsimp only; simp only [hmin]
      push_cast; ring
    · have hmin : min k ⌊((k + 1 : ℕ) : ℝ)⌋₊ = k := by rw [hfl]; omega
      unfold eval1D; dsimp only; simp only [hmin]

lemma eval1D_nat {M : ℕ} (f : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    eval1D f (i.val : ℝ) = f i := by
  by_cases hi : i.val ≤ M
  · rw [eval1D_eq_on_cell f hi le_rfl (by push_cast; linarith)]
    simp only [sub_self, sub_zero, one_mul, zero_mul, add_zero, Fin.eta]
  · have hiEq : i.val = M + 1 := by omega
    rw [hiEq, eval1D_eq_on_cell f le_rfl (by push_cast; linarith) le_rfl]
    have hFi : (⟨M + 1, by omega⟩ : Fin (M + 2)) = i := Fin.ext hiEq.symm
    rw [hFi]; push_cast; ring

lemma eval1D_sub {M : ℕ} (f g : Fin (M + 2) → ℝ) (s : ℝ) :
    eval1D (fun i => f i - g i) s = eval1D f s - eval1D g s := by
  unfold eval1D; dsimp only; ring

lemma eval1D_abs_le {M : ℕ} (f : Fin (M + 2) → ℝ) {B : ℝ} (hB : ∀ i, |f i| ≤ B)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ ((M + 1 : ℕ) : ℝ)) :
    |eval1D f s| ≤ B := by
  let k := min M ⌊s⌋₊
  have hkLe : k ≤ M := min_le_left M ⌊s⌋₊
  have hks1 : (k : ℝ) ≤ s := by
    have h1 : (k : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast min_le_right M ⌊s⌋₊
    exact h1.trans (Nat.floor_le hs0)
  have hks2 : s ≤ ((k + 1 : ℕ) : ℝ) := by
    by_cases hfl : ⌊s⌋₊ ≤ M
    · have hkEq : k = ⌊s⌋₊ := min_eq_right hfl
      rw [hkEq]; push_cast; exact (Nat.lt_floor_add_one s).le
    · have hkEq : k = M := min_eq_left (by omega)
      rw [hkEq]; exact hs1
  rw [eval1D_eq_on_cell f hkLe hks1 hks2]
  have hθ0 : 0 ≤ s - (k : ℝ) := sub_nonneg.mpr hks1
  have hθ1 : s - (k : ℝ) ≤ 1 := by push_cast at hks2; linarith only [hks2]
  have hTri := abs_add_le ((1 - (s - (k : ℝ))) * f ⟨k, by omega⟩) ((s - (k : ℝ)) * f ⟨k + 1, by omega⟩)
  have hAbs1 : |1 - (s - (k : ℝ))| = 1 - (s - (k : ℝ)) := abs_of_nonneg (by linarith only [hθ1])
  have hAbs2 : |s - (k : ℝ)| = s - (k : ℝ) := abs_of_nonneg hθ0
  rw [abs_mul, abs_mul, hAbs1, hAbs2] at hTri
  have h1 := mul_le_mul_of_nonneg_left (hB ⟨k, by omega⟩) (by linarith only [hθ1] : 0 ≤ 1 - (s - (k : ℝ)))
  have h2 := mul_le_mul_of_nonneg_left (hB ⟨k + 1, by omega⟩) hθ0
  have hSumB : (1 - (s - (k : ℝ))) * B + (s - (k : ℝ)) * B = B := by ring
  linarith only [hTri, h1, h2, hSumB]

lemma eval1D_lipschitz {M : ℕ} (f : Fin (M + 2) → ℝ) {L : ℝ} (hL0 : 0 ≤ L)
    (hStep : ∀ i : Fin (M + 1), |f i.succ - f i.castSucc| ≤ L)
    {s₁ s₂ : ℝ} (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ ((M + 1 : ℕ) : ℝ))
    (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ ((M + 1 : ℕ) : ℝ)) :
    |eval1D f s₂ - eval1D f s₁| ≤ L * |s₂ - s₁| := by
  suffices hOrd : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ ((M + 1 : ℕ) : ℝ) →
      |eval1D f b - eval1D f a| ≤ L * (b - a) by
    rcases le_total s₁ s₂ with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hOrd hs₁0 h hs₂1
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hOrd hs₂0 h hs₁1
  intro a b ha hab hb
  -- Prove by induction on `d = min M ⌊b⌋₊ - min M ⌊a⌋₊`.
  have hInd : ∀ d : ℕ, ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ ((M + 1 : ℕ) : ℝ) →
      min M ⌊y⌋₊ - min M ⌊x⌋₊ ≤ d → |eval1D f y - eval1D f x| ≤ L * (y - x) := by
    intro d
    induction d with
    | zero =>
      intro x y hx hxy hy hd
      let k := min M ⌊x⌋₊
      have hkLe : k ≤ M := min_le_left _ _
      have hkx : (k : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx)
      have hky : y ≤ ((k + 1 : ℕ) : ℝ) := by
        have hkEq : min M ⌊y⌋₊ = k := by
          have hMono : min M ⌊x⌋₊ ≤ min M ⌊y⌋₊ := min_le_min_left M (Nat.floor_mono hxy)
          omega
        by_cases hfl : ⌊y⌋₊ ≤ M
        · have : k = ⌊y⌋₊ := by rw [← hkEq, min_eq_right hfl]
          rw [this]; push_cast; exact (Nat.lt_floor_add_one y).le
        · have : k = M := by rw [← hkEq, min_eq_left (by omega)]
          rw [this]; exact hy
      rw [eval1D_eq_on_cell f hkLe (hkx.trans hxy) hky, eval1D_eq_on_cell f hkLe hkx (hxy.trans hky)]
      have hDiff : ((1 - (y - (k : ℝ))) * f ⟨k, by omega⟩ + (y - (k : ℝ)) * f ⟨k + 1, by omega⟩) -
          ((1 - (x - (k : ℝ))) * f ⟨k, by omega⟩ + (x - (k : ℝ)) * f ⟨k + 1, by omega⟩) =
          (y - x) * (f ⟨k + 1, by omega⟩ - f ⟨k, by omega⟩) := by ring
      rw [hDiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm (y - x)]
      exact mul_le_mul_of_nonneg_right (hStep ⟨k, by omega⟩) (sub_nonneg.mpr hxy)
    | succ d ih =>
      intro x y hx hxy hy hd
      by_cases hSame : min M ⌊y⌋₊ ≤ min M ⌊x⌋₊
      · exact ih hx hxy hy (by omega)
      · let k := min M ⌊x⌋₊
        have hkLt : k < M := by have := min_le_left M ⌊y⌋₊; omega
        have hkFl : k = ⌊x⌋₊ := min_eq_right (by omega)
        let m : ℝ := ((k + 1 : ℕ) : ℝ)
        have hxm : x ≤ m := by dsimp only [m]; rw [hkFl]; push_cast; exact (Nat.lt_floor_add_one x).le
        have hmy : m ≤ y := by
          have hk1 : k + 1 ≤ ⌊y⌋₊ := by have := min_le_right M ⌊y⌋₊; omega
          exact (Nat.cast_le.mpr hk1).trans (Nat.floor_le (hx.trans hxy))
        have hm0 : 0 ≤ m := Nat.cast_nonneg _
        have hmFl : min M ⌊m⌋₊ = k + 1 := by
          dsimp only [m]; rw [Nat.floor_natCast]; omega
        have h1 : |eval1D f m - eval1D f x| ≤ L * (m - x) := by
          have hkx : (k : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx)
          rw [eval1D_eq_on_cell f hkLt.le (by push_cast; linarith) le_rfl,
            eval1D_eq_on_cell f hkLt.le hkx hxm]
          have hDiff : ((1 - (m - (k : ℝ))) * f ⟨k, by omega⟩ + (m - (k : ℝ)) * f ⟨k + 1, by omega⟩) -
              ((1 - (x - (k : ℝ))) * f ⟨k, by omega⟩ + (x - (k : ℝ)) * f ⟨k + 1, by omega⟩) =
              (m - x) * (f ⟨k + 1, by omega⟩ - f ⟨k, by omega⟩) := by ring
          rw [hDiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxm), mul_comm (m - x)]
          exact mul_le_mul_of_nonneg_right (hStep ⟨k, by omega⟩) (sub_nonneg.mpr hxm)
        have h2 : |eval1D f y - eval1D f m| ≤ L * (y - m) := ih hm0 hmy hy (by rw [hmFl]; omega)
        have hTri := abs_sub_le (eval1D f y) (eval1D f m) (eval1D f x)
        linarith only [hTri, h1, h2]
  exact hInd (min M ⌊b⌋₊ - min M ⌊a⌋₊) ha hab hb le_rfl

/-- Clamped 1D piecewise-linear interpolation on `[a, b]`. -/
def linInterp1D {M : ℕ} (a b : ℝ) (f : Fin (M + 2) → ℝ) (x : ℝ) : ℝ :=
  let h := (b - a) / ((M + 1 : ℕ) : ℝ)
  let s := max 0 (min ((M + 1 : ℕ) : ℝ) ((x - a) / h))
  eval1D f s

lemma linInterp1D_node {M : ℕ} {a b : ℝ} (hab : a < b) (f : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    let h := (b - a) / ((M + 1 : ℕ) : ℝ)
    linInterp1D a b f (a + (i.val : ℝ) * h) = f i := by
  intro h
  have hhPos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos M))
  have hs : (a + (i.val : ℝ) * h - a) / h = (i.val : ℝ) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hhPos.ne']
  unfold linInterp1D
  dsimp only
  change eval1D f (max 0 (min ((M + 1 : ℕ) : ℝ) ((a + (i.val : ℝ) * h - a) / h))) = f i
  rw [hs, min_eq_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt), max_eq_right (Nat.cast_nonneg _)]
  exact eval1D_nat f i

lemma linInterp1D_lipschitz {M : ℕ} {a b L : ℝ} (hab : a < b) (hL0 : 0 ≤ L) (f : Fin (M + 2) → ℝ)
    (hStep : ∀ i : Fin (M + 1), |f i.succ - f i.castSucc| / ((b - a) / ((M + 1 : ℕ) : ℝ)) ≤ L)
    (x₁ x₂ : ℝ) :
    |linInterp1D a b f x₂ - linInterp1D a b f x₁| ≤ L * |x₂ - x₁| := by
  let h := (b - a) / ((M + 1 : ℕ) : ℝ)
  have hhPos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos M))
  let s₁ := max 0 (min ((M + 1 : ℕ) : ℝ) ((x₁ - a) / h))
  let s₂ := max 0 (min ((M + 1 : ℕ) : ℝ) ((x₂ - a) / h))
  have hStep' (i : Fin (M + 1)) : |f i.succ - f i.castSucc| ≤ L * h :=
    (div_le_iff₀ hhPos).mp (hStep i)
  have hs₁0 : 0 ≤ s₁ := le_max_left _ _
  have hs₂0 : 0 ≤ s₂ := le_max_left _ _
  have hs₁1 : s₁ ≤ ((M + 1 : ℕ) : ℝ) := max_le (Nat.cast_nonneg _) (min_le_left _ _)
  have hs₂1 : s₂ ≤ ((M + 1 : ℕ) : ℝ) := max_le (Nat.cast_nonneg _) (min_le_left _ _)
  have hLip := eval1D_lipschitz f (mul_nonneg hL0 hhPos.le) hStep' hs₁0 hs₁1 hs₂0 hs₂1
  have hClamp : |s₂ - s₁| ≤ |x₂ - x₁| / h := by
    have hMaxL (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
      rw [max_comm c u, max_comm c v]; exact abs_max_sub_max_le_abs u v c
    have hMinL (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
      have h1 : min c u = -max (-c) (-u) := by rw [← min_neg_neg, neg_neg, neg_neg]
      have h2 : min c v = -max (-c) (-v) := by rw [← min_neg_neg, neg_neg, neg_neg]
      rw [h1, h2, show -max (-c) (-u) - -max (-c) (-v) = -(max (-c) (-u) - max (-c) (-v)) by ring, abs_neg]
      exact (hMaxL (-c) (-u) (-v)).trans_eq (by rw [show -u - -v = -(u - v) by ring, abs_neg])
    have h1 : |s₂ - s₁| ≤ |min ((M + 1 : ℕ) : ℝ) ((x₂ - a) / h) - min ((M + 1 : ℕ) : ℝ) ((x₁ - a) / h)| :=
      hMaxL 0 _ _
    have h2 : |min ((M + 1 : ℕ) : ℝ) ((x₂ - a) / h) - min ((M + 1 : ℕ) : ℝ) ((x₁ - a) / h)| ≤
        |(x₂ - a) / h - (x₁ - a) / h| := hMinL _ _ _
    have h3 : |(x₂ - a) / h - (x₁ - a) / h| = |x₂ - x₁| / h := by
      rw [← sub_div, abs_div, abs_of_pos hhPos]; congr 1; ring
    exact (h1.trans h2).trans_eq h3
  refine hLip.trans ((mul_le_mul_of_nonneg_left hClamp (mul_nonneg hL0 hhPos.le)).trans_eq ?_)
  field_simp [hhPos.ne']

/-- 2D clamped piecewise-bilinear interpolation of a grid function `u : GridFn M N`
on `[t₁, t₂] × [y₁, y₂]`. -/
def gridBilinear {M N : ℕ} (t₁ t₂ y₁ y₂ : ℝ) (u : GridFn M N) (p : ℝ × ℝ) : ℝ :=
  linInterp1D t₁ t₂ (fun i => linInterp1D y₁ y₂ (fun j => u i j) p.2) p.1

lemma gridBilinear_node {M N : ℕ} {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂)
    (u : GridFn M N) (i : Fin (M + 2)) (j : Fin (N + 2)) :
    let h_t := (t₂ - t₁) / ((M + 1 : ℕ) : ℝ)
    let h_y := (y₂ - y₁) / ((N + 1 : ℕ) : ℝ)
    gridBilinear t₁ t₂ y₁ y₂ u (t₁ + (i.val : ℝ) * h_t, y₁ + (j.val : ℝ) * h_y) = u i j := by
  intro h_t h_y
  unfold gridBilinear
  dsimp only
  rw [linInterp1D_node ht, linInterp1D_node hy]

lemma gridBilinear_lipschitz {M N : ℕ} {t₁ t₂ y₁ y₂ M_t M_y : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hMt : 0 ≤ M_t) (hMy : 0 ≤ M_y) (u : GridFn M N)
    (hDt : ∀ i j, |discDt ((t₂ - t₁) / ((M + 1 : ℕ) : ℝ)) u i j| ≤ M_t)
    (hDy : ∀ i j, |discDy ((y₂ - y₁) / ((N + 1 : ℕ) : ℝ)) u i j| ≤ M_y)
    (p q : ℝ × ℝ) :
    |gridBilinear t₁ t₂ y₁ y₂ u p - gridBilinear t₁ t₂ y₁ y₂ u q| ≤
      M_t * |p.1 - q.1| + M_y * |p.2 - q.2| := by
  let h_t := (t₂ - t₁) / ((M + 1 : ℕ) : ℝ)
  let h_y := (y₂ - y₁) / ((N + 1 : ℕ) : ℝ)
  have hhtPos : 0 < h_t := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos M))
  have h1 : |gridBilinear t₁ t₂ y₁ y₂ u (p.1, p.2) - gridBilinear t₁ t₂ y₁ y₂ u (q.1, p.2)| ≤ M_t * |p.1 - q.1| := by
    unfold gridBilinear; dsimp only
    refine linInterp1D_lipschitz ht hMt _ (fun i => ?_) q.1 p.1
    rw [div_le_iff₀ hhtPos]
    unfold linInterp1D; dsimp only
    rw [← eval1D_sub]
    refine eval1D_abs_le _ (fun j => ?_) (le_max_left _ _) (max_le (Nat.cast_nonneg _) (min_le_left _ _))
    have hD := hDt i j
    unfold discDt at hD
    rw [abs_div, abs_of_pos hhtPos, div_le_iff₀ hhtPos] at hD
    exact hD
  have h2 : |gridBilinear t₁ t₂ y₁ y₂ u (q.1, p.2) - gridBilinear t₁ t₂ y₁ y₂ u (q.1, q.2)| ≤ M_y * |p.2 - q.2| := by
    unfold gridBilinear linInterp1D; dsimp only
    rw [← eval1D_sub]
    refine eval1D_abs_le _ (fun i => ?_) (le_max_left _ _) (max_le (Nat.cast_nonneg _) (min_le_left _ _))
    refine linInterp1D_lipschitz hy hMy (fun j => u i j) (fun j => ?_) q.2 p.2
    have hD := hDy i j
    unfold discDy at hD
    rwa [abs_div, abs_of_pos (div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos N)))] at hD
  have hTri := abs_sub_le (gridBilinear t₁ t₂ y₁ y₂ u (p.1, p.2))
    (gridBilinear t₁ t₂ y₁ y₂ u (q.1, p.2)) (gridBilinear t₁ t₂ y₁ y₂ u (q.1, q.2))
  linarith only [hTri, h1, h2]

/-- Weak divergence-form elliptic equation `div(diag(1, a) ∇w) = 0` on an open set `Ω ⊆ ℝ × ℝ`:
`w` has local `L²` weak partial derivatives `(g_t, g_y)` satisfying the integration-by-parts
and weak PDE identities against every compactly supported `C¹` test function `ψ ∈ C¹_c(Ω)`. -/
structure IsWeakDivElliptic (Ω : Set (ℝ × ℝ)) (a w g_t g_y : ℝ × ℝ → ℝ) : Prop where
  w_memLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp w 2 (volume.restrict K)
  gt_memLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_t 2 (volume.restrict K)
  gy_memLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_y 2 (volume.restrict K)
  weak_dt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ p, g_t p * ψ p) = -(∫ p, w p * deriv (fun t => ψ (t, p.2)) p.1)
  weak_dy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ p, g_y p * ψ p) = -(∫ p, w p * deriv (fun y => ψ (p.1, y)) p.2)
  weak_pde : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ p, (g_t p * deriv (fun t => ψ (t, p.2)) p.1 + a p * g_y p * deriv (fun y => ψ (p.1, y)) p.2)) = 0

/-- Half-open rectangular grid cell `[t₀ + i*ht, t₀ + (i+1)*ht) × [y₀ + j*hy, y₀ + (j+1)*hy)`. -/
def gridCell (t₀ ht y₀ hy : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  Ico (t₀ + (i : ℝ) * ht) (t₀ + ((i + 1 : ℕ) : ℝ) * ht) ×ˢ
  Ico (y₀ + (j : ℝ) * hy) (y₀ + ((j + 1 : ℕ) : ℝ) * hy)

lemma measurableSet_gridCell (t₀ ht y₀ hy : ℝ) (i j : ℕ) :
    MeasurableSet (gridCell t₀ ht y₀ hy i j) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma volume_gridCell {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy) (i j : ℕ) :
    volume (gridCell t₀ ht y₀ hy i j) = ENNReal.ofReal (ht * hy) := by
  unfold gridCell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h1 : t₀ + ((i + 1 : ℕ) : ℝ) * ht - (t₀ + (i : ℝ) * ht) = ht := by push_cast; ring
  have h2 : y₀ + ((j + 1 : ℕ) : ℝ) * hy - (y₀ + (j : ℝ) * hy) = hy := by push_cast; ring
  rw [h1, h2, ← ENNReal.ofReal_mul hht.le]

lemma volume_real_gridCell {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy) (i j : ℕ) :
    volume.real (gridCell t₀ ht y₀ hy i j) = ht * hy := by
  rw [Measure.real, volume_gridCell hht hhy, ENNReal.toReal_ofReal (mul_pos hht hhy).le]

lemma disjoint_gridCell {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {i₁ j₁ i₂ j₂ : ℕ} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (gridCell t₀ ht y₀ hy i₁ j₁) (gridCell t₀ ht y₀ hy i₂ j₂) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hp1 hp2
  by_cases hi : i₁ = i₂
  · subst hi
    have hj : j₁ ≠ j₂ := fun h => hne (by simp [h])
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h1 : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      have h2 := mul_le_mul_of_nonneg_right h1 hhy.le
      linarith only [hp1.2.2, hp2.2.1, h2]
    · have h1 : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have h2 := mul_le_mul_of_nonneg_right h1 hhy.le
      linarith only [hp2.2.2, hp1.2.1, h2]
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · have h1 : ((i₁ + 1 : ℕ) : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hlt
      have h2 := mul_le_mul_of_nonneg_right h1 hht.le
      linarith only [hp1.1.2, hp2.1.1, h2]
    · have h1 : ((i₂ + 1 : ℕ) : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast hgt
      have h2 := mul_le_mul_of_nonneg_right h1 hht.le
      linarith only [hp2.1.2, hp1.1.1, h2]

/-- Piecewise-constant embedding of a finite 2D array `f : Fin A → Fin B → ℝ` on
half-open cells `gridCell t₀ ht y₀ hy i.val j.val`. -/
def gridCellConst {A B : ℕ} (t₀ ht y₀ hy : ℝ) (f : Fin A → Fin B → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin A, ∑ j : Fin B, Set.indicator (gridCell t₀ ht y₀ hy i.val j.val) (fun _ => f i j) p

lemma gridCellConst_apply_mem {A B : ℕ} {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (f : Fin A → Fin B → ℝ) {i₀ : Fin A} {j₀ : Fin B} {p : ℝ × ℝ}
    (hp : p ∈ gridCell t₀ ht y₀ hy i₀.val j₀.val) :
    gridCellConst t₀ ht y₀ hy f p = f i₀ j₀ := by
  unfold gridCellConst
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hp _
    · intro j _ hne
      have hDisj := disjoint_gridCell (t₀ := t₀) (y₀ := y₀) hht hhy (i₁ := i₀.val) (j₁ := j₀.val) (i₂ := i₀.val) (j₂ := j.val)
        (by intro h; apply hne; exact Fin.ext (Prod.mk.inj h).2.symm)
      exact Set.indicator_of_notMem (Set.disjoint_left.mp hDisj hp) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    have hDisj := disjoint_gridCell (t₀ := t₀) (y₀ := y₀) hht hhy (i₁ := i₀.val) (j₁ := j₀.val) (i₂ := i.val) (j₂ := j.val)
      (by intro h; apply hne; exact Fin.ext (Prod.mk.inj h).1.symm)
    exact Set.indicator_of_notMem (Set.disjoint_left.mp hDisj hp) _
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma gridCellConst_mul {A B : ℕ} {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (f g : Fin A → Fin B → ℝ) (p : ℝ × ℝ) :
    gridCellConst t₀ ht y₀ hy f p * gridCellConst t₀ ht y₀ hy g p =
      gridCellConst t₀ ht y₀ hy (fun i j => f i j * g i j) p := by
  by_cases hEx : ∃ (i : Fin A) (j : Fin B), p ∈ gridCell t₀ ht y₀ hy i.val j.val
  · rcases hEx with ⟨i, j, hp⟩
    rw [gridCellConst_apply_mem hht hhy f hp, gridCellConst_apply_mem hht hhy g hp,
      gridCellConst_apply_mem hht hhy (fun i j => f i j * g i j) hp]
  · push_neg at hEx
    have hZero (h : Fin A → Fin B → ℝ) : gridCellConst t₀ ht y₀ hy h p = 0 := by
      unfold gridCellConst
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
    rw [hZero f, hZero g, hZero (fun i j => f i j * g i j), mul_zero]

lemma gridCellConst_sq {A B : ℕ} {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (f : Fin A → Fin B → ℝ) (p : ℝ × ℝ) :
    (gridCellConst t₀ ht y₀ hy f p) ^ 2 = gridCellConst t₀ ht y₀ hy (fun i j => (f i j) ^ 2) p := by
  simpa only [sq] using gridCellConst_mul hht hhy f f p

lemma gridCellConst_integrable {A B : ℕ} {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (f : Fin A → Fin B → ℝ) :
    Integrable (gridCellConst t₀ ht y₀ hy f) volume := by
  unfold gridCellConst
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  refine (integrable_indicator_iff (measurableSet_gridCell t₀ ht y₀ hy i.val j.val)).mpr ?_
  exact integrableOn_const (by rw [volume_gridCell hht hhy]; exact ENNReal.ofReal_ne_top)

lemma gridCellConst_memLp {A B : ℕ} {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (f : Fin A → Fin B → ℝ) (S : Set (ℝ × ℝ)) :
    MemLp (gridCellConst t₀ ht y₀ hy f) 2 (volume.restrict S) := by
  unfold gridCellConst
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
  have hFin : (volume.restrict S) (gridCell t₀ ht y₀ hy i.val j.val) < ⊤ := by
    rw [Measure.restrict_apply (measurableSet_gridCell t₀ ht y₀ hy i.val j.val)]
    exact (measure_mono Set.inter_subset_left).trans_lt
      (by rw [volume_gridCell hht hhy]; exact ENNReal.ofReal_lt_top)
  exact memLp_indicator_const 2 (measurableSet_gridCell t₀ ht y₀ hy i.val j.val).nullMeasurableSet (f i j) (Or.inr hFin.ne)

lemma integral_gridCellConst {A B : ℕ} {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (f : Fin A → Fin B → ℝ) :
    (∫ p, gridCellConst t₀ ht y₀ hy f p) = (ht * hy) * ∑ i : Fin A, ∑ j : Fin B, f i j := by
  unfold gridCellConst
  rw [integral_finsetSum]
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator (measurableSet_gridCell t₀ ht y₀ hy i.val j.val),
        setIntegral_const, smul_eq_mul, volume_real_gridCell hht hhy]
    · intro j _
      exact (integrable_indicator_iff (measurableSet_gridCell t₀ ht y₀ hy i.val j.val)).mpr
        (integrableOn_const (by rw [volume_gridCell hht hhy]; exact ENNReal.ofReal_ne_top))
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      (integrable_indicator_iff (measurableSet_gridCell t₀ ht y₀ hy i.val j.val)).mpr
        (integrableOn_const (by rw [volume_gridCell hht hhy]; exact ENNReal.ofReal_ne_top))

lemma setIntegral_gridCellConst_sq_le {A B : ℕ} {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (f : Fin A → Fin B → ℝ) {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    [∀ (i : Fin A) (j : Fin B), Decidable ((gridCell t₀ ht y₀ hy i.val j.val ∩ S).Nonempty)] :
    (∫ p in S, (gridCellConst t₀ ht y₀ hy f p) ^ 2) ≤
      (ht * hy) * ∑ i : Fin A, ∑ j : Fin B,
        if (gridCell t₀ ht y₀ hy i.val j.val ∩ S).Nonempty then (f i j) ^ 2 else 0 := by
  have hPt (p : ℝ × ℝ) :
      Set.indicator S (fun q => (gridCellConst t₀ ht y₀ hy f q) ^ 2) p ≤
      gridCellConst t₀ ht y₀ hy (fun i j => if (gridCell t₀ ht y₀ hy i.val j.val ∩ S).Nonempty then (f i j) ^ 2 else 0) p := by
    by_cases hpS : p ∈ S
    · rw [Set.indicator_of_mem hpS, gridCellConst_sq hht hhy]
      by_cases hEx : ∃ (i : Fin A) (j : Fin B), p ∈ gridCell t₀ ht y₀ hy i.val j.val
      · rcases hEx with ⟨i, j, hpC⟩
        rw [gridCellConst_apply_mem hht hhy _ hpC, gridCellConst_apply_mem hht hhy _ hpC,
          if_pos ⟨p, hpC, hpS⟩]
      · push_neg at hEx
        have hZ (h : Fin A → Fin B → ℝ) : gridCellConst t₀ ht y₀ hy h p = 0 := by
          unfold gridCellConst
          exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
        rw [hZ, hZ]
    · rw [Set.indicator_of_notMem hpS]
      unfold gridCellConst
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Set.indicator_nonneg (fun _ _ => by dsimp only; split_ifs <;> positivity) _
  rw [← integral_indicator hSm, ← integral_gridCellConst hht hhy]
  have hIntL : Integrable (Set.indicator S (fun p => (gridCellConst t₀ ht y₀ hy f p) ^ 2)) volume := by
    have hEq : (fun p => (gridCellConst t₀ ht y₀ hy f p) ^ 2) =
        gridCellConst t₀ ht y₀ hy (fun i j => (f i j) ^ 2) :=
      funext (gridCellConst_sq hht hhy f)
    rw [hEq]
    exact (gridCellConst_integrable hht hhy (fun i j => (f i j) ^ 2)).indicator hSm
  exact integral_mono hIntL (gridCellConst_integrable hht hhy _) hPt

/-! ### Part 3: Compact-Support `C¹` Approximation, Rectangular Caccioppoli, and Weak-Strong Products -/

/-- Any compact subset `K ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂` sits at a positive margin `δ > 0`
inside all four edges of the rectangle. -/
lemma exists_margin_of_compact_subset_Ioo {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKsub : K ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) :
    ∃ δ > 0, t₁ + 2 * δ < t₂ - 2 * δ ∧ y₁ + 2 * δ < y₂ - 2 * δ ∧
      K ⊆ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) := by
  by_cases hKne : K.Nonempty
  · let distEdge (p : ℝ × ℝ) : ℝ := min (min (p.1 - t₁) (t₂ - p.1)) (min (p.2 - y₁) (y₂ - p.2))
    have hCont : Continuous distEdge := by
      unfold distEdge; fun_prop
    obtain ⟨p₀, hp₀K, hp₀Min⟩ := hK.exists_isMinOn hKne hCont.continuousOn
    have hp₀In := hKsub hp₀K
    have hPos : 0 < distEdge p₀ := by
      dsimp only [distEdge]
      exact lt_min (lt_min (sub_pos.mpr hp₀In.1.1) (sub_pos.mpr hp₀In.1.2))
        (lt_min (sub_pos.mpr hp₀In.2.1) (sub_pos.mpr hp₀In.2.2))
    let δ := min (distEdge p₀ / 3) (min ((t₂ - t₁) / 6) ((y₂ - y₁) / 6))
    have hδPos : 0 < δ := lt_min (by positivity) (lt_min (by linarith only [ht]) (by linarith only [hy]))
    have hδt : δ ≤ (t₂ - t₁) / 6 := (min_le_right _ _).trans (min_le_left _ _)
    have hδy : δ ≤ (y₂ - y₁) / 6 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδPos, by linarith only [hδt, ht], by linarith only [hδy, hy], ?_⟩
    intro p hp
    have hLe : distEdge p₀ ≤ distEdge p := hp₀Min hp
    have hδd : 2 * δ ≤ distEdge p₀ := by
      have : δ ≤ distEdge p₀ / 3 := min_le_left _ _
      linarith only [this, hPos]
    have hAll : 2 * δ ≤ distEdge p := hδd.trans hLe
    have h1 : 2 * δ ≤ p.1 - t₁ := hAll.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : 2 * δ ≤ t₂ - p.1 := hAll.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : 2 * δ ≤ p.2 - y₁ := hAll.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : 2 * δ ≤ y₂ - p.2 := hAll.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩, ⟨by linarith only [h3], by linarith only [h4]⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    let δ := min ((t₂ - t₁) / 6) ((y₂ - y₁) / 6)
    have hδPos : 0 < δ := lt_min (by linarith only [ht]) (by linarith only [hy])
    exact ⟨δ, hδPos, by linarith only [min_le_left ((t₂ - t₁) / 6) ((y₂ - y₁) / 6), ht],
      by linarith only [min_le_right ((t₂ - t₁) / 6) ((y₂ - y₁) / 6), hy], Set.empty_subset _⟩

/-- 1D trapezoidal cutoff equal to `1` on `[a + 2δ, b - 2δ]`, `0` outside `(a + δ, b - δ)`,
taking values in `[0, 1]` and globally `δ⁻¹`-Lipschitz. -/
def trapCutoff1D (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - (a + δ)) / δ) (((b - δ) - x) / δ)))

lemma trapCutoff1D_mem_Icc (a b δ x : ℝ) : trapCutoff1D a b δ x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma trapCutoff1D_eq_one {a b δ x : ℝ} (hδ : 0 < δ) (hx1 : a + 2 * δ ≤ x) (hx2 : x ≤ b - 2 * δ) :
    trapCutoff1D a b δ x = 1 := by
  unfold trapCutoff1D
  have h1 : 1 ≤ (x - (a + δ)) / δ := (one_le_div hδ).mpr (by linarith only [hx1])
  have h2 : 1 ≤ ((b - δ) - x) / δ := (one_le_div hδ).mpr (by linarith only [hx2])
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

lemma trapCutoff1D_eq_zero_left {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a + δ) :
    trapCutoff1D a b δ x = 0 := by
  unfold trapCutoff1D
  have h1 : (x - (a + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) hδ.le
  have h2 : min ((x - (a + δ)) / δ) (((b - δ) - x) / δ) ≤ 0 := (min_le_left _ _).trans h1
  rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2]

lemma trapCutoff1D_eq_zero_right {a b δ x : ℝ} (hδ : 0 < δ) (hx : b - δ ≤ x) :
    trapCutoff1D a b δ x = 0 := by
  unfold trapCutoff1D
  have h1 : ((b - δ) - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) hδ.le
  have h2 : min ((x - (a + δ)) / δ) (((b - δ) - x) / δ) ≤ 0 := (min_le_right _ _).trans h1
  rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2]

lemma trapCutoff1D_lipschitz {a b δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |trapCutoff1D a b δ x - trapCutoff1D a b δ y| ≤ |x - y| / δ := by
  unfold trapCutoff1D
  refine (abs_clamp01_sub_le _ _).trans ?_
  have hMin2 (u₁ v₁ u₂ v₂ : ℝ) : |min u₁ v₁ - min u₂ v₂| ≤ max |u₁ - u₂| |v₁ - v₂| := by
    rw [abs_le]
    have hU := abs_le.mp (le_max_left |u₁ - u₂| |v₁ - v₂|)
    have hV := abs_le.mp (le_max_right |u₁ - u₂| |v₁ - v₂|)
    constructor
    · rcases le_total u₂ v₂ with h | h
      · rw [min_eq_left h]
        rcases le_total u₁ v₁ with h1 | h1 <;> [rw [min_eq_left h1]; rw [min_eq_right h1]] <;> linarith
      · rw [min_eq_right h]
        rcases le_total u₁ v₁ with h1 | h1 <;> [rw [min_eq_left h1]; rw [min_eq_right h1]] <;> linarith
    · rcases le_total u₁ v₁ with h | h
      · rw [min_eq_left h]
        rcases le_total u₂ v₂ with h2 | h2 <;> [rw [min_eq_left h2]; rw [min_eq_right h2]] <;> linarith
      · rw [min_eq_right h]
        rcases le_total u₂ v₂ with h2 | h2 <;> [rw [min_eq_left h2]; rw [min_eq_right h2]] <;> linarith
  have hL : |(x - (a + δ)) / δ - (y - (a + δ)) / δ| = |x - y| / δ := by
    rw [← sub_div, abs_div, abs_of_pos hδ]; congr 1; ring
  have hR : |((b - δ) - x) / δ - ((b - δ) - y) / δ| = |x - y| / δ := by
    rw [← sub_div, abs_div, abs_of_pos hδ, show (b - δ) - x - ((b - δ) - y) = -(x - y) by ring, abs_neg]
  simpa only [hL, hR, max_self] using hMin2 ((x - (a + δ)) / δ) (((b - δ) - x) / δ)
    ((y - (a + δ)) / δ) (((b - δ) - y) / δ)

/-- Global interior `L²` gradient bound for ANY solution `w` of `discLinElliptic ht hy a w = 0`
on a compact subrectangle `[t₁ + 2δ, t₂ - 2δ] × [y₁ + 2δ, y₂ - 2δ]` via a single rectangular
Caccioppoli test (no box covering required!). -/
theorem discLinElliptic_rect_energy_bound {M N : ℕ} {t₁ t₂ y₁ y₂ δ lam Lam W : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hδ : 0 < δ) (hlam : 0 < lam) (hW : 0 ≤ W)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ}
    (haLo : ∀ i j, lam ≤ a i j) (haHi : ∀ i j, a i j ≤ Lam)
    {w : GridFn M N}
    (hEL : ∀ i j, discLinElliptic ((t₂ - t₁) / ((M + 1 : ℕ) : ℝ)) ((y₂ - y₁) / ((N + 1 : ℕ) : ℝ)) a w i j = 0)
    (hwBdd : ∀ i j, |w i j| ≤ W) :
    let h_t := (t₂ - t₁) / ((M + 1 : ℕ) : ℝ)
    let h_y := (y₂ - y₁) / ((N + 1 : ℕ) : ℝ)
    (h_t * h_y) *
      ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + ((i.val + 1 : ℕ) : ℝ) * h_t ≤ t₂ - 2 * δ ∧
             y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + (j.val : ℝ) * h_y ≤ y₂ - 2 * δ
          then (discDt h_t w i j) ^ 2 else 0) +
       (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + (i.val : ℝ) * h_t ≤ t₂ - 2 * δ ∧
             y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + ((j.val + 1 : ℕ) : ℝ) * h_y ≤ y₂ - 2 * δ
          then (discDy h_y w i j) ^ 2 else 0)) ≤
      (16 * max 1 Lam / min 1 lam) * (W / δ) ^ 2 * ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y) := by
  intro h_t h_y
  have hhtPos : 0 < h_t := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos M))
  have hhyPos : 0 < h_y := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos N))
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  let η : GridFn M N := fun i j =>
    trapCutoff1D t₁ t₂ δ (t₁ + (i.val : ℝ) * h_t) * trapCutoff1D y₁ y₂ δ (y₁ + (j.val : ℝ) * h_y)
  have hηBdry : ∀ i j, isGridBoundary i j → η i j = 0 := by
    intro i j hb
    unfold η
    rcases hb with hi0 | hiEnd | hj0 | hjEnd
    · rw [hi0, Nat.cast_zero, zero_mul, add_zero, trapCutoff1D_eq_zero_left hδ (by linarith only [hδ]), zero_mul]
    · have hEnd : t₁ + (i.val : ℝ) * h_t = t₂ := by
        rw [hiEnd]; dsimp only [h_t]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos M)).ne']; ring
      rw [hEnd, trapCutoff1D_eq_zero_right hδ (by linarith only [hδ]), zero_mul]
    · have hY0 : trapCutoff1D y₁ y₂ δ y₁ = 0 := trapCutoff1D_eq_zero_left hδ (by linarith only [hδ])
      rw [hj0, Nat.cast_zero, zero_mul, add_zero, hY0, mul_zero]
    · have hEnd : y₁ + (j.val : ℝ) * h_y = y₂ := by
        rw [hjEnd]; dsimp only [h_y]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos N)).ne']; ring
      have hY0 : trapCutoff1D y₁ y₂ δ y₂ = 0 := trapCutoff1D_eq_zero_right hδ (by linarith only [hδ])
      rw [hEnd, hY0, mul_zero]
  have hCacc := mul_le_mul_of_nonneg_left
    (discLinElliptic_caccioppoli (c := 0) hhtPos hhyPos hlam haLo haHi hηBdry hEL) (mul_pos hhtPos hhyPos).le
  simp only [sub_zero] at hCacc
  -- Lower bound LHS by `(min 1 lam / 2) * (h_t * h_y) * (sum_T + sum_Y)`:
  have hLHS : (min 1 lam / 2) * ((h_t * h_y) *
      ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + ((i.val + 1 : ℕ) : ℝ) * h_t ≤ t₂ - 2 * δ ∧
             y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + (j.val : ℝ) * h_y ≤ y₂ - 2 * δ
          then (discDt h_t w i j) ^ 2 else 0) +
       (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + (i.val : ℝ) * h_t ≤ t₂ - 2 * δ ∧
             y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + ((j.val + 1 : ℕ) : ℝ) * h_y ≤ y₂ - 2 * δ
          then (discDy h_y w i j) ^ 2 else 0))) ≤
      (h_t * h_y) * ((min 1 lam / 4) *
        ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2), ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt h_t w i j) ^ 2) +
         (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy h_y w i j) ^ 2))) := by
    have hT : 2 * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + ((i.val + 1 : ℕ) : ℝ) * h_t ≤ t₂ - 2 * δ ∧
           y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + (j.val : ℝ) * h_y ≤ y₂ - 2 * δ
        then (discDt h_t w i j) ^ 2 else 0) ≤
      ∑ i : Fin (M + 1), ∑ j : Fin (N + 2), ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt h_t w i j) ^ 2 := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hIn
      · have hStep : t₁ + (i.val : ℝ) * h_t ≤ t₁ + ((i.val + 1 : ℕ) : ℝ) * h_t := by
          push_cast; nlinarith only [hhtPos]
        have h1 : η i.castSucc j = 1 := by
          unfold η; simp only [Fin.coe_castSucc]
          rw [trapCutoff1D_eq_one hδ hIn.1 (hStep.trans hIn.2.1),
            trapCutoff1D_eq_one hδ hIn.2.2.1 hIn.2.2.2, mul_one]
        have h2 : η i.succ j = 1 := by
          unfold η; simp only [Fin.val_succ]
          rw [trapCutoff1D_eq_one hδ (hIn.1.trans hStep) hIn.2.1,
            trapCutoff1D_eq_one hδ hIn.2.2.1 hIn.2.2.2, mul_one]
        rw [h1, h2]; ring_nf; exact le_rfl
      · rw [mul_zero]; positivity
    have hY : 2 * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + (i.val : ℝ) * h_t ≤ t₂ - 2 * δ ∧
           y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + ((j.val + 1 : ℕ) : ℝ) * h_y ≤ y₂ - 2 * δ
        then (discDy h_y w i j) ^ 2 else 0) ≤
      ∑ i : Fin (M + 2), ∑ j : Fin (N + 1), ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy h_y w i j) ^ 2 := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hIn
      · have hStep : y₁ + (j.val : ℝ) * h_y ≤ y₁ + ((j.val + 1 : ℕ) : ℝ) * h_y := by
          push_cast; nlinarith only [hhyPos]
        have h1 : η i j.castSucc = 1 := by
          unfold η; simp only [Fin.coe_castSucc]
          rw [trapCutoff1D_eq_one hδ hIn.1 hIn.2.1,
            trapCutoff1D_eq_one hδ hIn.2.2.1 (hStep.trans hIn.2.2.2), mul_one]
        have h2 : η i j.succ = 1 := by
          unfold η; simp only [Fin.val_succ]
          rw [trapCutoff1D_eq_one hδ hIn.1 hIn.2.1,
            trapCutoff1D_eq_one hδ (hIn.2.2.1.trans hStep) hIn.2.2.2, mul_one]
        rw [h1, h2]; ring_nf; exact le_rfl
      · rw [mul_zero]; positivity
    have hM := mul_le_mul_of_nonneg_left (add_le_add hT hY) (mul_nonneg (mul_pos hhtPos hhyPos).le (by positivity : 0 ≤ min 1 lam / 4))
    linarith only [hM]
  -- Upper bound RHS using `|D η| ≤ 1/δ`, `|w| ≤ W`, and `(M + 2) h_t = (t₂ - t₁) + h_t`!
  have hDtη (i : Fin (M + 1)) (j : Fin (N + 2)) : (discDt h_t η i j) ^ 2 ≤ 1 / δ ^ 2 := by
    have hAbs : |discDt h_t η i j| ≤ 1 / δ := by
      unfold discDt η
      rw [← sub_mul, abs_div, abs_mul, abs_of_pos hhtPos]
      have h1 := trapCutoff1D_lipschitz (a := t₁) (b := t₂) hδ
        (t₁ + (i.succ.val : ℝ) * h_t) (t₁ + (i.castSucc.val : ℝ) * h_t)
      have hDiff : (t₁ + (i.succ.val : ℝ) * h_t) - (t₁ + (i.castSucc.val : ℝ) * h_t) = h_t := by
        simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
      rw [hDiff, abs_of_pos hhtPos] at h1
      have hY1 : |trapCutoff1D y₁ y₂ δ (y₁ + (j.val : ℝ) * h_y)| ≤ 1 := by
        have hm := trapCutoff1D_mem_Icc y₁ y₂ δ (y₁ + (j.val : ℝ) * h_y)
        rw [abs_of_nonneg hm.1]; exact hm.2
      rw [div_le_iff₀ hhtPos]
      calc |trapCutoff1D t₁ t₂ δ (t₁ + (i.succ.val : ℝ) * h_t) - trapCutoff1D t₁ t₂ δ (t₁ + (i.castSucc.val : ℝ) * h_t)| *
            |trapCutoff1D y₁ y₂ δ (y₁ + (j.val : ℝ) * h_y)|
          ≤ (h_t / δ) * 1 := mul_le_mul h1 hY1 (abs_nonneg _) (div_nonneg hhtPos.le hδ.le)
        _ = 1 / δ * h_t := by ring
    calc (discDt h_t η i j) ^ 2 = |discDt h_t η i j| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      _ = 1 / δ ^ 2 := by ring
  have hDyη (i : Fin (M + 2)) (j : Fin (N + 1)) : (discDy h_y η i j) ^ 2 ≤ 1 / δ ^ 2 := by
    have hAbs : |discDy h_y η i j| ≤ 1 / δ := by
      unfold discDy η
      rw [← mul_sub, abs_div, abs_mul, abs_of_pos hhyPos]
      have h1 := trapCutoff1D_lipschitz (a := y₁) (b := y₂) hδ
        (y₁ + (j.succ.val : ℝ) * h_y) (y₁ + (j.castSucc.val : ℝ) * h_y)
      have hDiff : (y₁ + (j.succ.val : ℝ) * h_y) - (y₁ + (j.castSucc.val : ℝ) * h_y) = h_y := by
        simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
      rw [hDiff, abs_of_pos hhyPos] at h1
      have hT1 : |trapCutoff1D t₁ t₂ δ (t₁ + (i.val : ℝ) * h_t)| ≤ 1 := by
        have hm := trapCutoff1D_mem_Icc t₁ t₂ δ (t₁ + (i.val : ℝ) * h_t)
        rw [abs_of_nonneg hm.1]; exact hm.2
      rw [div_le_iff₀ hhyPos]
      calc |trapCutoff1D t₁ t₂ δ (t₁ + (i.val : ℝ) * h_t)| *
            |trapCutoff1D y₁ y₂ δ (y₁ + (j.succ.val : ℝ) * h_y) - trapCutoff1D y₁ y₂ δ (y₁ + (j.castSucc.val : ℝ) * h_y)|
          ≤ 1 * (h_y / δ) := mul_le_mul hT1 h1 (abs_nonneg _) zero_le_one
        _ = 1 / δ * h_y := by ring
    calc (discDy h_y η i j) ^ 2 = |discDy h_y η i j| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      _ = 1 / δ ^ 2 := by ring
  have hwSq (i : Fin (M + 2)) (j : Fin (N + 2)) : (w i j) ^ 2 ≤ W ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hwBdd i j) 2
  have hSumT : (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
      ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (discDt h_t η i j) ^ 2) ≤
      ((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (2 * (W / δ) ^ 2) := by
    have hLe := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul (add_le_add (hwSq i.castSucc j) (hwSq i.succ j)) (hDtη i j) (sq_nonneg _) (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hLe
    have hM12 : ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (M + 1)
    have h1 : (W ^ 2 + W ^ 2) * (1 / δ ^ 2) = 2 * (W / δ) ^ 2 := by ring
    rw [h1] at hLe
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM12 (Nat.cast_nonneg (N + 2))) (by positivity : 0 ≤ 2 * (W / δ) ^ 2)
    linarith only [hLe, h2]
  have hSumY : (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
      ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (discDy h_y η i j) ^ 2) ≤
      ((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (2 * (W / δ) ^ 2) := by
    have hLe := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul (add_le_add (hwSq i j.castSucc) (hwSq i j.succ)) (hDyη i j) (sq_nonneg _) (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hLe
    have hN12 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
    have h1 : (W ^ 2 + W ^ 2) * (1 / δ ^ 2) = 2 * (W / δ) ^ 2 := by ring
    rw [h1] at hLe
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN12 (Nat.cast_nonneg (M + 2))) (by positivity : 0 ≤ 2 * (W / δ) ^ 2)
    linarith only [hLe, h2]
  have hMht : ((M + 2 : ℕ) : ℝ) * h_t = (t₂ - t₁) + h_t := by
    have : ((M + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [this, add_mul, one_mul]; dsimp only [h_t]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos M)).ne']
  have hNhy : ((N + 2 : ℕ) : ℝ) * h_y = (y₂ - y₁) + h_y := by
    have : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [this, add_mul, one_mul]; dsimp only [h_y]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos N)).ne']
  have hRHS := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hSumT hSumY) hMaxPos.le) (mul_pos hhtPos hhyPos).le
  have hStep := hLHS.trans (hCacc.trans hRHS)
  have hSimp : (h_t * h_y) * (max 1 Lam * (((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (2 * (W / δ) ^ 2) +
      ((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (2 * (W / δ) ^ 2))) =
      4 * max 1 Lam * (W / δ) ^ 2 * ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y) := by
    have hProd : (h_t * h_y) * (((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) = ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y) := by
      rw [← hMht, ← hNhy]; ring
    calc (h_t * h_y) * (max 1 Lam * (((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (2 * (W / δ) ^ 2) +
          ((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (2 * (W / δ) ^ 2)))
        = 4 * max 1 Lam * (W / δ) ^ 2 * ((h_t * h_y) * (((M + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ))) := by ring
      _ = 4 * max 1 Lam * (W / δ) ^ 2 * (((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y)) := by rw [hProd]
      _ = 4 * max 1 Lam * (W / δ) ^ 2 * ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y) := by ring
  rw [hSimp] at hStep
  have hFin : (min 1 lam / 2) * ((h_t * h_y) *
      ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + ((i.val + 1 : ℕ) : ℝ) * h_t ≤ t₂ - 2 * δ ∧
             y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + (j.val : ℝ) * h_y ≤ y₂ - 2 * δ
          then (discDt h_t w i j) ^ 2 else 0) +
       (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          if t₁ + 2 * δ ≤ t₁ + (i.val : ℝ) * h_t ∧ t₁ + (i.val : ℝ) * h_t ≤ t₂ - 2 * δ ∧
             y₁ + 2 * δ ≤ y₁ + (j.val : ℝ) * h_y ∧ y₁ + ((j.val + 1 : ℕ) : ℝ) * h_y ≤ y₂ - 2 * δ
          then (discDy h_y w i j) ^ 2 else 0))) ≤
      (min 1 lam / 2) * ((16 * max 1 Lam / min 1 lam) * (W / δ) ^ 2 * ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y)) := by
    refine hStep.trans ?_
    have hEq : (min 1 lam / 2) * ((16 * max 1 Lam / min 1 lam) * (W / δ) ^ 2 * ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y)) =
        8 * max 1 Lam * (W / δ) ^ 2 * ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y) := by
      field_simp [hMinPos.ne']; ring
    rw [hEq]
    have hNN : 0 ≤ max 1 Lam * (W / δ) ^ 2 * ((t₂ - t₁) + h_t) * ((y₂ - y₁) + h_y) := by
      have : 0 < t₂ - t₁ := sub_pos.mpr ht
      have : 0 < y₂ - y₁ := sub_pos.mpr hy
      positivity
    linarith only [hNN]
  exact le_of_mul_le_mul_left hFin (half_pos hMinPos)

/-- Weak-strong product limit in `L²(K)`: if `u n` converges weakly in `L²(K)` to `g`
with uniformly bounded `L²(K)` norm `≤ M`, and `v n` is uniformly bounded measurable
converging uniformly on `K` to measurable bounded `v`, then `∫_K u n * v n → ∫_K g * v`. -/
theorem tendsto_setIntegral_mul_of_weak_L2_unif {K : Set (ℝ × ℝ)}
    (hKMeas : MeasurableSet K) (hKFin : volume K < ⊤)
    {u : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (huLp : ∀ n, MemLp (u n) 2 (volume.restrict K))
    (hgLp : MemLp g 2 (volume.restrict K))
    (huNorm : ∀ n, ‖(huLp n).toLp (u n)‖ ≤ M)
    (hWeak : ∀ v : Lp ℝ 2 (volume.restrict K),
      Tendsto (fun n => ⟪v, (huLp n).toLp (u n)⟫_ℝ) atTop (𝓝 ⟪v, hgLp.toLp g⟫_ℝ))
    {v : ℕ → ℝ × ℝ → ℝ} {v₀ : ℝ × ℝ → ℝ}
    (hvLp : ∀ n, MemLp (v n) 2 (volume.restrict K))
    (hv₀Lp : MemLp v₀ 2 (volume.restrict K))
    (hvUnif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ K, |v n p - v₀ p| ≤ ε) :
    Tendsto (fun n => ∫ p in K, u n p * v n p) atTop (𝓝 (∫ p in K, g p * v₀ p)) := by
  -- Rewrite `∫_K f * h = ⟪h.toLp, f.toLp⟫_ℝ` for `L²(K)` functions!
  have hInnerEq (f h : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.restrict K)) (hh : MemLp h 2 (volume.restrict K)) :
      (∫ p in K, f p * h p) = ⟪hh.toLp h, hf.toLp f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with p hp1 hp2
    rw [RCLike.inner_apply, conj_trivial, hp1, hp2]
  have hLim0 : Tendsto (fun n => ∫ p in K, u n p * v₀ p) atTop (𝓝 (∫ p in K, g p * v₀ p)) := by
    have hEq : (fun n => ∫ p in K, u n p * v₀ p) = fun n => ⟪hv₀Lp.toLp v₀, (huLp n).toLp (u n)⟫_ℝ := by
      funext n; exact hInnerEq (u n) v₀ (huLp n) hv₀Lp
    rw [hEq, hInnerEq g v₀ hgLp hv₀Lp]
    exact hWeak (hv₀Lp.toLp v₀)
  -- Show `∫_K u n * (v n - v₀) → 0` by Cauchy–Schwarz!
  have hDiffZero : Tendsto (fun n => (∫ p in K, u n p * v n p) - (∫ p in K, u n p * v₀ p)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let V : ℝ := Real.sqrt (volume.real K)
    have hV0 : 0 ≤ V := Real.sqrt_nonneg _
    let η : ℝ := ε / (2 * (M + 1) * (V + 1))
    have hηPos : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := hvUnif η hηPos
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hSubEq : (∫ p in K, u n p * v n p) - (∫ p in K, u n p * v₀ p) =
        ⟪(hvLp n).toLp (v n) - hv₀Lp.toLp v₀, (huLp n).toLp (u n)⟫_ℝ := by
      rw [hInnerEq (u n) (v n) (huLp n) (hvLp n), hInnerEq (u n) v₀ (huLp n) hv₀Lp, inner_sub_left]
    rw [hSubEq]
    have hDiffNorm : ‖(hvLp n).toLp (v n) - hv₀Lp.toLp v₀‖ ≤ η * V := by
      have hSq : ‖(hvLp n).toLp (v n) - hv₀Lp.toLp v₀‖ ^ 2 ≤ (η * V) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hAE : ∀ᵐ p ∂(volume.restrict K),
            inner ℝ (((hvLp n).toLp (v n) - hv₀Lp.toLp v₀) p) (((hvLp n).toLp (v n) - hv₀Lp.toLp v₀) p) ≤ η ^ 2 := by
          filter_upwards [Lp.coeFn_sub ((hvLp n).toLp (v n)) (hv₀Lp.toLp v₀), (hvLp n).coeFn_toLp,
            hv₀Lp.coeFn_toLp, ae_restrict_mem hKMeas] with p hsub hp1 hp2 hpK
          rw [hsub, Pi.sub_apply, hp1, hp2, RCLike.inner_apply, conj_trivial, ← sq]
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hN n hn p hpK) 2
        have hInt1 : Integrable (fun p => inner ℝ (((hvLp n).toLp (v n) - hv₀Lp.toLp v₀) p)
            (((hvLp n).toLp (v n) - hv₀Lp.toLp v₀) p)) (volume.restrict K) :=
          L2.integrable_inner _ _
        have hIntC : Integrable (fun _ : ℝ × ℝ => η ^ 2) (volume.restrict K) := by
          haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKFin⟩
          exact integrable_const (η ^ 2)
        refine (integral_mono_ae hInt1 hIntC hAE).trans ?_
        rw [setIntegral_const, smul_eq_mul, mul_pow]
        dsimp only [V]
        rw [Real.sq_sqrt measureReal_nonneg]
        ring_nf; exact le_rfl
      have hL := Real.sqrt_le_sqrt hSq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hηPos.le hV0)] at hL
      exact hL
    have hCS := (abs_real_inner_le_norm ((hvLp n).toLp (v n) - hv₀Lp.toLp v₀) ((huLp n).toLp (u n))).trans
      (mul_le_mul hDiffNorm (huNorm n) (norm_nonneg _) (mul_nonneg hηPos.le hV0))
    have hLt : η * V * M < ε := by
      dsimp only [η]
      have h1 : V * M < 2 * (M + 1) * (V + 1) := by nlinarith only [hM, hV0]
      have hEq : ε / (2 * (M + 1) * (V + 1)) * V * M = (ε * (V * M)) / (2 * (M + 1) * (V + 1)) := by ring
      rw [hEq, div_lt_iff₀ (by positivity)]
      nlinarith only [hε, h1]
    exact hCS.trans_lt hLt
  have hAdd := hDiffZero.add hLim0
  simpa only [sub_add_cancel, zero_add] using hAdd

/-- For any compactly supported `C¹` function `ψ` with `tsupport ψ ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂`,
its grid samples and forward difference quotients converge uniformly on all of `ℝ × ℝ`
to `ψ`, `∂_t ψ`, and `∂_y ψ` as `max ht hy → 0`. -/
lemma gridCellConst_C1c_approx {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hSupp : HasCompactSupport ψ)
    (hSub : tsupport ψ ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ {M N : ℕ},
      let h_t := (t₂ - t₁) / ((M + 1 : ℕ) : ℝ)
      let h_y := (y₂ - y₁) / ((N + 1 : ℕ) : ℝ)
      h_t < h₀ → h_y < h₀ →
      let ψ_g : GridFn M N := fun i j => ψ (t₁ + (i.val : ℝ) * h_t, y₁ + (j.val : ℝ) * h_y)
      (∀ i j, isGridBoundary i j → ψ_g i j = 0) ∧
      (∀ p : ℝ × ℝ, |gridCellConst t₁ h_t y₁ h_y ψ_g p - ψ p| ≤ ε) ∧
      (∀ p : ℝ × ℝ, |gridCellConst t₁ h_t y₁ h_y (discDt h_t ψ_g) p - deriv (fun t => ψ (t, p.2)) p.1| ≤ ε) ∧
      (∀ p : ℝ × ℝ, |gridCellConst t₁ h_t y₁ h_y (discDy h_y ψ_g) p - deriv (fun y => ψ (p.1, y)) p.2| ≤ ε) := by
  intro ε hε
  obtain ⟨δ, hδPos, htδ, hyδ, hKsub⟩ := exists_margin_of_compact_subset_Ioo ht hy hSupp hSub
  -- Continuous compactly supported functions `ψ`, `∂_t ψ`, `∂_y ψ` are uniformly continuous on `ℝ × ℝ`!
  let ψ_t (p : ℝ × ℝ) : ℝ := deriv (fun t => ψ (t, p.2)) p.1
  let ψ_y (p : ℝ × ℝ) : ℝ := deriv (fun y => ψ (p.1, y)) p.2
  have hDiff (p : ℝ × ℝ) : DifferentiableAt ℝ ψ p := hψ.differentiable one_ne_zero p
  have hψt_eq (p : ℝ × ℝ) : ψ_t p = fderiv ℝ ψ p (1, 0) := by
    have h1 : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hDiff p).hasFDerivAt.comp_hasDerivAt p.1 h1).deriv
  have hψy_eq (p : ℝ × ℝ) : ψ_y p = fderiv ℝ ψ p (0, 1) := by
    have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hDiff p).hasFDerivAt.comp_hasDerivAt p.2 h1).deriv
  have hContψ : Continuous ψ := hψ.continuous
  have hContψt : Continuous ψ_t := by
    have hF : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
    simpa only [funext hψt_eq] using hF.clm_apply continuous_const
  have hContψy : Continuous ψ_y := by
    have hF : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
    simpa only [funext hψy_eq] using hF.clm_apply continuous_const
  have hSupp_t : HasCompactSupport ψ_t := by
    refine HasCompactSupport.of_support_subset_isCompact hSupp fun p hp => ?_
    by_contra hNot
    have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
    obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
    have hEv : (fun t => ψ (t, p.2)) =ᶠ[𝓝 p.1] (fun _ => 0) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds p.1 hrPos) fun t ht => ?_
      have hMem : (t, p.2) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact Metric.mem_ball.mp ht
      exact image_eq_zero_of_notMem_tsupport (hrBall hMem)
    have hZero : ψ_t p = 0 := by unfold ψ_t; rw [hEv.deriv_eq, deriv_const]
    exact hp hZero
  have hSupp_y : HasCompactSupport ψ_y := by
    refine HasCompactSupport.of_support_subset_isCompact hSupp fun p hp => ?_
    by_contra hNot
    have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
    obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
    have hEv : (fun y => ψ (p.1, y)) =ᶠ[𝓝 p.2] (fun _ => 0) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds p.2 hrPos) fun y hy => ?_
      have hMem : (p.1, y) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact Metric.mem_ball.mp hy
      exact image_eq_zero_of_notMem_tsupport (hrBall hMem)
    have hZero : ψ_y p = 0 := by unfold ψ_y; rw [hEv.deriv_eq, deriv_const]
    exact hp hZero
  have hUCψ := hSupp.uniformContinuous_of_continuous hContψ
  have hUCψt := hSupp_t.uniformContinuous_of_continuous hContψt
  have hUCψy := hSupp_y.uniformContinuous_of_continuous hContψy
  rw [Metric.uniformContinuous_iff] at hUCψ hUCψt hUCψy
  obtain ⟨δ₀, hδ₀Pos, hδ₀⟩ := hUCψ ε hε
  obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUCψt ε hε
  obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := hUCψy ε hε
  let h₀ := min (δ / 2) (min (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2)))
  have hh₀Pos : 0 < h₀ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨h₀, hh₀Pos, fun {M N} => ?_⟩
  intro h_t h_y hhtLt hhyLt ψ_g
  have hhtPos : 0 < h_t := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos M))
  have hhyPos : 0 < h_y := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos N))
  have hhδ : h_t < δ / 2 ∧ h_y < δ / 2 :=
    ⟨hhtLt.trans_le (min_le_left _ _), hhyLt.trans_le (min_le_left _ _)⟩
  have hhδ₀ : h_t < δ₀ / 2 ∧ h_y < δ₀ / 2 :=
    ⟨hhtLt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
     hhyLt.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hhδ₁ : h_t < δ₁ / 2 ∧ h_y < δ₁ / 2 :=
    ⟨hhtLt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
     hhyLt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hhδ₂ : h_t < δ₂ / 2 ∧ h_y < δ₂ / 2 :=
    ⟨hhtLt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
     hhyLt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hNotSupp_of_edge (p : ℝ × ℝ) (hOut : p.1 < t₁ + 2 * δ ∨ t₂ - 2 * δ < p.1 ∨ p.2 < y₁ + 2 * δ ∨ y₂ - 2 * δ < p.2) :
      p ∉ tsupport ψ := fun hMem => by
    have hIn := hKsub hMem
    rcases hOut with h | h | h | h
    · linarith only [h, hIn.1.1]
    · linarith only [h, hIn.1.2]
    · linarith only [h, hIn.2.1]
    · linarith only [h, hIn.2.2]
  have hZeroOutside (p : ℝ × ℝ) (hOut : p.1 < t₁ + 2 * δ ∨ t₂ - 2 * δ < p.1 ∨ p.2 < y₁ + 2 * δ ∨ y₂ - 2 * δ < p.2) :
      ψ p = 0 ∧ ψ_t p = 0 ∧ ψ_y p = 0 := by
    have hNot := hNotSupp_of_edge p hOut
    refine ⟨image_eq_zero_of_notMem_tsupport hNot, ?_, ?_⟩
    · by_contra hne
      have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
      obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
      have hEv : (fun t => ψ (t, p.2)) =ᶠ[𝓝 p.1] (fun _ => 0) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds p.1 hrPos) fun t ht =>
          image_eq_zero_of_notMem_tsupport (hrBall (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact Metric.mem_ball.mp ht))
      exact hne (by unfold ψ_t; rw [hEv.deriv_eq, deriv_const])
    · by_contra hne
      have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
      obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
      have hEv : (fun y => ψ (p.1, y)) =ᶠ[𝓝 p.2] (fun _ => 0) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds p.2 hrPos) fun y hy =>
          image_eq_zero_of_notMem_tsupport (hrBall (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact Metric.mem_ball.mp hy))
      exact hne (by unfold ψ_y; rw [hEv.deriv_eq, deriv_const])
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Boundary vanishing:
    intro i j hb
    unfold ψ_g
    refine (hZeroOutside _ ?_).1
    rcases hb with hi0 | hiEnd | hj0 | hjEnd
    · left; rw [hi0]; simp; linarith only [hδPos]
    · right; left
      have hEnd : t₁ + (i.val : ℝ) * h_t = t₂ := by
        rw [hiEnd]; dsimp only [h_t]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos M)).ne']; ring
      rw [hEnd]; linarith only [hδPos]
    · right; right; left; rw [hj0]; simp; linarith only [hδPos]
    · right; right; right
      have hEnd : y₁ + (j.val : ℝ) * h_y = y₂ := by
        rw [hjEnd]; dsimp only [h_y]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos N)).ne']; ring
      rw [hEnd]; linarith only [hδPos]
  · -- (2) Uniform approximation of `ψ`:
    intro p
    by_cases hIn : ∃ (i : Fin (M + 2)) (j : Fin (N + 2)), p ∈ gridCell t₁ h_t y₁ h_y i.val j.val
    · rcases hIn with ⟨i, j, hpC⟩
      rw [gridCellConst_apply_mem hhtPos hhyPos ψ_g hpC]
      have hDist : dist (t₁ + (i.val : ℝ) * h_t, y₁ + (j.val : ℝ) * h_y) p < δ₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpC
        have h1 : |t₁ + (i.val : ℝ) * h_t - p.1| ≤ h_t := by
          rw [abs_le]; push_cast at hpC; rw [add_mul, one_mul] at hpC
          exact ⟨by linarith only [hpC.1.2], by linarith only [hpC.1.1, hhtPos]⟩
        have h2 : |y₁ + (j.val : ℝ) * h_y - p.2| ≤ h_y := by
          rw [abs_le]; push_cast at hpC; rw [add_mul, one_mul] at hpC
          exact ⟨by linarith only [hpC.2.2], by linarith only [hpC.2.1, hhyPos]⟩
        exact max_lt (h1.trans_lt (by linarith only [hhδ₀.1, hδ₀Pos])) (h2.trans_lt (by linarith only [hhδ₀.2, hδ₀Pos]))
      exact le_of_lt (by simpa only [Real.dist_eq] using hδ₀ hDist)
    · push_neg at hIn
      have hZ : gridCellConst t₁ h_t y₁ h_y ψ_g p = 0 := by
        unfold gridCellConst
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hIn i j) _
      rw [hZ, zero_sub, abs_neg]
      have hOut : p.1 < t₁ + 2 * δ ∨ t₂ - 2 * δ < p.1 ∨ p.2 < y₁ + 2 * δ ∨ y₂ - 2 * δ < p.2 := by
        by_contra hNot; push_neg at hNot
        let i_n := ⌊(p.1 - t₁) / h_t⌋₊
        let j_n := ⌊(p.2 - y₁) / h_y⌋₊
        have hiLt : i_n < M + 2 := by
          have h1 : (p.1 - t₁) / h_t < ((M + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ hhtPos]
            have hEq : ((M + 1 : ℕ) : ℝ) * h_t = t₂ - t₁ := by
              dsimp only [h_t]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos M)).ne']
            linarith only [hNot.2.1, hδPos, hEq]
          have h2 : (i_n : ℝ) < ((M + 1 : ℕ) : ℝ) :=
            (Nat.floor_le (div_nonneg (by linarith only [hNot.1, hδPos]) hhtPos.le)).trans_lt h1
          have h3 : i_n < M + 1 := by exact_mod_cast h2
          omega
        have hjLt : j_n < N + 2 := by
          have h1 : (p.2 - y₁) / h_y < ((N + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ hhyPos]
            have hEq : ((N + 1 : ℕ) : ℝ) * h_y = y₂ - y₁ := by
              dsimp only [h_y]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos N)).ne']
            linarith only [hNot.2.2.2, hδPos, hEq]
          have h2 : (j_n : ℝ) < ((N + 1 : ℕ) : ℝ) :=
            (Nat.floor_le (div_nonneg (by linarith only [hNot.2.2.1, hδPos]) hhyPos.le)).trans_lt h1
          have h3 : j_n < N + 1 := by exact_mod_cast h2
          omega
        refine hIn ⟨i_n, hiLt⟩ ⟨j_n, hjLt⟩ ?_
        simp only [gridCell, Set.mem_prod, Set.mem_Ico]
        have hNnT : 0 ≤ (p.1 - t₁) / h_t := div_nonneg (by linarith only [hNot.1, hδPos]) hhtPos.le
        have hNnY : 0 ≤ (p.2 - y₁) / h_y := div_nonneg (by linarith only [hNot.2.2.1, hδPos]) hhyPos.le
        have ht1 := (le_div_iff₀ hhtPos).mp (Nat.floor_le hNnT)
        have ht2 := (div_lt_iff₀ hhtPos).mp (Nat.lt_floor_add_one ((p.1 - t₁) / h_t))
        have hy1 := (le_div_iff₀ hhyPos).mp (Nat.floor_le hNnY)
        have hy2 := (div_lt_iff₀ hhyPos).mp (Nat.lt_floor_add_one ((p.2 - y₁) / h_y))
        exact ⟨⟨by linarith only [ht1], by push_cast; linarith only [ht2]⟩,
          ⟨by linarith only [hy1], by push_cast; linarith only [hy2]⟩⟩
      rw [(hZeroOutside p hOut).1, abs_zero]; exact hε.le
  · -- (3) Uniform approximation of `∂_t ψ` by `discDt h_t ψ_g` (via MVT!):
    intro p
    by_cases hIn : ∃ (i : Fin (M + 1)) (j : Fin (N + 2)), p ∈ gridCell t₁ h_t y₁ h_y i.val j.val
    · rcases hIn with ⟨i, j, hpC⟩
      rw [gridCellConst_apply_mem hhtPos hhyPos (discDt h_t ψ_g) hpC]
      let a := t₁ + (i.val : ℝ) * h_t
      let b := t₁ + ((i.val + 1 : ℕ) : ℝ) * h_t
      let y := y₁ + (j.val : ℝ) * h_y
      have hab : a < b := by dsimp only [a, b]; push_cast; nlinarith only [hhtPos]
      have hba : b - a = h_t := by dsimp only [a, b]; push_cast; ring
      have hDiffOn : ∀ t ∈ Ioo a b, HasDerivAt (fun s => ψ (s, y)) (ψ_t (t, y)) t := fun t _ =>
        ((hDiff (t, y)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).congr_deriv (hψt_eq (t, y)).symm
      have hContOn : ContinuousOn (fun s => ψ (s, y)) (Icc a b) :=
        (hContψ.comp (continuous_id.prodMk continuous_const)).continuousOn
      obtain ⟨c, hcMem, hcEq⟩ := exists_hasDerivAt_eq_slope (fun s => ψ (s, y)) (fun t => ψ_t (t, y)) hab hContOn hDiffOn
      have hDiscEq : discDt h_t ψ_g i j = ψ_t (c, y) := by
        unfold discDt ψ_g
        simpa only [Fin.val_succ, Fin.coe_castSucc, a, b, y, hba] using hcEq.symm
      rw [hDiscEq]
      have hDist : dist (c, y) p < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpC
        have h1 : |c - p.1| ≤ h_t := by
          rw [abs_le]; exact ⟨by linarith only [hcMem.1, hpC.1.2, hba], by linarith only [hcMem.2, hpC.1.1, hba]⟩
        have h2 : |y - p.2| ≤ h_y := by
          rw [abs_le]; dsimp only [y]; push_cast at hpC; rw [add_mul, one_mul] at hpC
          exact ⟨by linarith only [hpC.2.2], by linarith only [hpC.2.1, hhyPos]⟩
        exact max_lt (h1.trans_lt (by linarith only [hhδ₁.1, hδ₁Pos])) (h2.trans_lt (by linarith only [hhδ₁.2, hδ₁Pos]))
      exact le_of_lt (by simpa only [Real.dist_eq] using hδ₁ hDist)
    · push_neg at hIn
      have hZ : gridCellConst t₁ h_t y₁ h_y (discDt h_t ψ_g) p = 0 := by
        unfold gridCellConst
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hIn i j) _
      rw [hZ, zero_sub, abs_neg]
      have hOut : p.1 < t₁ + 2 * δ ∨ t₂ - 2 * δ < p.1 ∨ p.2 < y₁ + 2 * δ ∨ y₂ - 2 * δ < p.2 := by
        by_contra hNot; push_neg at hNot
        let i_n := ⌊(p.1 - t₁) / h_t⌋₊
        let j_n := ⌊(p.2 - y₁) / h_y⌋₊
        have hiLt : i_n < M + 1 := by
          have h1 : (p.1 - t₁) / h_t < ((M + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ hhtPos]
            have hEq : ((M + 1 : ℕ) : ℝ) * h_t = t₂ - t₁ := by
              dsimp only [h_t]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos M)).ne']
            linarith only [hNot.2.1, hδPos, hEq]
          exact_mod_cast (Nat.floor_le (div_nonneg (by linarith only [hNot.1, hδPos]) hhtPos.le)).trans_lt h1
        have hjLt : j_n < N + 2 := by
          have h1 : (p.2 - y₁) / h_y < ((N + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ hhyPos]
            have hEq : ((N + 1 : ℕ) : ℝ) * h_y = y₂ - y₁ := by
              dsimp only [h_y]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos N)).ne']
            linarith only [hNot.2.2.2, hδPos, hEq]
          have h2 : j_n < N + 1 := by
            exact_mod_cast (Nat.floor_le (div_nonneg (by linarith only [hNot.2.2.1, hδPos]) hhyPos.le)).trans_lt h1
          omega
        refine hIn ⟨i_n, hiLt⟩ ⟨j_n, hjLt⟩ ?_
        simp only [gridCell, Set.mem_prod, Set.mem_Ico]
        have hNnT : 0 ≤ (p.1 - t₁) / h_t := div_nonneg (by linarith only [hNot.1, hδPos]) hhtPos.le
        have hNnY : 0 ≤ (p.2 - y₁) / h_y := div_nonneg (by linarith only [hNot.2.2.1, hδPos]) hhyPos.le
        have ht1 := (le_div_iff₀ hhtPos).mp (Nat.floor_le hNnT)
        have ht2 := (div_lt_iff₀ hhtPos).mp (Nat.lt_floor_add_one ((p.1 - t₁) / h_t))
        have hy1 := (le_div_iff₀ hhyPos).mp (Nat.floor_le hNnY)
        have hy2 := (div_lt_iff₀ hhyPos).mp (Nat.lt_floor_add_one ((p.2 - y₁) / h_y))
        exact ⟨⟨by linarith only [ht1], by push_cast; linarith only [ht2]⟩,
          ⟨by linarith only [hy1], by push_cast; linarith only [hy2]⟩⟩
      change |ψ_t p| ≤ ε
      rw [(hZeroOutside p hOut).2.1, abs_zero]; exact hε.le
  · -- (4) Uniform approximation of `∂_y ψ` by `discDy h_y ψ_g` (via MVT!):
    intro p
    by_cases hIn : ∃ (i : Fin (M + 2)) (j : Fin (N + 1)), p ∈ gridCell t₁ h_t y₁ h_y i.val j.val
    · rcases hIn with ⟨i, j, hpC⟩
      rw [gridCellConst_apply_mem hhtPos hhyPos (discDy h_y ψ_g) hpC]
      let t := t₁ + (i.val : ℝ) * h_t
      let a := y₁ + (j.val : ℝ) * h_y
      let b := y₁ + ((j.val + 1 : ℕ) : ℝ) * h_y
      have hab : a < b := by dsimp only [a, b]; push_cast; nlinarith only [hhyPos]
      have hba : b - a = h_y := by dsimp only [a, b]; push_cast; ring
      have hDiffOn : ∀ y ∈ Ioo a b, HasDerivAt (fun s => ψ (t, s)) (ψ_y (t, y)) y := fun y _ =>
        ((hDiff (t, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))).congr_deriv (hψy_eq (t, y)).symm
      have hContOn : ContinuousOn (fun s => ψ (t, s)) (Icc a b) :=
        (hContψ.comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨c, hcMem, hcEq⟩ := exists_hasDerivAt_eq_slope (fun s => ψ (t, s)) (fun y => ψ_y (t, y)) hab hContOn hDiffOn
      have hDiscEq : discDy h_y ψ_g i j = ψ_y (t, c) := by
        unfold discDy ψ_g
        simpa only [Fin.val_succ, Fin.coe_castSucc, t, a, b, hba] using hcEq.symm
      rw [hDiscEq]
      have hDist : dist (t, c) p < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpC
        have h1 : |t - p.1| ≤ h_t := by
          rw [abs_le]; dsimp only [t]; push_cast at hpC; rw [add_mul, one_mul] at hpC
          exact ⟨by linarith only [hpC.1.2], by linarith only [hpC.1.1, hhtPos]⟩
        have h2 : |c - p.2| ≤ h_y := by
          rw [abs_le]; exact ⟨by linarith only [hcMem.1, hpC.2.2, hba], by linarith only [hcMem.2, hpC.2.1, hba]⟩
        exact max_lt (h1.trans_lt (by linarith only [hhδ₂.1, hδ₂Pos])) (h2.trans_lt (by linarith only [hhδ₂.2, hδ₂Pos]))
      exact le_of_lt (by simpa only [Real.dist_eq] using hδ₂ hDist)
    · push_neg at hIn
      have hZ : gridCellConst t₁ h_t y₁ h_y (discDy h_y ψ_g) p = 0 := by
        unfold gridCellConst
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hIn i j) _
      rw [hZ, zero_sub, abs_neg]
      have hOut : p.1 < t₁ + 2 * δ ∨ t₂ - 2 * δ < p.1 ∨ p.2 < y₁ + 2 * δ ∨ y₂ - 2 * δ < p.2 := by
        by_contra hNot; push_neg at hNot
        let i_n := ⌊(p.1 - t₁) / h_t⌋₊
        let j_n := ⌊(p.2 - y₁) / h_y⌋₊
        have hiLt : i_n < M + 2 := by
          have h1 : (p.1 - t₁) / h_t < ((M + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ hhtPos]
            have hEq : ((M + 1 : ℕ) : ℝ) * h_t = t₂ - t₁ := by
              dsimp only [h_t]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos M)).ne']
            linarith only [hNot.2.1, hδPos, hEq]
          have h2 : i_n < M + 1 := by
            exact_mod_cast (Nat.floor_le (div_nonneg (by linarith only [hNot.1, hδPos]) hhtPos.le)).trans_lt h1
          omega
        have hjLt : j_n < N + 1 := by
          have h1 : (p.2 - y₁) / h_y < ((N + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ hhyPos]
            have hEq : ((N + 1 : ℕ) : ℝ) * h_y = y₂ - y₁ := by
              dsimp only [h_y]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos N)).ne']
            linarith only [hNot.2.2.2, hδPos, hEq]
          exact_mod_cast (Nat.floor_le (div_nonneg (by linarith only [hNot.2.2.1, hδPos]) hhyPos.le)).trans_lt h1
        refine hIn ⟨i_n, hiLt⟩ ⟨j_n, hjLt⟩ ?_
        simp only [gridCell, Set.mem_prod, Set.mem_Ico]
        have hNnT : 0 ≤ (p.1 - t₁) / h_t := div_nonneg (by linarith only [hNot.1, hδPos]) hhtPos.le
        have hNnY : 0 ≤ (p.2 - y₁) / h_y := div_nonneg (by linarith only [hNot.2.2.1, hδPos]) hhyPos.le
        have ht1 := (le_div_iff₀ hhtPos).mp (Nat.floor_le hNnT)
        have ht2 := (div_lt_iff₀ hhtPos).mp (Nat.lt_floor_add_one ((p.1 - t₁) / h_t))
        have hy1 := (le_div_iff₀ hhyPos).mp (Nat.floor_le hNnY)
        have hy2 := (div_lt_iff₀ hhyPos).mp (Nat.lt_floor_add_one ((p.2 - y₁) / h_y))
        exact ⟨⟨by linarith only [ht1], by push_cast; linarith only [ht2]⟩,
          ⟨by linarith only [hy1], by push_cast; linarith only [hy2]⟩⟩
      change |ψ_y p| ≤ ε
      rw [(hZeroOutside p hOut).2.2, abs_zero]; exact hε.le

/-! ### Part 4: Interior Uniform Hölder Equicontinuity from Discrete Widman + Morrey -/

/-- Any positive natural number `k` is bracketed by `k ≤ 3 ^ d ≤ 3 * k` for some `d : ℕ`. -/
lemma exists_pow_three_bracket (k : ℕ) (hk : 1 ≤ k) :
    ∃ d : ℕ, k ≤ 3 ^ d ∧ 3 ^ d ≤ 3 * k := by
  classical
  have hEx : ∃ d : ℕ, k ≤ 3 ^ d := ⟨k, (Nat.lt_pow_self (by decide : 1 < 3)).le⟩
  let d := Nat.find hEx
  have hd : k ≤ 3 ^ d := Nat.find_spec hEx
  refine ⟨d, hd, ?_⟩
  cases hd0 : d with
  | zero => simp; omega
  | succ d' =>
    have hLt : ¬(k ≤ 3 ^ d') := Nat.find_min hEx (by omega : d' < d)
    rw [pow_succ']; omega

/-- If all four corners of cell `(i, j)` lie within `B` of `c`, then `gridBilinear` at any
point `p` in that cell lies within `B` of `c`. -/
lemma gridBilinear_sub_abs_le_of_cell_corners {M N : ℕ} {t₁ t₂ y₁ y₂ B c : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (u : GridFn M N)
    {i : ℕ} (hi : i ≤ M) {j : ℕ} (hj : j ≤ N) {p : ℝ × ℝ}
    (hp1 : t₁ + (i : ℝ) * ((t₂ - t₁) / ((M + 1 : ℕ) : ℝ)) ≤ p.1)
    (hp2 : p.1 ≤ t₁ + ((i + 1 : ℕ) : ℝ) * ((t₂ - t₁) / ((M + 1 : ℕ) : ℝ)))
    (hp3 : y₁ + (j : ℝ) * ((y₂ - y₁) / ((N + 1 : ℕ) : ℝ)) ≤ p.2)
    (hp4 : p.2 ≤ y₁ + ((j + 1 : ℕ) : ℝ) * ((y₂ - y₁) / ((N + 1 : ℕ) : ℝ)))
    (h00 : |u ⟨i, by omega⟩ ⟨j, by omega⟩ - c| ≤ B)
    (h10 : |u ⟨i + 1, by omega⟩ ⟨j, by omega⟩ - c| ≤ B)
    (h01 : |u ⟨i, by omega⟩ ⟨j + 1, by omega⟩ - c| ≤ B)
    (h11 : |u ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ - c| ≤ B) :
    |gridBilinear t₁ t₂ y₁ y₂ u p - c| ≤ B := by
  let h_t := (t₂ - t₁) / ((M + 1 : ℕ) : ℝ)
  let h_y := (y₂ - y₁) / ((N + 1 : ℕ) : ℝ)
  have hhtPos : 0 < h_t := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos M))
  have hhyPos : 0 < h_y := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos N))
  let s_t := (p.1 - t₁) / h_t
  let s_y := (p.2 - y₁) / h_y
  have hst1 : (i : ℝ) ≤ s_t := (le_div_iff₀ hhtPos).mpr (by linarith only [hp1])
  have hst2 : s_t ≤ ((i + 1 : ℕ) : ℝ) := (div_le_iff₀ hhtPos).mpr (by linarith only [hp2])
  have hsy1 : (j : ℝ) ≤ s_y := (le_div_iff₀ hhyPos).mpr (by linarith only [hp3])
  have hsy2 : s_y ≤ ((j + 1 : ℕ) : ℝ) := (div_le_iff₀ hhyPos).mpr (by linarith only [hp4])
  have hstClamp : max 0 (min ((M + 1 : ℕ) : ℝ) s_t) = s_t := by
    rw [min_eq_right (hst2.trans (by exact_mod_cast (show i + 1 ≤ M + 1 by omega))),
      max_eq_right ((Nat.cast_nonneg i).trans hst1)]
  have hsyClamp : max 0 (min ((N + 1 : ℕ) : ℝ) s_y) = s_y := by
    rw [min_eq_right (hsy2.trans (by exact_mod_cast (show j + 1 ≤ N + 1 by omega))),
      max_eq_right ((Nat.cast_nonneg j).trans hsy1)]
  have hConv {a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : |a - c| ≤ B) (hb : |b - c| ≤ B) :
      |((1 - θ) * a + θ * b) - c| ≤ B := by
    have hEq : ((1 - θ) * a + θ * b) - c = (1 - θ) * (a - c) + θ * (b - c) := by ring
    rw [hEq]
    have hTri := abs_add_le ((1 - θ) * (a - c)) (θ * (b - c))
    have hAbs1 : |1 - θ| = 1 - θ := abs_of_nonneg (by linarith only [hθ1])
    have hAbs2 : |θ| = θ := abs_of_nonneg hθ0
    rw [abs_mul, abs_mul, hAbs1, hAbs2] at hTri
    have h1 := mul_le_mul_of_nonneg_left ha (by linarith only [hθ1] : 0 ≤ 1 - θ)
    have h2 := mul_le_mul_of_nonneg_left hb hθ0
    have hSumB : (1 - θ) * B + θ * B = B := by ring
    linarith only [hTri, h1, h2, hSumB]
  have hθt0 : 0 ≤ s_t - (i : ℝ) := sub_nonneg.mpr hst1
  have hθt1 : s_t - (i : ℝ) ≤ 1 := by push_cast at hst2; linarith only [hst2]
  have hθy0 : 0 ≤ s_y - (j : ℝ) := sub_nonneg.mpr hsy1
  have hθy1 : s_y - (j : ℝ) ≤ 1 := by push_cast at hsy2; linarith only [hsy2]
  unfold gridBilinear linInterp1D
  dsimp only
  change |eval1D (fun i' => eval1D (fun j' => u i' j') (max 0 (min ((N + 1 : ℕ) : ℝ) s_y)))
      (max 0 (min ((M + 1 : ℕ) : ℝ) s_t)) - c| ≤ B
  rw [hstClamp, hsyClamp, eval1D_eq_on_cell _ hi hst1 hst2,
    eval1D_eq_on_cell _ hj hsy1 hsy2, eval1D_eq_on_cell _ hj hsy1 hsy2]
  exact hConv hθt0 hθt1 (hConv hθy0 hθy1 h00 h01) (hConv hθy0 hθy1 h10 h11)

set_option maxHeartbeats 400000 in
/-- Uniform interior oscillation decay for `gridBilinear` of ANY solution `w` of
`discLinElliptic ht hy a w = 0`: for every decay depth `s : ℕ`, whenever `p, q` lie in
`[t₁ + 2δ, t₂ - 2δ] × [y₁ + 2δ, y₂ - 2δ]` with `dist p q ≤ δ / (36 * κ * 3 ^ (s + 2))`
and `max ht hy ≤ δ / (36 * 3 ^ (s + 2))`,
`|gridBilinear w p - gridBilinear w q| ≤ (63 / (1 - √θ)) * √(κ * E_tot) * (√θ) ^ s`. -/
theorem gridBilinear_interior_osc_of_linElliptic {M N : ℕ} {t₁ t₂ y₁ y₂ δ lam Lam κ W : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hδ : 0 < δ) (hlam : 0 < lam) (hW : 0 ≤ W)
    (hκ1 : 1 ≤ κ)
    (hκt : ((t₂ - t₁) / ((M + 1 : ℕ) : ℝ)) / ((y₂ - y₁) / ((N + 1 : ℕ) : ℝ)) ≤ κ)
    (hκy : ((y₂ - y₁) / ((N + 1 : ℕ) : ℝ)) / ((t₂ - t₁) / ((M + 1 : ℕ) : ℝ)) ≤ κ)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ}
    (haLo : ∀ i j, lam ≤ a i j) (haHi : ∀ i j, a i j ≤ Lam)
    {w : GridFn M N}
    (hEL : ∀ i j, discLinElliptic ((t₂ - t₁) / ((M + 1 : ℕ) : ℝ)) ((y₂ - y₁) / ((N + 1 : ℕ) : ℝ)) a w i j = 0)
    (hwBdd : ∀ i j, |w i j| ≤ W)
    {s : ℕ} {p q : ℝ × ℝ}
    (hp : p ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ))
    (hq : q ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ))
    (hMeshT : (t₂ - t₁) / ((M + 1 : ℕ) : ℝ) ≤ δ / (36 * (3 : ℝ) ^ (s + 2)))
    (hMeshY : (y₂ - y₁) / ((N + 1 : ℕ) : ℝ) ≤ δ / (36 * (3 : ℝ) ^ (s + 2)))
    (hDistPQ : dist p q ≤ δ / (36 * κ * (3 : ℝ) ^ (s + 2))) :
    let K_c : ℝ := (1600000 * max 1 Lam * κ ^ 2) / min 1 lam
    let θ : ℝ := K_c / (1 + K_c)
    let E_tot : ℝ := (400 * max 1 Lam * κ / min 1 lam) * W ^ 2
    |gridBilinear t₁ t₂ y₁ y₂ w p - gridBilinear t₁ t₂ y₁ y₂ w q| ≤
      (63 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s := by
  intro K_c θ E_tot
  let h_t := (t₂ - t₁) / ((M + 1 : ℕ) : ℝ)
  let h_y := (y₂ - y₁) / ((N + 1 : ℕ) : ℝ)
  have hhtPos : 0 < h_t := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos M))
  have hhyPos : 0 < h_y := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos N))
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hKcPos : 0 < K_c := by dsimp only [K_c]; positivity
  have hθ0 : 0 ≤ θ := div_nonneg hKcPos.le (by linarith only [hKcPos])
  have hθ1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith)
  have hqLe1 : Real.sqrt θ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hθ1.le
  have hqPos1 : 0 < 1 - Real.sqrt θ := sub_pos.mpr (by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hθ0 hθ1)
  have hEtotNN : 0 ≤ E_tot := by dsimp only [E_tot]; positivity
  -- Snap `p` and `q` to their containing cell bottom-left corners `(i₁, j₁)` and `(i₂, j₂)`.
  let i₁ := min M ⌊(p.1 - t₁) / h_t⌋₊
  let j₁ := min N ⌊(p.2 - y₁) / h_y⌋₊
  let i₂ := min M ⌊(q.1 - t₁) / h_t⌋₊
  let j₂ := min N ⌊(q.2 - y₁) / h_y⌋₊
  have hSnap (r_pt : ℝ × ℝ) (hr : r_pt ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ)) :
      let ii := min M ⌊(r_pt.1 - t₁) / h_t⌋₊
      let jj := min N ⌊(r_pt.2 - y₁) / h_y⌋₊
      t₁ + (ii : ℝ) * h_t ≤ r_pt.1 ∧ r_pt.1 ≤ t₁ + ((ii + 1 : ℕ) : ℝ) * h_t ∧
      y₁ + (jj : ℝ) * h_y ≤ r_pt.2 ∧ r_pt.2 ≤ y₁ + ((jj + 1 : ℕ) : ℝ) * h_y ∧
      (ii : ℝ) * h_t ≥ 2 * δ - h_t ∧ (((M + 1 - ii : ℕ) : ℝ) * h_t ≥ 2 * δ) ∧
      (jj : ℝ) * h_y ≥ 2 * δ - h_y ∧ (((N + 1 - jj : ℕ) : ℝ) * h_y ≥ 2 * δ) ∧
      ii = ⌊(r_pt.1 - t₁) / h_t⌋₊ ∧ jj = ⌊(r_pt.2 - y₁) / h_y⌋₊ := by
    intro ii jj
    have hMht : ((M + 1 : ℕ) : ℝ) * h_t = t₂ - t₁ := by
      dsimp only [h_t]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos M)).ne']
    have hNhy : ((N + 1 : ℕ) : ℝ) * h_y = y₂ - y₁ := by
      dsimp only [h_y]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos N)).ne']
    have hhtLeδ : h_t ≤ δ := hMeshT.trans (div_le_self hδ.le (by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (s + 2) := one_le_pow₀ (by norm_num)
      linarith only [this]))
    have hhyLeδ : h_y ≤ δ := hMeshY.trans (div_le_self hδ.le (by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (s + 2) := one_le_pow₀ (by norm_num)
      linarith only [this]))
    have hflI_lt : ⌊(r_pt.1 - t₁) / h_t⌋₊ ≤ M := by
      have h1 : (r_pt.1 - t₁) / h_t < ((M + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hhtPos, hMht]; linarith only [hr.1.2, hδ]
      have h2 : (⌊(r_pt.1 - t₁) / h_t⌋₊ : ℝ) < ((M + 1 : ℕ) : ℝ) :=
        (Nat.floor_le (div_nonneg (by linarith only [hr.1.1, hδ]) hhtPos.le)).trans_lt h1
      have h3 : ⌊(r_pt.1 - t₁) / h_t⌋₊ < M + 1 := by exact_mod_cast h2
      omega
    have hflJ_lt : ⌊(r_pt.2 - y₁) / h_y⌋₊ ≤ N := by
      have h1 : (r_pt.2 - y₁) / h_y < ((N + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hhyPos, hNhy]; linarith only [hr.2.2, hδ]
      have h2 : (⌊(r_pt.2 - y₁) / h_y⌋₊ : ℝ) < ((N + 1 : ℕ) : ℝ) :=
        (Nat.floor_le (div_nonneg (by linarith only [hr.2.1, hδ]) hhyPos.le)).trans_lt h1
      have h3 : ⌊(r_pt.2 - y₁) / h_y⌋₊ < N + 1 := by exact_mod_cast h2
      omega
    have hiiEq : ii = ⌊(r_pt.1 - t₁) / h_t⌋₊ := min_eq_right hflI_lt
    have hjjEq : jj = ⌊(r_pt.2 - y₁) / h_y⌋₊ := min_eq_right hflJ_lt
    have hi1 : (ii : ℝ) * h_t ≤ r_pt.1 - t₁ := by
      rw [hiiEq]; exact (le_div_iff₀ hhtPos).mp (Nat.floor_le (div_nonneg (by linarith only [hr.1.1, hδ]) hhtPos.le))
    have hi2 : r_pt.1 - t₁ ≤ ((ii + 1 : ℕ) : ℝ) * h_t := by
      rw [hiiEq]; push_cast; exact (div_le_iff₀ hhtPos).mp (Nat.lt_floor_add_one _).le
    have hj1 : (jj : ℝ) * h_y ≤ r_pt.2 - y₁ := by
      rw [hjjEq]; exact (le_div_iff₀ hhyPos).mp (Nat.floor_le (div_nonneg (by linarith only [hr.2.1, hδ]) hhyPos.le))
    have hj2 : r_pt.2 - y₁ ≤ ((jj + 1 : ℕ) : ℝ) * h_y := by
      rw [hjjEq]; push_cast; exact (div_le_iff₀ hhyPos).mp (Nat.lt_floor_add_one _).le
    refine ⟨by linarith only [hi1], by linarith only [hi2], by linarith only [hj1], by linarith only [hj2],
      by push_cast at hi2; linarith only [hi2, hr.1.1], ?_, by push_cast at hj2; linarith only [hj2, hr.2.1], ?_, hiiEq, hjjEq⟩
    · rw [Nat.cast_sub (by omega : ii ≤ M + 1), sub_mul, hMht]; linarith only [hi1, hr.1.2]
    · rw [Nat.cast_sub (by omega : jj ≤ N + 1), sub_mul, hNhy]; linarith only [hj1, hr.2.2]
  obtain ⟨hp1, hp2, hp3, hp4, hpLoI, hpHiI, hpLoJ, hpHiJ, hi₁Eq, hj₁Eq⟩ := hSnap p hp
  obtain ⟨hq1, hq2, hq3, hq4, hqLoI, hqHiI, hqLoJ, hqHiJ, hi₂Eq, hj₂Eq⟩ := hSnap q hq
  -- Helper: any node `(a, b)` with `a ∈ {i₁, i₁+1, i₂, i₂+1}` and `b ∈ {j₁, j₁+1, j₂, j₂+1}` has `2 * r < a, M+1-a, b, N+1-b`
  -- whenever `(r : ℝ) * h_t ≤ δ / 2` and `(r : ℝ) * h_y ≤ δ / 2`!
  have hSafeMargin {r : ℕ} (hrt : (r : ℝ) * h_t ≤ δ / 2) (hry : (r : ℝ) * h_y ≤ δ / 2)
      {ii jj : ℕ} (hLoI : (ii : ℝ) * h_t ≥ 2 * δ - h_t) (hHiI : ((M + 1 - ii : ℕ) : ℝ) * h_t ≥ 2 * δ)
      (hLoJ : (jj : ℝ) * h_y ≥ 2 * δ - h_y) (hHiJ : ((N + 1 - jj : ℕ) : ℝ) * h_y ≥ 2 * δ)
      (hiiLe : ii ≤ M) (hjjLe : jj ≤ N) {da db : ℕ} (hda : da ≤ 1) (hdb : db ≤ 1) :
      2 * r < ii + da ∧ ii + da + 2 * r < M + 1 ∧ 2 * r < jj + db ∧ jj + db + 2 * r < N + 1 := by
    have hhtSmall : h_t ≤ δ / 2 := hMeshT.trans (div_le_div_of_nonneg_left hδ.le two_pos (by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (s + 2) := one_le_pow₀ (by norm_num)
      linarith only [this]))
    have hhySmall : h_y ≤ δ / 2 := hMeshY.trans (div_le_div_of_nonneg_left hδ.le two_pos (by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (s + 2) := one_le_pow₀ (by norm_num)
      linarith only [this]))
    have h1 : ((2 * r : ℕ) : ℝ) < ((ii + da : ℕ) : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hhtPos.le
      push_cast; nlinarith only [hrt, hLoI, hhtSmall, hδ, Nat.cast_nonneg (α := ℝ) da, hhtPos]
    have h2 : ((ii + da + 2 * r : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hhtPos.le
      rw [Nat.cast_sub (by omega : ii ≤ M + 1), sub_mul] at hHiI
      have hdaR : (da : ℝ) ≤ 1 := by exact_mod_cast hda
      push_cast at hHiI ⊢; nlinarith only [hrt, hHiI, hhtSmall, hδ, hdaR, hhtPos]
    have h3 : ((2 * r : ℕ) : ℝ) < ((jj + db : ℕ) : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hhyPos.le
      push_cast; nlinarith only [hry, hLoJ, hhySmall, hδ, Nat.cast_nonneg (α := ℝ) db, hhyPos]
    have h4 : ((jj + db + 2 * r : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hhyPos.le
      rw [Nat.cast_sub (by omega : jj ≤ N + 1), sub_mul] at hHiJ
      have hdbR : (db : ℝ) ≤ 1 := by exact_mod_cast hdb
      push_cast at hHiJ ⊢; nlinarith only [hry, hHiJ, hhySmall, hδ, hdbR, hhyPos]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  -- Helper: bound `|w a₁ b₁ - w a₂ b₂|` via `discLinElliptic_interior_holder` + `discLinElliptic_boxEnergy_le_of_bound`!
  have hNodePair (a₁ a₂ : Fin (M + 2)) (b₁ b₂ : Fin (N + 2)) {d : ℕ}
      (hD : gridLinfDist a₁.val b₁.val a₂.val b₂.val ≤ 3 ^ d)
      (hM1 : 2 * 3 ^ (d + 1 + s) < a₁.val ∧ a₁.val + 2 * 3 ^ (d + 1 + s) < M + 1 ∧
             2 * 3 ^ (d + 1 + s) < b₁.val ∧ b₁.val + 2 * 3 ^ (d + 1 + s) < N + 1)
      (hM2 : 2 * 3 ^ (d + 1 + s) < a₂.val ∧ a₂.val + 2 * 3 ^ (d + 1 + s) < M + 1 ∧
             2 * 3 ^ (d + 1 + s) < b₂.val ∧ b₂.val + 2 * 3 ^ (d + 1 + s) < N + 1) :
      |w a₁ b₁ - w a₂ b₂| ≤ (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s := by
    let m := d + 1 + s
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have h3pos : 1 ≤ 3 ^ m := one_le_pow₀ (by decide : 1 ≤ 3)
    have hE1 : boxEnergy h_t h_y w a₁.val b₁.val (3 ^ m) ≤ E_tot :=
      discLinElliptic_boxEnergy_le_of_bound hhtPos hhyPos hlam hW hκ1 hκt hκy haLo haHi hEL h3pos
        hM1.1 hM1.2.1 hM1.2.2.1 hM1.2.2.2 (fun i j _ => hwBdd i j)
    have hE2 : boxEnergy h_t h_y w a₂.val b₂.val (3 ^ m) ≤ E_tot :=
      discLinElliptic_boxEnergy_le_of_bound hhtPos hhyPos hlam hW hκ1 hκt hκy haLo haHi hEL h3pos
        hM2.1 hM2.2.1 hM2.2.2.1 hM2.2.2.2 (fun i j _ => hwBdd i j)
    have hM1' : 2 * 3 ^ m < a₁.val ∧ a₁.val + 2 * 3 ^ m < M + 1 ∧
        2 * 3 ^ m < b₁.val ∧ b₁.val + 2 * 3 ^ m < N + 1 := hM1
    have hM2' : 2 * 3 ^ m < a₂.val ∧ a₂.val + 2 * 3 ^ m < M + 1 ∧
        2 * 3 ^ m < b₂.val ∧ b₂.val + 2 * 3 ^ m < N + 1 := hM2
    have hH := discLinElliptic_interior_holder hhtPos hhyPos hlam hκ1 hκt hκy haLo haHi hEL hm1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [m]; omega : d + 1 ≤ m) hD hE1 hE2
    simpa only [show m - (d + 1) = s by dsimp only [m]; omega] using hH
  -- (A) Bound cell corners of `p` and `q` (with `d = 0`, `m = s + 1`):
  have h3s1_t : ((3 ^ (0 + 1 + s) : ℕ) : ℝ) * h_t ≤ δ / 2 := by
    have hEq : ((3 ^ (0 + 1 + s) : ℕ) : ℝ) * (δ / (36 * (3 : ℝ) ^ (s + 2))) = δ / 108 := by
      push_cast; rw [show 0 + 1 + s = s + 1 by omega, show s + 2 = (s + 1) + 1 by omega, pow_succ]
      have h3ne : (3 : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h3ne]; ring
    exact (mul_le_mul_of_nonneg_left hMeshT (Nat.cast_nonneg _)).trans (by linarith only [hEq, hδ])
  have h3s1_y : ((3 ^ (0 + 1 + s) : ℕ) : ℝ) * h_y ≤ δ / 2 := by
    have hEq : ((3 ^ (0 + 1 + s) : ℕ) : ℝ) * (δ / (36 * (3 : ℝ) ^ (s + 2))) = δ / 108 := by
      push_cast; rw [show 0 + 1 + s = s + 1 by omega, show s + 2 = (s + 1) + 1 by omega, pow_succ]
      have h3ne : (3 : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h3ne]; ring
    exact (mul_le_mul_of_nonneg_left hMeshY (Nat.cast_nonneg _)).trans (by linarith only [hEq, hδ])
  have hCornerP (da db : ℕ) (hda : da ≤ 1) (hdb : db ≤ 1) :
      |w ⟨i₁ + da, by omega⟩ ⟨j₁ + db, by omega⟩ - w ⟨i₁, by omega⟩ ⟨j₁, by omega⟩| ≤
        (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s :=
    hNodePair ⟨i₁ + da, by omega⟩ ⟨i₁, by omega⟩ ⟨j₁ + db, by omega⟩ ⟨j₁, by omega⟩ (d := 0)
      (by unfold gridLinfDist; simp; omega)
      (hSafeMargin h3s1_t h3s1_y hpLoI hpHiI hpLoJ hpHiJ (min_le_left _ _) (min_le_left _ _) hda hdb)
      (hSafeMargin h3s1_t h3s1_y hpLoI hpHiI hpLoJ hpHiJ (min_le_left _ _) (min_le_left _ _) (Nat.zero_le 1) (Nat.zero_le 1))
  have hCornerQ (da db : ℕ) (hda : da ≤ 1) (hdb : db ≤ 1) :
      |w ⟨i₂ + da, by omega⟩ ⟨j₂ + db, by omega⟩ - w ⟨i₂, by omega⟩ ⟨j₂, by omega⟩| ≤
        (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s :=
    hNodePair ⟨i₂ + da, by omega⟩ ⟨i₂, by omega⟩ ⟨j₂ + db, by omega⟩ ⟨j₂, by omega⟩ (d := 0)
      (by unfold gridLinfDist; simp; omega)
      (hSafeMargin h3s1_t h3s1_y hqLoI hqHiI hqLoJ hqHiJ (min_le_left _ _) (min_le_left _ _) hda hdb)
      (hSafeMargin h3s1_t h3s1_y hqLoI hqHiI hqLoJ hqHiJ (min_le_left _ _) (min_le_left _ _) (Nat.zero_le 1) (Nat.zero_le 1))
  have hPcell : |gridBilinear t₁ t₂ y₁ y₂ w p - w ⟨i₁, by omega⟩ ⟨j₁, by omega⟩| ≤
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s :=
    gridBilinear_sub_abs_le_of_cell_corners ht hy w (min_le_left _ _) (min_le_left _ _) hp1 hp2 hp3 hp4
      (hCornerP 0 0 (Nat.zero_le 1) (Nat.zero_le 1)) (hCornerP 1 0 le_rfl (Nat.zero_le 1))
      (hCornerP 0 1 (Nat.zero_le 1) le_rfl) (hCornerP 1 1 le_rfl le_rfl)
  have hQcell : |gridBilinear t₁ t₂ y₁ y₂ w q - w ⟨i₂, by omega⟩ ⟨j₂, by omega⟩| ≤
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s :=
    gridBilinear_sub_abs_le_of_cell_corners ht hy w (min_le_left _ _) (min_le_left _ _) hq1 hq2 hq3 hq4
      (hCornerQ 0 0 (Nat.zero_le 1) (Nat.zero_le 1)) (hCornerQ 1 0 le_rfl (Nat.zero_le 1))
      (hCornerQ 0 1 (Nat.zero_le 1) le_rfl) (hCornerQ 1 1 le_rfl le_rfl)
  -- (B) Bound `|w i₁ j₁ - w i₂ j₂|` by bracketing `max 1 (gridLinfDist i₁ j₁ i₂ j₂)` by `3 ^ d`!
  obtain ⟨d, hdGe, hdLe⟩ := exists_pow_three_bracket (max 1 (gridLinfDist i₁ j₁ i₂ j₂)) (le_max_left _ _)
  have hDistPQ1 : |p.1 - q.1| ≤ dist p q := by
    have := le_max_left (dist p.1 q.1) (dist p.2 q.2); rwa [← Prod.dist_eq, Real.dist_eq] at this
  have hDistPQ2 : |p.2 - q.2| ≤ dist p q := by
    have := le_max_right (dist p.1 q.1) (dist p.2 q.2); rwa [← Prod.dist_eq, Real.dist_eq] at this
  have hI_dist : |(i₁ : ℝ) - (i₂ : ℝ)| * h_t ≤ dist p q + h_t := by
    have hMul : |(i₁ : ℝ) - (i₂ : ℝ)| * h_t = |(t₁ + (i₁ : ℝ) * h_t) - (t₁ + (i₂ : ℝ) * h_t)| := by
      calc |(i₁ : ℝ) - (i₂ : ℝ)| * h_t = |(i₁ : ℝ) - (i₂ : ℝ)| * |h_t| := by rw [abs_of_pos hhtPos]
        _ = |((i₁ : ℝ) - (i₂ : ℝ)) * h_t| := (abs_mul _ _).symm
        _ = |(t₁ + (i₁ : ℝ) * h_t) - (t₁ + (i₂ : ℝ) * h_t)| := by congr 1; ring
    rw [hMul, abs_le]
    have h1' := abs_le.mp hDistPQ1
    have hp2' : p.1 ≤ t₁ + (i₁ : ℝ) * h_t + h_t := by
      have hEq : t₁ + ((i₁ + 1 : ℕ) : ℝ) * h_t = t₁ + (i₁ : ℝ) * h_t + h_t := by push_cast; ring
      linarith only [hp2, hEq]
    have hq2' : q.1 ≤ t₁ + (i₂ : ℝ) * h_t + h_t := by
      have hEq : t₁ + ((i₂ + 1 : ℕ) : ℝ) * h_t = t₁ + (i₂ : ℝ) * h_t + h_t := by push_cast; ring
      linarith only [hq2, hEq]
    exact ⟨by linarith only [hp1, hp2', hq1, hq2', h1'.1], by linarith only [hp1, hp2', hq1, hq2', h1'.2]⟩
  have hJ_dist : |(j₁ : ℝ) - (j₂ : ℝ)| * h_y ≤ dist p q + h_y := by
    have hMul : |(j₁ : ℝ) - (j₂ : ℝ)| * h_y = |(y₁ + (j₁ : ℝ) * h_y) - (y₁ + (j₂ : ℝ) * h_y)| := by
      calc |(j₁ : ℝ) - (j₂ : ℝ)| * h_y = |(j₁ : ℝ) - (j₂ : ℝ)| * |h_y| := by rw [abs_of_pos hhyPos]
        _ = |((j₁ : ℝ) - (j₂ : ℝ)) * h_y| := (abs_mul _ _).symm
        _ = |(y₁ + (j₁ : ℝ) * h_y) - (y₁ + (j₂ : ℝ) * h_y)| := by congr 1; ring
    rw [hMul, abs_le]
    have h2' := abs_le.mp hDistPQ2
    have hp4' : p.2 ≤ y₁ + (j₁ : ℝ) * h_y + h_y := by
      have hEq : y₁ + ((j₁ + 1 : ℕ) : ℝ) * h_y = y₁ + (j₁ : ℝ) * h_y + h_y := by push_cast; ring
      linarith only [hp4, hEq]
    have hq4' : q.2 ≤ y₁ + (j₂ : ℝ) * h_y + h_y := by
      have hEq : y₁ + ((j₂ + 1 : ℕ) : ℝ) * h_y = y₁ + (j₂ : ℝ) * h_y + h_y := by push_cast; ring
      linarith only [hq4, hEq]
    exact ⟨by linarith only [hp3, hp4', hq3, hq4', h2'.1], by linarith only [hp3, hp4', hq3, hq4', h2'.2]⟩
  have hMaxEq : ((gridLinfDist i₁ j₁ i₂ j₂ : ℕ) : ℝ) = max |(i₁ : ℝ) - (i₂ : ℝ)| |(j₁ : ℝ) - (j₂ : ℝ)| := by
    unfold gridLinfDist
    have hNatSub (a b : ℕ) : ((max (a - b) (b - a) : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
      rcases le_total a b with h | h
      · rw [Nat.sub_eq_zero_of_le h, max_eq_right (Nat.zero_le _), Nat.cast_sub h,
          abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
      · rw [Nat.sub_eq_zero_of_le h, max_eq_left (Nat.zero_le _), Nat.cast_sub h,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    rw [Nat.cast_max, hNatSub i₂ i₁, hNatSub j₂ j₁, abs_sub_comm (i₂ : ℝ), abs_sub_comm (j₂ : ℝ)]
  have hDistNN : 0 ≤ dist p q := dist_nonneg
  have hGridDistT : ((gridLinfDist i₁ j₁ i₂ j₂ : ℕ) : ℝ) * h_t ≤ κ * dist p q + h_t := by
    have hJt : |(j₁ : ℝ) - (j₂ : ℝ)| * h_t ≤ κ * dist p q + h_t := by
      have hEq : |(j₁ : ℝ) - (j₂ : ℝ)| * h_t = (h_t / h_y) * (|(j₁ : ℝ) - (j₂ : ℝ)| * h_y) := by
        field_simp [hhyPos.ne']
      rw [hEq]
      have hA := mul_le_mul_of_nonneg_left hJ_dist (div_nonneg hhtPos.le hhyPos.le)
      have hB : (h_t / h_y) * (dist p q + h_y) = (h_t / h_y) * dist p q + h_t := by
        rw [mul_add, div_mul_cancel₀ _ hhyPos.ne']
      rw [hB] at hA
      have hC : (h_t / h_y) * dist p q ≤ κ * dist p q := mul_le_mul_of_nonneg_right hκt hDistNN
      linarith only [hA, hC]
    have hIt : |(i₁ : ℝ) - (i₂ : ℝ)| * h_t ≤ κ * dist p q + h_t := by
      have hC := mul_le_mul_of_nonneg_right hκ1 hDistNN
      linarith only [hI_dist, hC]
    rw [hMaxEq, max_mul_of_nonneg _ _ hhtPos.le]
    exact max_le hIt hJt
  have hGridDistY : ((gridLinfDist i₁ j₁ i₂ j₂ : ℕ) : ℝ) * h_y ≤ κ * dist p q + h_y := by
    have hIy : |(i₁ : ℝ) - (i₂ : ℝ)| * h_y ≤ κ * dist p q + h_y := by
      have hEq : |(i₁ : ℝ) - (i₂ : ℝ)| * h_y = (h_y / h_t) * (|(i₁ : ℝ) - (i₂ : ℝ)| * h_t) := by
        field_simp [hhtPos.ne']
      rw [hEq]
      have hA := mul_le_mul_of_nonneg_left hI_dist (div_nonneg hhyPos.le hhtPos.le)
      have hB : (h_y / h_t) * (dist p q + h_t) = (h_y / h_t) * dist p q + h_y := by
        rw [mul_add, div_mul_cancel₀ _ hhtPos.ne']
      rw [hB] at hA
      have hC : (h_y / h_t) * dist p q ≤ κ * dist p q := mul_le_mul_of_nonneg_right hκy hDistNN
      linarith only [hA, hC]
    have hJy : |(j₁ : ℝ) - (j₂ : ℝ)| * h_y ≤ κ * dist p q + h_y := by
      have hC := mul_le_mul_of_nonneg_right hκ1 hDistNN
      linarith only [hJ_dist, hC]
    rw [hMaxEq, max_mul_of_nonneg _ _ hhyPos.le]
    exact max_le hIy hJy
  have hκDist : κ * dist p q ≤ δ / (36 * (3 : ℝ) ^ (s + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hDistPQ (zero_le_one.trans hκ1)
    refine h1.trans_eq ?_
    have hκNe : κ ≠ 0 := (zero_lt_one.trans_le hκ1).ne'
    field_simp [hκNe]
  have h3dR : ((3 ^ d : ℕ) : ℝ) ≤ 3 * (1 + ((gridLinfDist i₁ j₁ i₂ j₂ : ℕ) : ℝ)) := by
    have h1 : 3 ^ d ≤ 3 * (1 + gridLinfDist i₁ j₁ i₂ j₂) :=
      hdLe.trans (Nat.mul_le_mul_left 3 (max_le (by omega) (by omega)))
    exact_mod_cast h1
  have h3Split : ((3 ^ (d + 1 + s) : ℕ) : ℝ) = (3 : ℝ) ^ (s + 1) * ((3 ^ d : ℕ) : ℝ) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have h3m_t : ((3 ^ (d + 1 + s) : ℕ) : ℝ) * h_t ≤ δ / 2 := by
    have h3dH : ((3 ^ d : ℕ) : ℝ) * h_t ≤ 3 * (κ * dist p q + 2 * h_t) := by
      have h1 := mul_le_mul_of_nonneg_right h3dR hhtPos.le
      linarith only [h1, hGridDistT]
    have h3dBound : ((3 ^ d : ℕ) : ℝ) * h_t ≤ 9 * (δ / (36 * (3 : ℝ) ^ (s + 2))) := by
      linarith only [h3dH, hκDist, hMeshT]
    rw [h3Split, mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left h3dBound (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (s + 1))
    have hEq : (3 : ℝ) ^ (s + 1) * (9 * (δ / (36 * (3 : ℝ) ^ (s + 2)))) = δ / 12 := by
      rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
      have h3ne : (3 : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h3ne]; ring
    linarith only [h1, hEq, hδ]
  have h3m_y : ((3 ^ (d + 1 + s) : ℕ) : ℝ) * h_y ≤ δ / 2 := by
    have h3dH : ((3 ^ d : ℕ) : ℝ) * h_y ≤ 3 * (κ * dist p q + 2 * h_y) := by
      have h1 := mul_le_mul_of_nonneg_right h3dR hhyPos.le
      linarith only [h1, hGridDistY]
    have h3dBound : ((3 ^ d : ℕ) : ℝ) * h_y ≤ 9 * (δ / (36 * (3 : ℝ) ^ (s + 2))) := by
      linarith only [h3dH, hκDist, hMeshY]
    rw [h3Split, mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left h3dBound (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (s + 1))
    have hEq : (3 : ℝ) ^ (s + 1) * (9 * (δ / (36 * (3 : ℝ) ^ (s + 2)))) = δ / 12 := by
      rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
      have h3ne : (3 : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h3ne]; ring
    linarith only [h1, hEq, hδ]
  have hCenter : |w ⟨i₁, by omega⟩ ⟨j₁, by omega⟩ - w ⟨i₂, by omega⟩ ⟨j₂, by omega⟩| ≤
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s :=
    hNodePair ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ ⟨j₁, by omega⟩ ⟨j₂, by omega⟩ (d := d)
      ((le_max_right 1 _).trans hdGe)
      (by simpa only [add_zero] using hSafeMargin h3m_t h3m_y hpLoI hpHiI hpLoJ hpHiJ (min_le_left _ _) (min_le_left _ _) (Nat.zero_le 1) (Nat.zero_le 1))
      (by simpa only [add_zero] using hSafeMargin h3m_t h3m_y hqLoI hqHiI hqLoJ hqHiJ (min_le_left _ _) (min_le_left _ _) (Nat.zero_le 1) (Nat.zero_le 1))
  have hTri1 := abs_sub_le (gridBilinear t₁ t₂ y₁ y₂ w p) (w ⟨i₁, by omega⟩ ⟨j₁, by omega⟩) (gridBilinear t₁ t₂ y₁ y₂ w q)
  have hTri2 := abs_sub_le (w ⟨i₁, by omega⟩ ⟨j₁, by omega⟩) (w ⟨i₂, by omega⟩ ⟨j₂, by omega⟩) (gridBilinear t₁ t₂ y₁ y₂ w q)
  rw [abs_sub_comm (w ⟨i₂, by omega⟩ ⟨j₂, by omega⟩) (gridBilinear t₁ t₂ y₁ y₂ w q)] at hTri2
  have hSum63 :
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s +
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s +
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s =
      (63 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s := by ring
  linarith only [hTri1, hTri2, hPcell, hCenter, hQcell, hSum63]

/-! ### Part 5: Discrete-to-Continuum Weak Divergence-Form Elliptic Limit -/

/-- Exact 1D forward-difference summation by parts for sequences with `ψ 0 = ψ (M + 1) = 0`:
`∑_{i : Fin (M+1)} (w(i+1) - w(i)) * ψ(i) = -∑_{i : Fin (M+1)} w(i+1) * (ψ(i+1) - ψ(i))`. -/
lemma sum_by_parts_1d_forward {M : ℕ} (w ψ : Fin (M + 2) → ℝ)
    (hψ0 : ψ 0 = 0) (hψEnd : ψ (Fin.last (M + 1)) = 0) :
    (∑ i : Fin (M + 1), (w i.succ - w i.castSucc) * ψ i.castSucc) =
      -(∑ i : Fin (M + 1), w i.succ * (ψ i.succ - ψ i.castSucc)) := by
  have h1 : (∑ i : Fin (M + 1), (w i.succ - w i.castSucc) * ψ i.castSucc) =
      (∑ i : Fin (M + 1), w i.succ * ψ i.castSucc) - (∑ i : Fin (M + 1), w i.castSucc * ψ i.castSucc) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h2 : (∑ i : Fin (M + 1), w i.succ * (ψ i.succ - ψ i.castSucc)) =
      (∑ i : Fin (M + 1), w i.succ * ψ i.succ) - (∑ i : Fin (M + 1), w i.succ * ψ i.castSucc) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hShift : (∑ i : Fin (M + 1), w i.castSucc * ψ i.castSucc) =
      ∑ i : Fin (M + 1), w i.succ * ψ i.succ := by
    have hL : (∑ i : Fin (M + 1), w i.castSucc * ψ i.castSucc) =
        ∑ i : Fin M, w i.succ.castSucc * ψ i.succ.castSucc := by
      rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero, hψ0, mul_zero, zero_add]
    have hR : (∑ i : Fin (M + 1), w i.succ * ψ i.succ) =
        ∑ i : Fin M, w i.castSucc.succ * ψ i.castSucc.succ := by
      rw [Fin.sum_univ_castSucc]
      have hLast : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
      rw [hLast, hψEnd, mul_zero, add_zero]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEq : i.succ.castSucc = i.castSucc.succ := by ext; simp
    rw [hEq]
  rw [h1, h2, hShift]; ring

lemma gridBilinear_abs_le {M N : ℕ} {t₁ t₂ y₁ y₂ B : ℝ} (u : GridFn M N)
    (hu : ∀ i j, |u i j| ≤ B) (p : ℝ × ℝ) :
    |gridBilinear t₁ t₂ y₁ y₂ u p| ≤ B := by
  unfold gridBilinear linInterp1D; dsimp only
  refine eval1D_abs_le _ (fun i => eval1D_abs_le _ (fun j => hu i j)
    (le_max_left _ _) (max_le (Nat.cast_nonneg _) (min_le_left _ _)))
    (le_max_left _ _) (max_le (Nat.cast_nonneg _) (min_le_left _ _))

lemma gridBilinear_continuous {M N : ℕ} {t₁ t₂ y₁ y₂ : ℝ} (ht : t₁ < t₂) (hy : y₁ < y₂)
    (u : GridFn M N) : Continuous (gridBilinear t₁ t₂ y₁ y₂ u) := by
  let h_t := (t₂ - t₁) / ((M + 1 : ℕ) : ℝ)
  let h_y := (y₂ - y₁) / ((N + 1 : ℕ) : ℝ)
  let M_t : ℝ := ∑ i : Fin (M + 1), ∑ j : Fin (N + 2), |discDt h_t u i j|
  let M_y : ℝ := ∑ i : Fin (M + 2), ∑ j : Fin (N + 1), |discDy h_y u i j|
  have hMt : 0 ≤ M_t := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMy : 0 ≤ M_y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDt (i : Fin (M + 1)) (j : Fin (N + 2)) : |discDt h_t u i j| ≤ M_t :=
    (Finset.single_le_sum (fun j' _ => abs_nonneg (discDt h_t u i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (discDt h_t u i' j')) (Finset.mem_univ i))
  have hDy (i : Fin (M + 2)) (j : Fin (N + 1)) : |discDy h_y u i j| ≤ M_y :=
    (Finset.single_le_sum (fun j' _ => abs_nonneg (discDy h_y u i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (discDy h_y u i' j')) (Finset.mem_univ i))
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (M_t + M_y + 1), div_pos hε (by linarith only [hMt, hMy]), fun q hqp => ?_⟩
  rw [Real.dist_eq]
  have hLip := gridBilinear_lipschitz ht hy hMt hMy u hDt hDy q p
  have h1 : |q.1 - p.1| ≤ dist q p := by
    have := le_max_left (dist q.1 p.1) (dist q.2 p.2); rwa [← Prod.dist_eq, Real.dist_eq] at this
  have h2 : |q.2 - p.2| ≤ dist q p := by
    have := le_max_right (dist q.1 p.1) (dist q.2 p.2); rwa [← Prod.dist_eq, Real.dist_eq] at this
  have hBound : M_t * |q.1 - p.1| + M_y * |q.2 - p.2| ≤ (M_t + M_y) * dist q p := by
    have hA := mul_le_mul_of_nonneg_left h1 hMt
    have hB := mul_le_mul_of_nonneg_left h2 hMy
    linarith only [hA, hB]
  have hLt : (M_t + M_y) * dist q p < ε := by
    have hD := mul_le_mul_of_nonneg_left hqp.le (by linarith only [hMt, hMy] : 0 ≤ M_t + M_y)
    have hStr : (M_t + M_y) * (ε / (M_t + M_y + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hMt, hMy])]
      nlinarith only [hε]
    exact hD.trans_lt hStr
  exact (hLip.trans hBound).trans_lt hLt

/-- Any continuous function on a compact set `K ⊆ ℝ × ℝ` belongs to `L²(K)`. -/
private lemma continuousOn_memLp_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f K) :
    MemLp f 2 (volume.restrict K) := by
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hf.norm).bddAbove
  refine MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) (max C 0) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact (hC ⟨p, hp, rfl⟩).trans (le_max_left _ _)

/-- Any corner `(i + da, j + db)` (`da, db ∈ {0, 1}`) of `gridCell t₀ ht y₀ hy i j`
lies within `(ht, hy)` of any point `p` in that cell. -/
private lemma gridCell_corner_dist_le {t₀ ht y₀ hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    {i j da db : ℕ} (hda : da ≤ 1) (hdb : db ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ gridCell t₀ ht y₀ hy i j) :
    |(t₀ + ((i + da : ℕ) : ℝ) * ht) - p.1| ≤ ht ∧ |(y₀ + ((j + db : ℕ) : ℝ) * hy) - p.2| ≤ hy := by
  simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hp
  have hdaR : (da : ℝ) ≤ 1 := by exact_mod_cast hda
  have hdbR : (db : ℝ) ≤ 1 := by exact_mod_cast hdb
  have h1 : t₀ + ((i + 1 : ℕ) : ℝ) * ht = t₀ + (i : ℝ) * ht + ht := by push_cast; ring
  have h2 : y₀ + ((j + 1 : ℕ) : ℝ) * hy = y₀ + (j : ℝ) * hy + hy := by push_cast; ring
  have h3 : t₀ + ((i + da : ℕ) : ℝ) * ht = t₀ + (i : ℝ) * ht + (da : ℝ) * ht := by push_cast; ring
  have h4 : y₀ + ((j + db : ℕ) : ℝ) * hy = y₀ + (j : ℝ) * hy + (db : ℝ) * hy := by push_cast; ring
  constructor
  · rw [h3, abs_le]; constructor <;> nlinarith only [hp.1.1, hp.1.2, h1, hht, hdaR, Nat.cast_nonneg (α := ℝ) da]
  · rw [h4, abs_le]; constructor <;> nlinarith only [hp.2.1, hp.2.2, h2, hhy, hdbR, Nat.cast_nonneg (α := ℝ) db]

/-- If `f k > 0` and `f k → 0`, then along any strictly increasing subsequence `φ`, `f (φ n) < ε` eventually. -/
private lemma eventually_subseq_lt_of_tendsto_zero {f : ℕ → ℝ} {φ : ℕ → ℕ}
    (hf0 : Tendsto f atTop (𝓝 0)) (hfPos : ∀ k, 0 < f k) (hφ : StrictMono φ)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, f (φ n) < ε := by
  have hLim := hf0.comp hφ.tendsto_atTop
  rw [Metric.tendsto_atTop] at hLim
  obtain ⟨N, hN⟩ := hLim ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (hfPos (φ n))] at h
  exact h

/-- Compatibility of weak `L²` limits across nested measurable sets `S₁ ⊆ S₂`. -/
private lemma lp_weak_limit_restrict_eq {S₁ S₂ : Set (ℝ × ℝ)}
    (hS₁ : MeasurableSet S₁) (hSub : S₁ ⊆ S₂)
    (f₁ : Lp ℝ 2 (volume.restrict S₁)) (f₂ : Lp ℝ 2 (volume.restrict S₂))
    (seq : ℕ → ℝ × ℝ → ℝ)
    (hSeq1 : ∀ n, MemLp (seq n) 2 (volume.restrict S₁))
    (hSeq2 : ∀ n, MemLp (seq n) 2 (volume.restrict S₂))
    (hW1 : ∀ v : Lp ℝ 2 (volume.restrict S₁),
      Tendsto (fun n => ⟪v, (hSeq1 n).toLp (seq n)⟫_ℝ) atTop (𝓝 ⟪v, f₁⟫_ℝ))
    (hW2 : ∀ v : Lp ℝ 2 (volume.restrict S₂),
      Tendsto (fun n => ⟪v, (hSeq2 n).toLp (seq n)⟫_ℝ) atTop (𝓝 ⟪v, f₂⟫_ℝ)) :
    (f₁ : ℝ × ℝ → ℝ) =ᵐ[volume.restrict S₁] (f₂ : ℝ × ℝ → ℝ) := by
  have hfmK : MemLp (f₂ : ℝ × ℝ → ℝ) 2 (volume.restrict S₁) :=
    (Lp.memLp f₂).mono_measure (Measure.restrict_mono hSub le_rfl)
  have hEqLp : f₁ = hfmK.toLp (f₂ : ℝ × ℝ → ℝ) := by
    apply ext_inner_left ℝ
    intro v
    have hvExtLp : MemLp (Set.indicator S₁ (v : ℝ × ℝ → ℝ)) 2 (volume.restrict S₂) := by
      have h1 : MemLp (v : ℝ × ℝ → ℝ) 2 ((volume.restrict S₂).restrict S₁) := by
        rw [Measure.restrict_restrict_of_subset hSub]; exact Lp.memLp v
      exact (memLp_indicator_iff_restrict hS₁.nullMeasurableSet).mpr h1
    let v_ext := hvExtLp.toLp (Set.indicator S₁ (v : ℝ × ℝ → ℝ))
    have hSeqInner (n : ℕ) : ⟪v, (hSeq1 n).toLp (seq n)⟫_ℝ = ⟪v_ext, (hSeq2 n).toLp (seq n)⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have hL : (∫ p in S₁, inner ℝ (v p) (((hSeq1 n).toLp (seq n)) p)) =
          ∫ p in S₁, (v : ℝ × ℝ → ℝ) p * seq n p := by
        refine integral_congr_ae ?_
        filter_upwards [(hSeq1 n).coeFn_toLp] with p hp
        rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
      have hR : (∫ p in S₂, inner ℝ (v_ext p) (((hSeq2 n).toLp (seq n)) p)) =
          ∫ p in S₁, (v : ℝ × ℝ → ℝ) p * seq n p := by
        have h1 : (∫ p in S₂, inner ℝ (v_ext p) (((hSeq2 n).toLp (seq n)) p)) =
            ∫ p in S₂, Set.indicator S₁ (fun q => (v : ℝ × ℝ → ℝ) q * seq n q) p := by
          refine integral_congr_ae ?_
          filter_upwards [hvExtLp.coeFn_toLp, (hSeq2 n).coeFn_toLp] with p hp1 hp2
          rw [RCLike.inner_apply, conj_trivial, hp1, hp2]
          by_cases hp : p ∈ S₁
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_comm]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
        rw [h1, setIntegral_indicator hS₁, Set.inter_eq_right.mpr hSub]
      rw [hL, hR]
    have hLimM : ⟪v_ext, f₂⟫_ℝ = ⟪v, hfmK.toLp (f₂ : ℝ × ℝ → ℝ)⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have h1 : (∫ p in S₂, inner ℝ (v_ext p) (f₂ p)) =
          ∫ p in S₂, Set.indicator S₁ (fun q => (v : ℝ × ℝ → ℝ) q * (f₂ : ℝ × ℝ → ℝ) q) p := by
        refine integral_congr_ae ?_
        filter_upwards [hvExtLp.coeFn_toLp] with p hp1
        rw [RCLike.inner_apply, conj_trivial, hp1]
        by_cases hp : p ∈ S₁
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_comm]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
      rw [h1, setIntegral_indicator hS₁, Set.inter_eq_right.mpr hSub]
      refine integral_congr_ae ?_
      filter_upwards [hfmK.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
    have hLim1 := hW1 v
    have hLim2 : Tendsto (fun n => ⟪v, (hSeq1 n).toLp (seq n)⟫_ℝ) atTop (𝓝 ⟪v, hfmK.toLp (f₂ : ℝ × ℝ → ℝ)⟫_ℝ) := by
      simp_rw [hSeqInner, ← hLimM]; exact hW2 v_ext
    exact tendsto_nhds_unique hLim1 hLim2
  filter_upwards [hfmK.coeFn_toLp] with p hp
  rw [hEqLp, hp]

set_option maxHeartbeats 800000 in
/-- **Discrete-to-Continuum Linear Divergence-Form Elliptic Limit**:
given a sequence of grid solutions `w k : GridFn (M k) (N k)` of `discLinElliptic (ht k) (hy k) (a k) (w k) = 0`
with `0 < lam ≤ a k ≤ Lam`, `|w k| ≤ W`, `ht k, hy k → 0`, aspect ratio bounded by `κ`, and
`gridCellConst (a k) → a` locally uniformly on `R° = Ioo t₁ t₂ ×ˢ Ioo y₁ y₂`, there exists a
strictly increasing subsequence `φ : ℕ → ℕ`, a locally `C^{0, α}` limit `w` (`gridBilinear (w (φ n)) → w`
locally uniformly on `R°`), and global weak partial derivatives `(g_t, g_y)` satisfying
`IsWeakDivElliptic (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) a w g_t g_y`. -/
theorem exists_weakDivElliptic_limit_of_discrete {t₁ t₂ y₁ y₂ lam Lam κ W : ℝ}
    (ht : t₁ < t₂) (hy : y₁ < y₂) (hlam : 0 < lam) (hW : 0 ≤ W) (hκ1 : 1 ≤ κ)
    {M N : ℕ → ℕ}
    (hMtop : Tendsto M atTop atTop) (hNtop : Tendsto N atTop atTop)
    (hκt : ∀ k, ((t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)) / ((y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)) ≤ κ)
    (hκy : ∀ k, ((y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)) / ((t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)) ≤ κ)
    (a_disc : ∀ k, Fin (M k + 2) → Fin (N k + 1) → ℝ)
    (haLo : ∀ k i j, lam ≤ a_disc k i j) (haHi : ∀ k i j, a_disc k i j ≤ Lam)
    {a : ℝ × ℝ → ℝ} (haCont : ContinuousOn a (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂))
    (haConv : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ p ∈ K,
        |gridCellConst t₁ ((t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)) y₁ ((y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)) (a_disc k) p - a p| ≤ ε)
    (w_disc : ∀ k, GridFn (M k) (N k))
    (hwEL : ∀ k i j, discLinElliptic ((t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)) ((y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)) (a_disc k) (w_disc k) i j = 0)
    (hwBdd : ∀ k i j, |w_disc k i j| ≤ W) :
    let K_c : ℝ := (1600000 * max 1 Lam * κ ^ 2) / min 1 lam
    let θ : ℝ := K_c / (1 + K_c)
    let E_tot : ℝ := (400 * max 1 Lam * κ / min 1 lam) * W ^ 2
    ∃ (φ : ℕ → ℕ) (w g_t g_y : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      ContinuousOn w (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) ∧
      (∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂, |w p| ≤ W) ∧
      (∀ {δ : ℝ}, 0 < δ → ∀ {s : ℕ} {p q : ℝ × ℝ},
        p ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) →
        q ∈ Icc (t₁ + 2 * δ) (t₂ - 2 * δ) ×ˢ Icc (y₁ + 2 * δ) (y₂ - 2 * δ) →
        dist p q ≤ δ / (36 * κ * (3 : ℝ) ^ (s + 2)) →
        |w p - w q| ≤ (63 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ s) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo t₁ t₂ ×ˢ Ioo y₁ y₂ →
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K,
          |gridBilinear t₁ t₂ y₁ y₂ (w_disc (φ n)) p - w p| ≤ ε) ∧
      IsWeakDivElliptic (Ioo t₁ t₂ ×ˢ Ioo y₁ y₂) a w g_t g_y := by
  intro K_c θ E_tot
  let Ω : Set (ℝ × ℝ) := Ioo t₁ t₂ ×ˢ Ioo y₁ y₂
  let ht_seq (k : ℕ) : ℝ := (t₂ - t₁) / ((M k + 1 : ℕ) : ℝ)
  let hy_seq (k : ℕ) : ℝ := (y₂ - y₁) / ((N k + 1 : ℕ) : ℝ)
  have hhtPos (k : ℕ) : 0 < ht_seq k := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hhyPos (k : ℕ) : 0 < hy_seq k := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hhtZero : Tendsto ht_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ((M k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hMtop)
    exact tendsto_const_nhds.div_atTop h1
  have hhyZero : Tendsto hy_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ((N k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hNtop)
    exact tendsto_const_nhds.div_atTop h1
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hKcPos : 0 < K_c := by dsimp only [K_c]; positivity
  have hθ0 : 0 ≤ θ := div_nonneg hKcPos.le (by linarith only [hKcPos])
  have hθ1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith)
  have hq0 : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  have hq1 : Real.sqrt θ < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hθ0 hθ1
  have hqPos1 : 0 < 1 - Real.sqrt θ := sub_pos.mpr hq1
  -- Exhaust `Ω` by compact boxes `K m = [t₁ + 2δ_m, t₂ - 2δ_m] × [y₁ + 2δ_m, y₂ - 2δ_m]`.
  let δ₀ : ℝ := min ((t₂ - t₁) / 8) ((y₂ - y₁) / 8)
  have hδ₀Pos : 0 < δ₀ := lt_min (by linarith only [ht]) (by linarith only [hy])
  let δ_seq (m : ℕ) : ℝ := δ₀ / ((m + 1 : ℕ) : ℝ)
  have hδPos (m : ℕ) : 0 < δ_seq m := div_pos hδ₀Pos (Nat.cast_pos.mpr (Nat.succ_pos m))
  let K_box (m : ℕ) : Set (ℝ × ℝ) :=
    Icc (t₁ + 2 * δ_seq m) (t₂ - 2 * δ_seq m) ×ˢ Icc (y₁ + 2 * δ_seq m) (y₂ - 2 * δ_seq m)
  have hKCompact (m : ℕ) : IsCompact (K_box m) := isCompact_Icc.prod isCompact_Icc
  have hKMeas (m : ℕ) : MeasurableSet (K_box m) := measurableSet_Icc.prod measurableSet_Icc
  have hKFin (m : ℕ) : volume (K_box m) < ⊤ := (hKCompact m).measure_lt_top
  have hKSubΩ (m : ℕ) : K_box m ⊆ Ω := fun p hp => by
    have hd := hδPos m
    exact ⟨⟨by linarith only [hp.1.1, hd], by linarith only [hp.1.2, hd]⟩,
      ⟨by linarith only [hp.2.1, hd], by linarith only [hp.2.2, hd]⟩⟩
  have hKMono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : K_box m₁ ⊆ K_box m₂ := fun p hp => by
    have hδLe : δ_seq m₂ ≤ δ_seq m₁ := div_le_div_of_nonneg_left hδ₀Pos.le
      (Nat.cast_pos.mpr (Nat.succ_pos m₁)) (by exact_mod_cast Nat.succ_le_succ h)
    exact ⟨⟨by linarith only [hp.1.1, hδLe], by linarith only [hp.1.2, hδLe]⟩,
      ⟨by linarith only [hp.2.1, hδLe], by linarith only [hp.2.2, hδLe]⟩⟩
  have hCompactInK (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hSub : K ⊆ Ω) : ∃ m : ℕ, K ⊆ K_box m := by
    obtain ⟨δ, hδp, _, _, hδSub⟩ := exists_margin_of_compact_subset_Ioo ht hy hK hSub
    obtain ⟨m, hm⟩ := exists_nat_gt (δ₀ / δ)
    refine ⟨m, hδSub.trans fun p hp => ?_⟩
    have hδLe : δ_seq m ≤ δ := by
      dsimp only [δ_seq]
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))]
      have h1 : δ₀ < (m : ℝ) * δ := (div_lt_iff₀ hδp).mp hm
      push_cast; nlinarith only [h1, hδp]
    exact ⟨⟨by linarith only [hp.1.1, hδLe], by linarith only [hp.1.2, hδLe]⟩,
      ⟨by linarith only [hp.2.1, hδLe], by linarith only [hp.2.2, hδLe]⟩⟩
  -- Define the bilinear sequence `W_seq k` and piecewise-constant discrete gradients `Gt_seq k, Gy_seq k`.
  let W_seq (k : ℕ) : ℝ × ℝ → ℝ := gridBilinear t₁ t₂ y₁ y₂ (w_disc k)
  let Gt_seq (k : ℕ) : ℝ × ℝ → ℝ := gridCellConst t₁ (ht_seq k) y₁ (hy_seq k) (discDt (ht_seq k) (w_disc k))
  let Gy_seq (k : ℕ) : ℝ × ℝ → ℝ := gridCellConst t₁ (ht_seq k) y₁ (hy_seq k) (discDy (hy_seq k) (w_disc k))
  have hGtLp (m k : ℕ) : MemLp (Gt_seq k) 2 (volume.restrict (K_box m)) :=
    gridCellConst_memLp (hhtPos k) (hhyPos k) _ _
  have hGyLp (m k : ℕ) : MemLp (Gy_seq k) 2 (volume.restrict (K_box m)) :=
    gridCellConst_memLp (hhtPos k) (hhyPos k) _ _
  -- Step 1: On each `K_box m`, `W_seq` is equicontinuous and `Gt_seq, Gy_seq` are bounded in `L²(K_box m)`!
  have hEquiOnK (m : ℕ) : ∀ ε > 0, ∃ r > 0, ∀ k, ∀ p ∈ K_box m, ∀ q ∈ K_box m, dist p q < r →
      |W_seq k p - W_seq k q| ≤ ε := by
    intro ε hε
    let C_osc : ℝ := (63 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot)
    have hCoscNN : 0 ≤ C_osc := mul_nonneg (div_nonneg (by norm_num) hqPos1.le) (Real.sqrt_nonneg _)
    have hPowZero : Tendsto (fun s : ℕ => C_osc * (Real.sqrt θ) ^ s) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C_osc
    rw [Metric.tendsto_atTop] at hPowZero
    obtain ⟨s, hs⟩ := hPowZero ε hε
    have hsBound : C_osc * (Real.sqrt θ) ^ s ≤ ε := by
      have h1 := hs s le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCoscNN (pow_nonneg hq0 s))] at h1
      exact h1.le
    let h_thresh := δ_seq m / (36 * (3 : ℝ) ^ (s + 2))
    have hhThreshPos : 0 < h_thresh := div_pos (hδPos m) (by positivity)
    rw [Metric.tendsto_atTop] at hhtZero hhyZero
    obtain ⟨N₁, hN₁⟩ := hhtZero h_thresh hhThreshPos
    obtain ⟨N₂, hN₂⟩ := hhyZero h_thresh hhThreshPos
    let N₀ := max N₁ N₂
    -- For `k < N₀`, each `W_seq k` is uniformly continuous on compact `K_box m`!
    have hFin (k : ℕ) : ∃ r_k > 0, ∀ p ∈ K_box m, ∀ q ∈ K_box m, dist p q < r_k → |W_seq k p - W_seq k q| ≤ ε := by
      have hUC := (hKCompact m).uniformContinuousOn_of_continuous (gridBilinear_continuous ht hy (w_disc k)).continuousOn
      rw [Metric.uniformContinuousOn_iff] at hUC
      obtain ⟨r_k, hrkPos, hrk⟩ := hUC ε hε
      exact ⟨r_k, hrkPos, fun p hp q hq hd => le_of_lt (by simpa only [Real.dist_eq] using hrk p hp q hq hd)⟩
    choose rFin hrFinPos hrFin using hFin
    let rTail := δ_seq m / (36 * κ * (3 : ℝ) ^ (s + 2))
    have hrTailPos : 0 < rTail := div_pos (hδPos m) (by have := zero_lt_one.trans_le hκ1; positivity)
    -- Simply take `min rTail (min over k < N₀ of rFin k)` via induction on `N₀`!
    have hMinFin : ∃ r_f > 0, ∀ k < N₀, r_f ≤ rFin k := by
      induction N₀ with
      | zero => exact ⟨1, zero_lt_one, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
      | succ n ih =>
        obtain ⟨rf, hrfPos, hrf⟩ := ih
        refine ⟨min rf (rFin n), lt_min hrfPos (hrFinPos n), fun k hk => ?_⟩
        by_cases hkn : k < n
        · exact (min_le_left _ _).trans (hrf k hkn)
        · have hkEq : k = n := by omega
          subst hkEq; exact min_le_right _ _
    obtain ⟨r_f, hrfPos, hrf⟩ := hMinFin
    refine ⟨min rTail r_f, lt_min hrTailPos hrfPos, fun k p hp q hq hd => ?_⟩
    by_cases hk : k < N₀
    · exact hrFin k p hp q hq (hd.trans_le ((min_le_right _ _).trans (hrf k hk)))
    · have hk1 : N₁ ≤ k := (le_max_left N₁ N₂).trans (not_lt.mp hk)
      have hk2 : N₂ ≤ k := (le_max_right N₁ N₂).trans (not_lt.mp hk)
      have hMt : ht_seq k ≤ h_thresh := by
        have := hN₁ k hk1; rw [Real.dist_eq, sub_zero, abs_of_pos (hhtPos k)] at this; exact this.le
      have hMy : hy_seq k ≤ h_thresh := by
        have := hN₂ k hk2; rw [Real.dist_eq, sub_zero, abs_of_pos (hhyPos k)] at this; exact this.le
      exact (gridBilinear_interior_osc_of_linElliptic ht hy (hδPos m) hlam hW hκ1 (hκt k) (hκy k)
        (haLo k) (haHi k) (hwEL k) (hwBdd k) hp hq hMt hMy (hd.le.trans (min_le_left _ _))).trans hsBound
  have hGradBddOnK (m : ℕ) : ∃ B_m : ℝ, 0 ≤ B_m ∧
      (∀ k, ‖(hGtLp m k).toLp (Gt_seq k)‖ ≤ B_m) ∧ (∀ k, ‖(hGyLp m k).toLp (Gy_seq k)‖ ≤ B_m) := by
    let δ' := δ_seq m / 2
    have hδ'Pos : 0 < δ' := half_pos (hδPos m)
    rw [Metric.tendsto_atTop] at hhtZero hhyZero
    obtain ⟨N₁, hN₁⟩ := hhtZero δ' hδ'Pos
    obtain ⟨N₂, hN₂⟩ := hhyZero δ' hδ'Pos
    let N₀ := max N₁ N₂
    let E_m : ℝ := (16 * max 1 Lam / min 1 lam) * (W / δ') ^ 2 * ((t₂ - t₁) + δ') * ((y₂ - y₁) + δ')
    have hEmNN : 0 ≤ E_m := by
      have h1 : 0 < t₂ - t₁ := sub_pos.mpr ht
      have h2 : 0 < y₂ - y₁ := sub_pos.mpr hy
      dsimp only [E_m]; positivity
    have hTail (k : ℕ) (hk : N₀ ≤ k) :
        ‖(hGtLp m k).toLp (Gt_seq k)‖ ≤ Real.sqrt E_m ∧ ‖(hGyLp m k).toLp (Gy_seq k)‖ ≤ Real.sqrt E_m := by
      have hMt : ht_seq k ≤ δ' := by
        have := hN₁ k ((le_max_left N₁ N₂).trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hhtPos k)] at this; exact this.le
      have hMy : hy_seq k ≤ δ' := by
        have := hN₂ k ((le_max_right N₁ N₂).trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hhyPos k)] at this; exact this.le
      have hRect := discLinElliptic_rect_energy_bound ht hy hδ'Pos hlam hW (haLo k) (haHi k) (hwEL k) (hwBdd k)
      have hRectLe : (16 * max 1 Lam / min 1 lam) * (W / δ') ^ 2 * ((t₂ - t₁) + ht_seq k) * ((y₂ - y₁) + hy_seq k) ≤ E_m := by
        dsimp only [E_m]
        have h1 : 0 ≤ (16 * max 1 Lam / min 1 lam) * (W / δ') ^ 2 := by positivity
        have h2 : 0 ≤ (t₂ - t₁) + ht_seq k := add_nonneg (sub_pos.mpr ht).le (hhtPos k).le
        have h3 : 0 ≤ (y₂ - y₁) + δ' := add_nonneg (sub_pos.mpr hy).le hδ'Pos.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hMt]) h1)
          (by linarith only [hMy]) (add_nonneg (sub_pos.mpr hy).le (hhyPos k).le)
          (mul_nonneg h1 (by linarith only [h2, hMt]))
      have hRectE := hRect.trans hRectLe
      have hNormSq (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (K_box m))) :
          ‖hf.toLp f‖ ^ 2 = ∫ p in K_box m, (f p) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with p hp
        rw [RCLike.inner_apply, conj_trivial, hp, sq]
      classical
      have hGtSq : (∫ p in K_box m, (Gt_seq k p) ^ 2) ≤ E_m := by
        refine (setIntegral_gridCellConst_sq_le (hhtPos k) (hhyPos k) _ (hKMeas m)).trans ?_
        refine le_trans ?_ hRectE
        apply mul_le_mul_of_nonneg_left _ (mul_pos (hhtPos k) (hhyPos k)).le
        have hYnn : 0 ≤ ∑ i : Fin (M k + 2), ∑ j : Fin (N k + 1),
            if t₁ + 2 * δ' ≤ t₁ + (i.val : ℝ) * ht_seq k ∧ t₁ + (i.val : ℝ) * ht_seq k ≤ t₂ - 2 * δ' ∧
               y₁ + 2 * δ' ≤ y₁ + (j.val : ℝ) * hy_seq k ∧ y₁ + ((j.val + 1 : ℕ) : ℝ) * hy_seq k ≤ y₂ - 2 * δ'
            then (discDy (hy_seq k) (w_disc k) i j) ^ 2 else 0 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) hYnn
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rcases h1 with ⟨p, hpC, hpK⟩
          simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpC
          simp only [K_box, Set.mem_prod, Set.mem_Icc] at hpK
          have h2δ' : 2 * δ' = δ_seq m := by dsimp only [δ']; ring
          have hEqI : t₁ + ((i.val + 1 : ℕ) : ℝ) * ht_seq k = t₁ + (i.val : ℝ) * ht_seq k + ht_seq k := by push_cast; ring
          have hEqJ : y₁ + ((j.val + 1 : ℕ) : ℝ) * hy_seq k = y₁ + (j.val : ℝ) * hy_seq k + hy_seq k := by push_cast; ring
          change t₁ + 2 * δ' ≤ t₁ + (i.val : ℝ) * ht_seq k ∧
            t₁ + ((i.val + 1 : ℕ) : ℝ) * ht_seq k ≤ t₂ - 2 * δ' ∧
            y₁ + 2 * δ' ≤ y₁ + (j.val : ℝ) * hy_seq k ∧ y₁ + (j.val : ℝ) * hy_seq k ≤ y₂ - 2 * δ'
          exact ⟨by linarith only [hpC.1.2, hEqI, hpK.1.1, hMt, h2δ', hδ'Pos],
            by linarith only [hpC.1.1, hEqI, hpK.1.2, hMt, h2δ', hδ'Pos],
            by linarith only [hpC.2.2, hEqJ, hpK.2.1, hMy, h2δ', hδ'Pos],
            by linarith only [hpC.2.1, hpK.2.2, h2δ', hδ'Pos]⟩
        · exact sq_nonneg _
        · exact le_rfl
      have hGySq : (∫ p in K_box m, (Gy_seq k p) ^ 2) ≤ E_m := by
        refine (setIntegral_gridCellConst_sq_le (hhtPos k) (hhyPos k) _ (hKMeas m)).trans ?_
        refine le_trans ?_ hRectE
        apply mul_le_mul_of_nonneg_left _ (mul_pos (hhtPos k) (hhyPos k)).le
        have hTnn : 0 ≤ ∑ i : Fin (M k + 1), ∑ j : Fin (N k + 2),
            if t₁ + 2 * δ' ≤ t₁ + (i.val : ℝ) * ht_seq k ∧ t₁ + ((i.val + 1 : ℕ) : ℝ) * ht_seq k ≤ t₂ - 2 * δ' ∧
               y₁ + 2 * δ' ≤ y₁ + (j.val : ℝ) * hy_seq k ∧ y₁ + (j.val : ℝ) * hy_seq k ≤ y₂ - 2 * δ'
            then (discDt (ht_seq k) (w_disc k) i j) ^ 2 else 0 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        refine le_add_of_nonneg_of_le hTnn (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rcases h1 with ⟨p, hpC, hpK⟩
          simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpC
          simp only [K_box, Set.mem_prod, Set.mem_Icc] at hpK
          have h2δ' : 2 * δ' = δ_seq m := by dsimp only [δ']; ring
          have hEqI : t₁ + ((i.val + 1 : ℕ) : ℝ) * ht_seq k = t₁ + (i.val : ℝ) * ht_seq k + ht_seq k := by push_cast; ring
          have hEqJ : y₁ + ((j.val + 1 : ℕ) : ℝ) * hy_seq k = y₁ + (j.val : ℝ) * hy_seq k + hy_seq k := by push_cast; ring
          change t₁ + 2 * δ' ≤ t₁ + (i.val : ℝ) * ht_seq k ∧
            t₁ + (i.val : ℝ) * ht_seq k ≤ t₂ - 2 * δ' ∧
            y₁ + 2 * δ' ≤ y₁ + (j.val : ℝ) * hy_seq k ∧ y₁ + ((j.val + 1 : ℕ) : ℝ) * hy_seq k ≤ y₂ - 2 * δ'
          exact ⟨by linarith only [hpC.1.2, hEqI, hpK.1.1, hMt, h2δ', hδ'Pos],
            by linarith only [hpC.1.1, hpK.1.2, h2δ', hδ'Pos],
            by linarith only [hpC.2.2, hEqJ, hpK.2.1, hMy, h2δ', hδ'Pos],
            by linarith only [hpC.2.1, hEqJ, hpK.2.2, hMy, h2δ', hδ'Pos]⟩
        · exact sq_nonneg _
        · exact le_rfl
      constructor
      · rw [← Real.sqrt_sq (norm_nonneg _), hNormSq]; exact Real.sqrt_le_sqrt hGtSq
      · rw [← Real.sqrt_sq (norm_nonneg _), hNormSq]; exact Real.sqrt_le_sqrt hGySq
    let B_m : ℝ := Real.sqrt E_m + ∑ k ∈ Finset.range N₀,
      (‖(hGtLp m k).toLp (Gt_seq k)‖ + ‖(hGyLp m k).toLp (Gy_seq k)‖)
    have hSumNN : 0 ≤ ∑ k ∈ Finset.range N₀, (‖(hGtLp m k).toLp (Gt_seq k)‖ + ‖(hGyLp m k).toLp (Gy_seq k)‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    refine ⟨B_m, add_nonneg (Real.sqrt_nonneg _) hSumNN, fun k => ?_, fun k => ?_⟩
    · by_cases hk : k < N₀
      · have hSingle := Finset.single_le_sum
          (fun j _ => add_nonneg (norm_nonneg ((hGtLp m j).toLp (Gt_seq j))) (norm_nonneg ((hGyLp m j).toLp (Gy_seq j))))
          (Finset.mem_range.mpr hk)
        linarith only [hSingle, Real.sqrt_nonneg E_m, norm_nonneg ((hGyLp m k).toLp (Gy_seq k))]
      · linarith only [(hTail k (not_lt.mp hk)).1, hSumNN]
    · by_cases hk : k < N₀
      · have hSingle := Finset.single_le_sum
          (fun j _ => add_nonneg (norm_nonneg ((hGtLp m j).toLp (Gt_seq j))) (norm_nonneg ((hGyLp m j).toLp (Gy_seq j))))
          (Finset.mem_range.mpr hk)
        linarith only [hSingle, Real.sqrt_nonneg E_m, norm_nonneg ((hGtLp m k).toLp (Gt_seq k))]
      · linarith only [(hTail k (not_lt.mp hk)).2, hSumNN]
  -- Step 2: Inductively refine subsequences across `m = 0, 1, 2, ...` and diagonalize!
  have hStep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ (τ : ℕ → ℕ) (w_m : ℝ × ℝ → ℝ)
        (gt_m gy_m : Lp ℝ 2 (volume.restrict (K_box m))),
        StrictMono τ ∧ ContinuousOn w_m (K_box m) ∧
        (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K_box m, |W_seq (σ (τ n)) p - w_m p| ≤ ε) ∧
        (∀ v : Lp ℝ 2 (volume.restrict (K_box m)),
          Tendsto (fun n => ⟪v, (hGtLp m (σ (τ n))).toLp (Gt_seq (σ (τ n)))⟫_ℝ) atTop (𝓝 ⟪v, gt_m⟫_ℝ)) ∧
        (∀ v : Lp ℝ 2 (volume.restrict (K_box m)),
          Tendsto (fun n => ⟪v, (hGyLp m (σ (τ n))).toLp (Gy_seq (σ (τ n)))⟫_ℝ) atTop (𝓝 ⟪v, gy_m⟫_ℝ)) := by
    intro m σ _
    obtain ⟨τ₁, w_m, hτ₁Mono, hwCont, hwUnif⟩ :=
      exists_subseq_uniform_limit_on_compact (hKCompact m) (fun n => W_seq (σ n))
        (fun n p _ => gridBilinear_abs_le (w_disc (σ n)) (hwBdd (σ n)) p)
        (fun ε hε => by
          obtain ⟨r, hrPos, hr⟩ := hEquiOnK m ε hε
          exact ⟨r, hrPos, fun n p hp q hq hd => hr (σ n) p hp q hq hd⟩)
    obtain ⟨B_m, hBmNN, hGtB, hGyB⟩ := hGradBddOnK m
    obtain ⟨τ₂, gt_m, hτ₂Mono, _, hGtW⟩ :=
      exists_weak_hilbert_subseq (fun n => (hGtLp m (σ (τ₁ n))).toLp (Gt_seq (σ (τ₁ n)))) hBmNN
        (fun n => hGtB (σ (τ₁ n)))
    obtain ⟨τ₃, gy_m, hτ₃Mono, _, hGyW⟩ :=
      exists_weak_hilbert_subseq (fun n => (hGyLp m (σ (τ₁ (τ₂ n)))).toLp (Gy_seq (σ (τ₁ (τ₂ n))))) hBmNN
        (fun n => hGyB (σ (τ₁ (τ₂ n))))
    refine ⟨τ₁ ∘ τ₂ ∘ τ₃, w_m, gt_m, gy_m, hτ₁Mono.comp (hτ₂Mono.comp hτ₃Mono), hwCont, ?_, ?_, ?_⟩
    · intro ε hε
      obtain ⟨N₀, hN₀⟩ := hwUnif ε hε
      exact ⟨N₀, fun n hn p hp => hN₀ (τ₂ (τ₃ n)) (hn.trans ((hτ₃Mono.id_le n).trans (hτ₂Mono.id_le (τ₃ n)))) p hp⟩
    · intro v; exact (hGtW v).comp hτ₃Mono.tendsto_atTop
    · intro v; exact hGyW v
  choose stepSub stepW stepGt stepGy stepMono stepWCont stepWUnif stepGtW stepGyW using hStep
  let tower : ℕ → {σ : ℕ → ℕ // StrictMono σ} := fun m =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun k acc => ⟨acc.1 ∘ stepSub k acc.1 acc.2, acc.2.comp (stepMono k acc.1 acc.2)⟩) m
  have hTowerSub : ∀ k m : ℕ, k ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (tower m).1 = (tower k).1 ∘ ρ := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => exact ⟨id, strictMono_id, by simp⟩
    | succ d ih =>
      obtain ⟨ρ, hρMono, hρEq⟩ := ih (Nat.le_add_right k d)
      refine ⟨ρ ∘ stepSub (k + d) (tower (k + d)).1 (tower (k + d)).2,
        hρMono.comp (stepMono (k + d) (tower (k + d)).1 (tower (k + d)).2), ?_⟩
      change (tower (k + d)).1 ∘ stepSub (k + d) (tower (k + d)).1 (tower (k + d)).2 = _
      funext n
      exact congrArg (fun f => f (stepSub (k + d) (tower (k + d)).1 (tower (k + d)).2 n)) hρEq
  let φ : ℕ → ℕ := fun n => (tower n).1 n
  have hφMono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨ρ, hρMono, hρEq⟩ := hTowerSub n (n + 1) (Nat.le_succ n)
    have hLt : n < ρ (n + 1) := lt_of_le_of_lt (hρMono.id_le n) (hρMono (Nat.lt_succ_self n))
    change (tower n).1 n < (tower (n + 1)).1 (n + 1)
    rw [hρEq, Function.comp_apply]; exact (tower n).2 hLt
  -- Extract the tail property: for every `m`, `(φ n)_{n ≥ m + 1}` is a subsequence of `(tower (m + 1)).1`!
  let wm_fn (m : ℕ) := stepW m (tower m).1 (tower m).2
  let gtm_lp (m : ℕ) := stepGt m (tower m).1 (tower m).2
  let gym_lp (m : ℕ) := stepGy m (tower m).1 (tower m).2
  have hφWUnif (m : ℕ) : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K_box m, |W_seq (φ n) p - wm_fn m p| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := stepWUnif m (tower m).1 (tower m).2 ε hε
    refine ⟨max N₀ (m + 1), fun n hn p hp => ?_⟩
    obtain ⟨ρ, hρMono, hρEq⟩ := hTowerSub (m + 1) n ((le_max_right N₀ (m + 1)).trans hn)
    have hρn : N₀ ≤ ρ n := ((le_max_left N₀ (m + 1)).trans hn).trans (hρMono.id_le n)
    change |W_seq ((tower n).1 n) p - wm_fn m p| ≤ ε
    rw [hρEq, Function.comp_apply]
    exact hN₀ (ρ n) hρn p hp
  have hφGtW (m : ℕ) (v : Lp ℝ 2 (volume.restrict (K_box m))) :
      Tendsto (fun n => ⟪v, (hGtLp m (φ n)).toLp (Gt_seq (φ n))⟫_ℝ) atTop (𝓝 ⟪v, gtm_lp m⟫_ℝ) := by
    have hLim := stepGtW m (tower m).1 (tower m).2 v
    rw [Metric.tendsto_atTop] at hLim ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hLim ε hε
    refine ⟨max N₀ (m + 1), fun n hn => ?_⟩
    obtain ⟨ρ, hρMono, hρEq⟩ := hTowerSub (m + 1) n ((le_max_right N₀ (m + 1)).trans hn)
    have hρn : N₀ ≤ ρ n := ((le_max_left N₀ (m + 1)).trans hn).trans (hρMono.id_le n)
    change dist ⟪v, (hGtLp m ((tower n).1 n)).toLp (Gt_seq ((tower n).1 n))⟫_ℝ ⟪v, gtm_lp m⟫_ℝ < ε
    rw [hρEq, Function.comp_apply]
    exact hN₀ (ρ n) hρn
  have hφGyW (m : ℕ) (v : Lp ℝ 2 (volume.restrict (K_box m))) :
      Tendsto (fun n => ⟪v, (hGyLp m (φ n)).toLp (Gy_seq (φ n))⟫_ℝ) atTop (𝓝 ⟪v, gym_lp m⟫_ℝ) := by
    have hLim := stepGyW m (tower m).1 (tower m).2 v
    rw [Metric.tendsto_atTop] at hLim ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hLim ε hε
    refine ⟨max N₀ (m + 1), fun n hn => ?_⟩
    obtain ⟨ρ, hρMono, hρEq⟩ := hTowerSub (m + 1) n ((le_max_right N₀ (m + 1)).trans hn)
    have hρn : N₀ ≤ ρ n := ((le_max_left N₀ (m + 1)).trans hn).trans (hρMono.id_le n)
    change dist ⟪v, (hGyLp m ((tower n).1 n)).toLp (Gy_seq ((tower n).1 n))⟫_ℝ ⟪v, gym_lp m⟫_ℝ < ε
    rw [hρEq, Function.comp_apply]
    exact hN₀ (ρ n) hρn
  -- Patch `w`, `g_t`, `g_y` across the exhaustion `Ω = ⋃ m, K_box m`!
  classical
  have hMemEx (p : ℝ × ℝ) (hp : p ∈ Ω) : ∃ m : ℕ, p ∈ K_box m := by
    obtain ⟨m, hm⟩ := hCompactInK {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp)
    exact ⟨m, hm (Set.mem_singleton p)⟩
  let w : ℝ × ℝ → ℝ := fun p => if hp : p ∈ Ω then wm_fn (Nat.find (hMemEx p hp)) p else 0
  let g_t : ℝ × ℝ → ℝ := fun p => if hp : p ∈ Ω then (gtm_lp (Nat.find (hMemEx p hp)) : ℝ × ℝ → ℝ) p else 0
  let g_y : ℝ × ℝ → ℝ := fun p => if hp : p ∈ Ω then (gym_lp (Nat.find (hMemEx p hp)) : ℝ × ℝ → ℝ) p else 0
  -- Compatibility: `w = wm_fn m` on `K_box m`, and `g_t =ᵐ gtm_lp m`, `g_y =ᵐ gym_lp m` on `K_box m`!
  have hwCompat (m : ℕ) (p : ℝ × ℝ) (hp : p ∈ K_box m) : w p = wm_fn m p := by
    have hpΩ : p ∈ Ω := hKSubΩ m hp
    dsimp only [w]; rw [dif_pos hpΩ]
    let k := Nat.find (hMemEx p hpΩ)
    have hpk : p ∈ K_box k := Nat.find_spec (hMemEx p hpΩ)
    have hLim1 : Tendsto (fun n => W_seq (φ n) p) atTop (𝓝 (wm_fn k p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hφWUnif k (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => (hN₀ n hn p hpk).trans_lt (half_lt_self hε)⟩
    have hLim2 : Tendsto (fun n => W_seq (φ n) p) atTop (𝓝 (wm_fn m p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hφWUnif m (ε / 2) (half_pos hε)
      exact ⟨N₀, fun n hn => (hN₀ n hn p hp).trans_lt (half_lt_self hε)⟩
    exact tendsto_nhds_unique hLim1 hLim2
  have hgtCompat (m : ℕ) : g_t =ᵐ[volume.restrict (K_box m)] (gtm_lp m : ℝ × ℝ → ℝ) := by
    -- On `K_box m`, every `p ∈ K_box m` has `Nat.find (hMemEx p _) ≤ m`, so `g_t` agrees with `gtm_lp m`
    -- off the finite union `⋃ k ≤ m, {p ∈ K_box k | gtm_lp k p ≠ gtm_lp m p}` of measure 0!
    have hAll : ∀ k ≤ m, ∀ᵐ p ∂(volume.restrict (K_box m)), p ∈ K_box k → (gtm_lp k : ℝ × ℝ → ℝ) p = (gtm_lp m : ℝ × ℝ → ℝ) p := by
      intro k hkm
      have hAE := lp_weak_limit_restrict_eq (hKMeas k) (hKMono hkm) (gtm_lp k) (gtm_lp m) (fun n => Gt_seq (φ n))
        (fun n => hGtLp k (φ n)) (fun n => hGtLp m (φ n)) (hφGtW k) (hφGtW m)
      rw [Filter.EventuallyEq, ae_restrict_iff' (hKMeas k)] at hAE
      rw [ae_restrict_iff' (hKMeas m)]
      filter_upwards [hAE] with p hp _ hpk using hp hpk
    have hFinAE : ∀ᵐ p ∂(volume.restrict (K_box m)), ∀ k ≤ m, p ∈ K_box k →
        (gtm_lp k : ℝ × ℝ → ℝ) p = (gtm_lp m : ℝ × ℝ → ℝ) p :=
      ae_all_iff.mpr fun k => by
        by_cases hkm : k ≤ m
        · exact (hAll k hkm).mono fun p hp _ => hp
        · exact Eventually.of_forall fun _ h => (hkm h).elim
    filter_upwards [hFinAE, ae_restrict_mem (hKMeas m)] with p hp hpm
    have hpΩ : p ∈ Ω := hKSubΩ m hpm
    dsimp only [g_t]; rw [dif_pos hpΩ]
    exact hp (Nat.find (hMemEx p hpΩ)) (Nat.find_min' (hMemEx p hpΩ) hpm) (Nat.find_spec (hMemEx p hpΩ))
  have hgyCompat (m : ℕ) : g_y =ᵐ[volume.restrict (K_box m)] (gym_lp m : ℝ × ℝ → ℝ) := by
    have hAll : ∀ k ≤ m, ∀ᵐ p ∂(volume.restrict (K_box m)), p ∈ K_box k → (gym_lp k : ℝ × ℝ → ℝ) p = (gym_lp m : ℝ × ℝ → ℝ) p := by
      intro k hkm
      have hAE := lp_weak_limit_restrict_eq (hKMeas k) (hKMono hkm) (gym_lp k) (gym_lp m) (fun n => Gy_seq (φ n))
        (fun n => hGyLp k (φ n)) (fun n => hGyLp m (φ n)) (hφGyW k) (hφGyW m)
      rw [Filter.EventuallyEq, ae_restrict_iff' (hKMeas k)] at hAE
      rw [ae_restrict_iff' (hKMeas m)]
      filter_upwards [hAE] with p hp _ hpk using hp hpk
    have hFinAE : ∀ᵐ p ∂(volume.restrict (K_box m)), ∀ k ≤ m, p ∈ K_box k →
        (gym_lp k : ℝ × ℝ → ℝ) p = (gym_lp m : ℝ × ℝ → ℝ) p :=
      ae_all_iff.mpr fun k => by
        by_cases hkm : k ≤ m
        · exact (hAll k hkm).mono fun p hp _ => hp
        · exact Eventually.of_forall fun _ h => (hkm h).elim
    filter_upwards [hFinAE, ae_restrict_mem (hKMeas m)] with p hp hpm
    have hpΩ : p ∈ Ω := hKSubΩ m hpm
    dsimp only [g_y]; rw [dif_pos hpΩ]
    exact hp (Nat.find (hMemEx p hpΩ)) (Nat.find_min' (hMemEx p hpΩ) hpm) (Nat.find_spec (hMemEx p hpΩ))
  -- Assemble all conclusions!
  have hwUnifCompact (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hSub : K ⊆ Ω) :
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |W_seq (φ n) p - w p| ≤ ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := hCompactInK K hK hSub
    obtain ⟨N₀, hN₀⟩ := hφWUnif m ε hε
    exact ⟨N₀, fun n hn p hp => by rw [hwCompat m p (hm hp)]; exact hN₀ n hn p (hm hp)⟩
  have hwContΩ : ContinuousOn w Ω := by
    rw [continuousOn_iff_continuous_restrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨p, hpΩ⟩
    obtain ⟨m, hpm⟩ := hMemEx p hpΩ
    have hOpen : Ioo (t₁ + 2 * δ_seq (m + 1)) (t₂ - 2 * δ_seq (m + 1)) ×ˢ
        Ioo (y₁ + 2 * δ_seq (m + 1)) (y₂ - 2 * δ_seq (m + 1)) ∈ 𝓝 p := by
      have hδLt : δ_seq (m + 1) < δ_seq m := div_lt_div_of_pos_left hδ₀Pos
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.lt_succ_self (m + 1))
      exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith only [hpm.1.1, hδLt], by linarith only [hpm.1.2, hδLt]⟩,
         ⟨by linarith only [hpm.2.1, hδLt], by linarith only [hpm.2.2, hδLt]⟩⟩
    have hSubK : Ioo (t₁ + 2 * δ_seq (m + 1)) (t₂ - 2 * δ_seq (m + 1)) ×ˢ
        Ioo (y₁ + 2 * δ_seq (m + 1)) (y₂ - 2 * δ_seq (m + 1)) ⊆ K_box (m + 1) :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hContM : ContinuousOn w (K_box (m + 1)) :=
      (stepWCont (m + 1) (tower (m + 1)).1 (tower (m + 1)).2).congr fun q hq => hwCompat (m + 1) q hq
    have hAt : ContinuousAt w p := hContM.continuousAt (Filter.mem_of_superset hOpen hSubK)
    exact hAt.comp continuous_subtype_val.continuousAt
  refine ⟨φ, w, g_t, g_y, hφMono, hwContΩ, ?_, ?_, hwUnifCompact, ?_⟩
  · -- Pointwise bound `|w p| ≤ W` on `Ω`:
    intro p hpΩ
    obtain ⟨m, hpm⟩ := hMemEx p hpΩ
    have hLim : Tendsto (fun n => |W_seq (φ n) p|) atTop (𝓝 |w p|) := by
      have hL : Tendsto (fun n => W_seq (φ n) p) atTop (𝓝 (w p)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N₀, hN₀⟩ := hwUnifCompact {p} isCompact_singleton (Set.singleton_subset_iff.mpr hpΩ) (ε / 2) (half_pos hε)
        exact ⟨N₀, fun n hn => (hN₀ n hn p (Set.mem_singleton p)).trans_lt (half_lt_self hε)⟩
      exact hL.abs
    exact le_of_tendsto hLim (Eventually.of_forall fun n => gridBilinear_abs_le (w_disc (φ n)) (hwBdd (φ n)) p)
  · -- Quantitative interior oscillation bound on any `δ`-subrectangle!
    intro δ hδp s p q hp hq hDist
    have hpΩ : p ∈ Ω := ⟨⟨by linarith only [hp.1.1, hδp], by linarith only [hp.1.2, hδp]⟩,
      ⟨by linarith only [hp.2.1, hδp], by linarith only [hp.2.2, hδp]⟩⟩
    have hqΩ : q ∈ Ω := ⟨⟨by linarith only [hq.1.1, hδp], by linarith only [hq.1.2, hδp]⟩,
      ⟨by linarith only [hq.2.1, hδp], by linarith only [hq.2.2, hδp]⟩⟩
    have hLim : Tendsto (fun n => |W_seq (φ n) p - W_seq (φ n) q|) atTop (𝓝 |w p - w q|) := by
      have hLp : Tendsto (fun n => W_seq (φ n) p) atTop (𝓝 (w p)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N₀, hN₀⟩ := hwUnifCompact {p} isCompact_singleton (Set.singleton_subset_iff.mpr hpΩ) (ε / 2) (half_pos hε)
        exact ⟨N₀, fun n hn => (hN₀ n hn p (Set.mem_singleton p)).trans_lt (half_lt_self hε)⟩
      have hLq : Tendsto (fun n => W_seq (φ n) q) atTop (𝓝 (w q)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N₀, hN₀⟩ := hwUnifCompact {q} isCompact_singleton (Set.singleton_subset_iff.mpr hqΩ) (ε / 2) (half_pos hε)
        exact ⟨N₀, fun n hn => (hN₀ n hn q (Set.mem_singleton q)).trans_lt (half_lt_self hε)⟩
      exact (hLp.sub hLq).abs
    let h_th := δ / (36 * (3 : ℝ) ^ (s + 2))
    have hhThPos : 0 < h_th := div_pos hδp (by positivity)
    have hEvT : ∀ᶠ n in atTop, ht_seq (φ n) ≤ h_th := by
      obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hhThPos
      exact eventually_atTop.mpr ⟨N₁, fun n hn => (hN₁ n hn).le⟩
    have hEvY : ∀ᶠ n in atTop, hy_seq (φ n) ≤ h_th := by
      obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hhThPos
      exact eventually_atTop.mpr ⟨N₂, fun n hn => (hN₂ n hn).le⟩
    refine le_of_tendsto hLim ?_
    filter_upwards [hEvT, hEvY] with n hMt hMy
    exact gridBilinear_interior_osc_of_linElliptic ht hy hδp hlam hW hκ1 (hκt (φ n)) (hκy (φ n))
      (haLo (φ n)) (haHi (φ n)) (hwEL (φ n)) (hwBdd (φ n)) hp hq hMt hMy hDist
  · -- Verify `IsWeakDivElliptic Ω a w g_t g_y`!
    have hgtLpK (m : ℕ) : MemLp g_t 2 (volume.restrict (K_box m)) :=
      (Lp.memLp (gtm_lp m)).ae_eq (hgtCompat m).symm
    have hgyLpK (m : ℕ) : MemLp g_y 2 (volume.restrict (K_box m)) :=
      (Lp.memLp (gym_lp m)).ae_eq (hgyCompat m).symm
    have hgtToLp (m : ℕ) : (hgtLpK m).toLp g_t = gtm_lp m := by
      ext1; exact ((hgtLpK m).coeFn_toLp).trans (hgtCompat m)
    have hgyToLp (m : ℕ) : (hgyLpK m).toLp g_y = gym_lp m := by
      ext1; exact ((hgyLpK m).coeFn_toLp).trans (hgyCompat m)
    -- Helper: `gridCellConst (w_disc (φ n))` (and its shifted versions) converge uniformly to `w` on `K_box m`!
    have hCellWConv (m : ℕ) (dt dy : ℕ) (hdt : dt ≤ 1) (hdy : dy ≤ 1) :
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K_box m,
          ∀ (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 1)),
            p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val →
            |w_disc (φ n) ⟨i.val + dt, by omega⟩ ⟨j.val + dy, by omega⟩ - w p| ≤ ε := by
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hwUnifCompact (K_box (m + 1)) (hKCompact (m + 1)) (hKSubΩ (m + 1)) (ε / 2) (half_pos hε)
      have hUC := (hKCompact (m + 1)).uniformContinuousOn_of_continuous (hwContΩ.mono (hKSubΩ (m + 1)))
      rw [Metric.uniformContinuousOn_iff] at hUC
      obtain ⟨r, hrPos, hr⟩ := hUC (ε / 2) (half_pos hε)
      have hδGap : 0 < δ_seq m - δ_seq (m + 1) := sub_pos.mpr (div_lt_div_of_pos_left hδ₀Pos
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.lt_succ_self (m + 1)))
      let h_lim := min (r / 3) (δ_seq m - δ_seq (m + 1))
      have hhLimPos : 0 < h_lim := lt_min (by positivity) hδGap
      obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hhLimPos
      obtain ⟨N₃, hN₃⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hhLimPos
      refine ⟨max N₁ (max N₂ N₃), fun n hn p hp i j hpC => ?_⟩
      have hMt : ht_seq (φ n) < h_lim := hN₂ n ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hn))
      have hMy : hy_seq (φ n) < h_lim := hN₃ n ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hn))
      let q_pt : ℝ × ℝ := (t₁ + ((i.val + dt : ℕ) : ℝ) * ht_seq (φ n), y₁ + ((j.val + dy : ℕ) : ℝ) * hy_seq (φ n))
      have hNodeEq : w_disc (φ n) ⟨i.val + dt, by omega⟩ ⟨j.val + dy, by omega⟩ = W_seq (φ n) q_pt :=
        (gridBilinear_node ht hy (w_disc (φ n)) ⟨i.val + dt, by omega⟩ ⟨j.val + dy, by omega⟩).symm
      obtain ⟨hCornerT, hCornerY⟩ := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) hdt hdy hpC
      have hDistQP : dist q_pt p < r := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (hCornerT.trans_lt (hMt.trans_le ((min_le_left _ _).trans (by linarith only [hrPos]))))
          (hCornerY.trans_lt (hMy.trans_le ((min_le_left _ _).trans (by linarith only [hrPos]))))
      have hqInM1 : q_pt ∈ K_box (m + 1) := by
        have h1' := abs_le.mp (hCornerT.trans (hMt.le.trans (min_le_right _ _)))
        have h2' := abs_le.mp (hCornerY.trans (hMy.le.trans (min_le_right _ _)))
        exact ⟨⟨by linarith only [hp.1.1, h1'.1, hδGap], by linarith only [hp.1.2, h1'.2, hδGap]⟩,
          ⟨by linarith only [hp.2.1, h2'.1, hδGap], by linarith only [hp.2.2, h2'.2, hδGap]⟩⟩
      rw [hNodeEq]
      have hA := hN₁ n ((le_max_left N₁ _).trans hn) q_pt hqInM1
      have hB : |w q_pt - w p| < ε / 2 := by
        simpa only [Real.dist_eq] using hr q_pt hqInM1 p (hKMono (Nat.le_succ m) hp) hDistQP
      have hTri := abs_sub_le (W_seq (φ n) q_pt) (w q_pt) (w p)
      linarith only [hTri, hA, hB]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `w_memLp`:
      intro K hK hSub
      exact continuousOn_memLp_of_isCompact hK (hwContΩ.mono hSub)
    · -- `gt_memLp`:
      intro K hK hSub
      obtain ⟨m, hm⟩ := hCompactInK K hK hSub
      exact (hgtLpK m).mono_measure (Measure.restrict_mono hm le_rfl)
    · -- `gy_memLp`:
      intro K hK hSub
      obtain ⟨m, hm⟩ := hCompactInK K hK hSub
      exact (hgyLpK m).mono_measure (Measure.restrict_mono hm le_rfl)
    · -- `weak_dt`:
      intro ψ hψ hSupp hSub
      obtain ⟨m, hm⟩ := hCompactInK (tsupport ψ) hSupp hSub
      let ψ_t (p : ℝ × ℝ) : ℝ := deriv (fun t => ψ (t, p.2)) p.1
      have hSupp_t : tsupport ψ_t ⊆ tsupport ψ := by
        refine closure_minimal (fun p hp => ?_) (isClosed_tsupport ψ)
        by_contra hNot
        have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
        obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
        have hEv : (fun t => ψ (t, p.2)) =ᶠ[𝓝 p.1] (fun _ => 0) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds p.1 hrPos) fun t ht =>
            image_eq_zero_of_notMem_tsupport (hrBall (by
              rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact Metric.mem_ball.mp ht))
        exact hp (by unfold ψ_t; rw [hEv.deriv_eq, deriv_const])
      -- Restrict integrals to `K_box (m + 1)` (strictly containing `tsupport ψ`)!
      let K := K_box (m + 1)
      have hSuppK : tsupport ψ ⊆ K := hm.trans (hKMono (Nat.le_succ m))
      have hLHS_eq : (∫ p, g_t p * ψ p) = ∫ p in K, g_t p * ψ p := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hSuppK h)), mul_zero]]
      have hRHS_eq : (∫ p, w p * ψ_t p) = ∫ p in K, w p * ψ_t p := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hSuppK (hSupp_t h))), mul_zero]]
      rw [hLHS_eq, hRHS_eq]
      -- For large `n`, discrete integration by parts gives `∫_K Gt_seq (φ n) * ψ_cell_n = -∫_K W_shift_n * Dt_ψ_n`!
      let ψ_g (n : ℕ) : GridFn (M (φ n)) (N (φ n)) :=
        fun i j => ψ (t₁ + (i.val : ℝ) * ht_seq (φ n), y₁ + (j.val : ℝ) * hy_seq (φ n))
      let ψ_cell (n : ℕ) : ℝ × ℝ → ℝ :=
        gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (fun (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 2)) => ψ_g n i.castSucc j)
      let W_sh (n : ℕ) : ℝ × ℝ → ℝ :=
        gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (fun (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 2)) => w_disc (φ n) i.succ j)
      let Dψ_t (n : ℕ) : ℝ × ℝ → ℝ :=
        gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (discDt (ht_seq (φ n)) (ψ_g n))
      -- Show `∫_K Gt_seq (φ n) * ψ_cell n → ∫_K g_t * ψ` AND `-∫_K W_sh n * Dψ_t n → -∫_K w * ψ_t` AND they agree eventually!
      obtain ⟨B_m1, hBm1NN, hGtB, _⟩ := hGradBddOnK (m + 1)
      have hψLp : MemLp ψ 2 (volume.restrict K) := continuousOn_memLp_of_isCompact (hKCompact (m + 1)) hψ.continuous.continuousOn
      have hψtCont : Continuous ψ_t := by
        have hEq : ψ_t = fun p => fderiv ℝ ψ p (1, 0) := funext fun p =>
          ((hψ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
            ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
        rw [hEq]; exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hδGap : 0 < δ_seq m - δ_seq (m + 1) := sub_pos.mpr (div_lt_div_of_pos_left hδ₀Pos
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.lt_succ_self (m + 1)))
      have hψCellUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |ψ_cell n p - ψ p| ≤ ε := by
        intro ε hε
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ hSupp hSub ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono (lt_min hh₀Pos (hδPos (m + 1)))
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono (lt_min hh₀Pos (hδPos (m + 1)))
        refine ⟨max N₁ N₂, fun n hn p hp => ?_⟩
        have hMt : ht_seq (φ n) < min h₀ (δ_seq (m + 1)) := hN₁ n ((le_max_left N₁ N₂).trans hn)
        have hMy : hy_seq (φ n) < min h₀ (δ_seq (m + 1)) := hN₂ n ((le_max_right N₁ N₂).trans hn)
        have hEqCell : ψ_cell n p = gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (ψ_g n) p := by
          -- On `K = K_box (m + 1)`, `p.1 ≤ t₂ - 2 δ_{m+1} < t₂ - ht_seq (φ n)`, so `p` cannot lie in the last column `i = M + 1`!
          have hNotLast : ∀ j : Fin (N (φ n) + 2), p ∉ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (M (φ n) + 1) j.val := by
            intro j hpL
            simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpL
            have hEnd : t₁ + ((M (φ n) + 1 : ℕ) : ℝ) * ht_seq (φ n) = t₂ := by
              dsimp only [ht_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            linarith only [hpL.1.1, hp.1.2, hEnd, hδPos (m + 1)]
          unfold ψ_cell gridCellConst
          rw [Fin.sum_univ_castSucc (n := M (φ n) + 1)]
          have hLast0 : (∑ j : Fin (N (φ n) + 2), Set.indicator (gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n))
              (Fin.last (M (φ n) + 1)).val j.val) (fun _ => ψ_g n (Fin.last (M (φ n) + 1)) j) p) = 0 :=
            Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hNotLast j) _
          rw [hLast0, add_zero]
          rfl
        rw [hEqCell]
        exact (hApp (hMt.trans_le (min_le_left _ _)) (hMy.trans_le (min_le_left _ _))).2.1 p
      have hLimLHS : Tendsto (fun n => ∫ p in K, Gt_seq (φ n) p * ψ_cell n p) atTop (𝓝 (∫ p in K, g_t p * ψ p)) :=
        tendsto_setIntegral_mul_of_weak_L2_unif (hKMeas (m + 1)) (hKFin (m + 1)) hBm1NN
          (fun n => hGtLp (m + 1) (φ n)) (hgtLpK (m + 1)) (fun n => hGtB (φ n))
          (fun v => by rw [hgtToLp (m + 1)]; exact hφGtW (m + 1) v)
          (fun n => gridCellConst_memLp (hhtPos (φ n)) (hhyPos (φ n)) _ _) hψLp hψCellUnif
      -- RHS limit: `W_sh n → w` uniformly on `K` (Wait: `W_sh` is supported on `K_box (m + 1)` cells and `Dψ_t n → ψ_t` uniformly on `K`)!
      have hDψtUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |Dψ_t n p - ψ_t p| ≤ ε := by
        intro ε hε
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ hSupp hSub ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hh₀Pos
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hh₀Pos
        refine ⟨max N₁ N₂, fun n hn p _ => ?_⟩
        exact (hApp (hN₁ n ((le_max_left N₁ N₂).trans hn)) (hN₂ n ((le_max_right N₁ N₂).trans hn))).2.2.1 p
      have hWshUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |W_sh n p - w p| ≤ ε := by
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := hCellWConv (m + 1) 1 0 le_rfl (Nat.zero_le 1) ε hε
        refine ⟨N₁, fun n hn p hp => ?_⟩
        let i_n := ⌊(p.1 - t₁) / ht_seq (φ n)⌋₊
        let j_n := ⌊(p.2 - y₁) / hy_seq (φ n)⌋₊
        have hNnT : 0 ≤ (p.1 - t₁) / ht_seq (φ n) := div_nonneg (by linarith only [hp.1.1, hδPos (m + 1)]) (hhtPos (φ n)).le
        have hNnY : 0 ≤ (p.2 - y₁) / hy_seq (φ n) := div_nonneg (by linarith only [hp.2.1, hδPos (m + 1)]) (hhyPos (φ n)).le
        have hiLt : i_n < M (φ n) + 1 := by
          have h1 : (p.1 - t₁) / ht_seq (φ n) < ((M (φ n) + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ (hhtPos (φ n))]
            have hEnd : ((M (φ n) + 1 : ℕ) : ℝ) * ht_seq (φ n) = t₂ - t₁ := by
              dsimp only [ht_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
            linarith only [hp.1.2, hδPos (m + 1), hEnd]
          exact_mod_cast (Nat.floor_le hNnT).trans_lt h1
        have hjLt : j_n < N (φ n) + 1 := by
          have h1 : (p.2 - y₁) / hy_seq (φ n) < ((N (φ n) + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ (hhyPos (φ n))]
            have hEnd : ((N (φ n) + 1 : ℕ) : ℝ) * hy_seq (φ n) = y₂ - y₁ := by
              dsimp only [hy_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
            linarith only [hp.2.2, hδPos (m + 1), hEnd]
          exact_mod_cast (Nat.floor_le hNnY).trans_lt h1
        have hpC : p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i_n j_n := by
          simp only [gridCell, Set.mem_prod, Set.mem_Ico]
          have ht1 := (le_div_iff₀ (hhtPos (φ n))).mp (Nat.floor_le hNnT)
          have ht2 := (div_lt_iff₀ (hhtPos (φ n))).mp (Nat.lt_floor_add_one ((p.1 - t₁) / ht_seq (φ n)))
          have hy1 := (le_div_iff₀ (hhyPos (φ n))).mp (Nat.floor_le hNnY)
          have hy2 := (div_lt_iff₀ (hhyPos (φ n))).mp (Nat.lt_floor_add_one ((p.2 - y₁) / hy_seq (φ n)))
          exact ⟨⟨by linarith only [ht1], by push_cast; linarith only [ht2]⟩,
            ⟨by linarith only [hy1], by push_cast; linarith only [hy2]⟩⟩
        have hVal : W_sh n p = w_disc (φ n) ⟨i_n + 1, by omega⟩ ⟨j_n + 0, by omega⟩ := by
          have := gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n))
            (fun (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 2)) => w_disc (φ n) i.succ j)
            (i₀ := ⟨i_n, hiLt⟩) (j₀ := ⟨j_n, by omega⟩) hpC
          simpa only [W_sh, Fin.succ_mk, add_zero] using this
        rw [hVal]
        exact hN₁ n hn p hp ⟨i_n, hiLt⟩ ⟨j_n, hjLt⟩ hpC
      -- Bound `W_sh n * Dψ_t n → w * ψ_t` uniformly on `K` ⇒ integrals converge!
      have hLimRHS : Tendsto (fun n => -(∫ p in K, W_sh n p * Dψ_t n p)) atTop (𝓝 (-(∫ p in K, w p * ψ_t p))) := by
        apply Tendsto.neg
        have hWshBdd (n : ℕ) (p : ℝ × ℝ) : |W_sh n p| ≤ W := by
          by_cases hEx : ∃ (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 2)),
              p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            dsimp only [W_sh]
            rw [gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC]; exact hwBdd (φ n) _ _
          · push_neg at hEx
            have hZ : W_sh n p = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
            rw [hZ, abs_zero]; exact hW
        have hψtBdd : ∃ C_t : ℝ, 0 ≤ C_t ∧ ∀ p ∈ K, |ψ_t p| ≤ C_t := by
          obtain ⟨C_t, hCt⟩ := ((hKCompact (m + 1)).image_of_continuousOn hψtCont.continuousOn.abs).bddAbove
          exact ⟨max C_t 0, le_max_right _ _, fun p hp => (hCt ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
        obtain ⟨C_t, hCtNN, hCt⟩ := hψtBdd
        have hProdUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |W_sh n p * Dψ_t n p - w p * ψ_t p| ≤ ε := by
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := hDψtUnif (ε / (2 * (W + 1))) (by positivity)
          obtain ⟨N₂, hN₂⟩ := hWshUnif (ε / (2 * (C_t + 1))) (by positivity)
          refine ⟨max N₁ N₂, fun n hn p hp => ?_⟩
          have hSplit : W_sh n p * Dψ_t n p - w p * ψ_t p =
              W_sh n p * (Dψ_t n p - ψ_t p) + (W_sh n p - w p) * ψ_t p := by ring
          rw [hSplit]
          have h1 : |W_sh n p * (Dψ_t n p - ψ_t p)| ≤ ε / 2 := by
            rw [abs_mul]
            refine (mul_le_mul (hWshBdd n p) (hN₁ n ((le_max_left N₁ N₂).trans hn) p hp) (abs_nonneg _) hW).trans ?_
            rw [mul_div_assoc', div_le_iff₀ (by linarith only [hW])]; nlinarith only [hε, hW]
          have h2 : |(W_sh n p - w p) * ψ_t p| ≤ ε / 2 := by
            rw [abs_mul]
            refine (mul_le_mul (hN₂ n ((le_max_right N₁ N₂).trans hn) p hp) (hCt p hp) (abs_nonneg _) (by positivity)).trans ?_
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hCtNN])]; nlinarith only [hε, hCtNN]
          exact (abs_add_le _ _).trans (by linarith only [h1, h2])
        -- Uniform convergence on finite-measure `K` implies convergence of integrals!
        rw [Metric.tendsto_atTop]
        intro ε hε
        let V := volume.real K + 1
        have hVPos : 0 < V := by dsimp only [V]; linarith only [measureReal_nonneg (μ := volume) (s := K)]
        obtain ⟨N₀, hN₀⟩ := hProdUnif (ε / (2 * V)) (by positivity)
        refine ⟨N₀, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hInt1 : Integrable (fun p => W_sh n p * Dψ_t n p) (volume.restrict K) := by
          have hEq : (fun p => W_sh n p * Dψ_t n p) = gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n))
              (fun i j => w_disc (φ n) i.succ j * discDt (ht_seq (φ n)) (ψ_g n) i j) :=
            funext fun p => gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n)) _ _ p
          rw [hEq]; exact (gridCellConst_integrable (hhtPos (φ n)) (hhyPos (φ n)) _).integrableOn
        have hInt2 : Integrable (fun p => w p * ψ_t p) (volume.restrict K) :=
          ((hwContΩ.mono (hKSubΩ (m + 1))).mul hψtCont.continuousOn).integrableOn_compact (hKCompact (m + 1))
        rw [← integral_sub hInt1 hInt2]
        have hAbsLe : |∫ p in K, (W_sh n p * Dψ_t n p - w p * ψ_t p)| ≤
            ∫ p in K, |W_sh n p * Dψ_t n p - w p * ψ_t p| := abs_integral_le_integral_abs
        have hMono : (∫ p in K, |W_sh n p * Dψ_t n p - w p * ψ_t p|) ≤ ∫ _p in K, (ε / (2 * V)) := by
          refine setIntegral_mono_on (hInt1.sub hInt2).abs
            (integrableOn_const (by exact (hKFin (m + 1)).ne)) (hKMeas (m + 1)) fun p hp => hN₀ n hn p hp
        rw [setIntegral_const, smul_eq_mul] at hMono
        have hLt : volume.real K * (ε / (2 * V)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          dsimp only [V]; nlinarith only [hε, measureReal_nonneg (μ := volume) (s := K)]
        exact (hAbsLe.trans hMono).trans_lt hLt
      -- For large `n`, `∫_K Gt_seq (φ n) * ψ_cell n = -(∫_K W_sh n * Dψ_t n)` identically!
      have hEvEq : ∀ᶠ n in atTop, (∫ p in K, Gt_seq (φ n) p * ψ_cell n p) = -(∫ p in K, W_sh n p * Dψ_t n p) := by
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hδGap
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hδGap
        refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
        have hMt : ht_seq (φ n) < δ_seq m - δ_seq (m + 1) := hN₁ n ((le_max_left N₁ N₂).trans hn)
        have hMy : hy_seq (φ n) < δ_seq m - δ_seq (m + 1) := hN₂ n ((le_max_right N₁ N₂).trans hn)
        -- Any cell outside `K` has both `ψ_cell n = 0` and `Dψ_t n = 0` (since `tsupport ψ ⊆ K_box m` and `K = K_box (m+1)` has margin `2(δ_m - δ_{m+1}) > ht, hy`)!
        have hOutZero (p : ℝ × ℝ) (hpNotK : p ∉ K) : ψ_cell n p = 0 ∧ Dψ_t n p = 0 := by
          have hNodeOut (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 2))
              (hpC : p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val) :
              ψ_g n i.castSucc j = 0 ∧ ψ_g n i.succ j = 0 := by
            have hNotM (q : ℝ × ℝ) (h1 : |q.1 - p.1| ≤ ht_seq (φ n)) (h2 : |q.2 - p.2| ≤ hy_seq (φ n)) : q ∉ K_box m := by
              intro hqM; apply hpNotK
              have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
              exact ⟨⟨by linarith only [hqM.1.1, h1'.2, hMt, hδGap], by linarith only [hqM.1.2, h1'.1, hMt, hδGap]⟩,
                ⟨by linarith only [hqM.2.1, h2'.2, hMy, hδGap], by linarith only [hqM.2.2, h2'.1, hMy, hδGap]⟩⟩
            have hC00 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            have hC10 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) le_rfl (Nat.zero_le 1) hpC
            have h0 : (t₁ + (i.castSucc.val : ℝ) * ht_seq (φ n), y₁ + (j.val : ℝ) * hy_seq (φ n)) ∉ tsupport ψ :=
              fun h => hNotM _ (by simpa only [Fin.coe_castSucc, add_zero] using hC00.1)
                (by simpa only [add_zero] using hC00.2) (hm h)
            have h1 : (t₁ + (i.succ.val : ℝ) * ht_seq (φ n), y₁ + (j.val : ℝ) * hy_seq (φ n)) ∉ tsupport ψ :=
              fun h => hNotM _ (by simpa only [Fin.val_succ] using hC10.1)
                (by simpa only [add_zero] using hC10.2) (hm h)
            exact ⟨by dsimp only [ψ_g]; exact image_eq_zero_of_notMem_tsupport h0,
              by dsimp only [ψ_g]; exact image_eq_zero_of_notMem_tsupport h1⟩
          by_cases hEx : ∃ (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 2)),
              p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            obtain ⟨h0, h1⟩ := hNodeOut i j hpC
            dsimp only [ψ_cell, Dψ_t]
            rw [gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC,
              gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC]
            exact ⟨h0, by unfold discDt; rw [h1, h0, sub_self, zero_div]⟩
          · push_neg at hEx
            exact ⟨Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _,
              Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _⟩
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [(hOutZero p hp).1, mul_zero],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [(hOutZero p hp).2, mul_zero]]
        dsimp only [Gt_seq, ψ_cell, W_sh, Dψ_t]
        simp_rw [gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n))]
        rw [integral_gridCellConst (hhtPos (φ n)) (hhyPos (φ n)),
          integral_gridCellConst (hhtPos (φ n)) (hhyPos (φ n)), ← mul_neg]
        congr 1
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin (M (φ n) + 1))), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hψ0 : ψ_g n 0 j = 0 := by
          dsimp only [ψ_g]
          exact image_eq_zero_of_notMem_tsupport fun h => by
            have := hm h
            simp only [K_box, Set.mem_prod, Set.mem_Icc, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at this
            linarith only [this.1.1, hδPos m]
        have hψEnd : ψ_g n (Fin.last (M (φ n) + 1)) j = 0 := by
          dsimp only [ψ_g]
          exact image_eq_zero_of_notMem_tsupport fun h => by
            have := hm h; simp only [K_box, Set.mem_prod, Set.mem_Icc] at this
            have hEnd : t₁ + ((M (φ n) + 1 : ℕ) : ℝ) * ht_seq (φ n) = t₂ := by
              dsimp only [ht_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            simp only [Fin.val_last] at this; linarith only [this.1.2, hEnd, hδPos m]
        have hSBP := sum_by_parts_1d_forward (fun i => w_disc (φ n) i j) (fun i => ψ_g n i j) hψ0 hψEnd
        have hL : (∑ i : Fin (M (φ n) + 1), discDt (ht_seq (φ n)) (w_disc (φ n)) i j * ψ_g n i.castSucc j) =
            (∑ i : Fin (M (φ n) + 1), (w_disc (φ n) i.succ j - w_disc (φ n) i.castSucc j) * ψ_g n i.castSucc j) / ht_seq (φ n) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by unfold discDt; ring
        have hR : (∑ i : Fin (M (φ n) + 1), w_disc (φ n) i.succ j * discDt (ht_seq (φ n)) (ψ_g n) i j) =
            (∑ i : Fin (M (φ n) + 1), w_disc (φ n) i.succ j * (ψ_g n i.succ j - ψ_g n i.castSucc j)) / ht_seq (φ n) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by unfold discDt; ring
        rw [hL, hR, hSBP, neg_div]
      exact tendsto_nhds_unique hLimLHS (hLimRHS.congr' (hEvEq.mono fun _ h => h.symm))
    · -- `weak_dy`: exact symmetric vertical argument!
      intro ψ hψ hSupp hSub
      obtain ⟨m, hm⟩ := hCompactInK (tsupport ψ) hSupp hSub
      let ψ_y (p : ℝ × ℝ) : ℝ := deriv (fun y => ψ (p.1, y)) p.2
      have hSupp_y : tsupport ψ_y ⊆ tsupport ψ := by
        refine closure_minimal (fun p hp => ?_) (isClosed_tsupport ψ)
        by_contra hNot
        have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
        obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
        have hEv : (fun y => ψ (p.1, y)) =ᶠ[𝓝 p.2] (fun _ => 0) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds p.2 hrPos) fun y hy =>
            image_eq_zero_of_notMem_tsupport (hrBall (by
              rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact Metric.mem_ball.mp hy))
        exact hp (by unfold ψ_y; rw [hEv.deriv_eq, deriv_const])
      let K := K_box (m + 1)
      have hSuppK : tsupport ψ ⊆ K := hm.trans (hKMono (Nat.le_succ m))
      have hLHS_eq : (∫ p, g_y p * ψ p) = ∫ p in K, g_y p * ψ p := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hSuppK h)), mul_zero]]
      have hRHS_eq : (∫ p, w p * ψ_y p) = ∫ p in K, w p * ψ_y p := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hSuppK (hSupp_y h))), mul_zero]]
      rw [hLHS_eq, hRHS_eq]
      let ψ_g (n : ℕ) : GridFn (M (φ n)) (N (φ n)) :=
        fun i j => ψ (t₁ + (i.val : ℝ) * ht_seq (φ n), y₁ + (j.val : ℝ) * hy_seq (φ n))
      let ψ_cell (n : ℕ) : ℝ × ℝ → ℝ :=
        gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (fun (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1)) => ψ_g n i j.castSucc)
      let W_sh (n : ℕ) : ℝ × ℝ → ℝ :=
        gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (fun (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1)) => w_disc (φ n) i j.succ)
      let Dψ_y (n : ℕ) : ℝ × ℝ → ℝ :=
        gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (discDy (hy_seq (φ n)) (ψ_g n))
      obtain ⟨B_m1, hBm1NN, _, hGyB⟩ := hGradBddOnK (m + 1)
      have hψLp : MemLp ψ 2 (volume.restrict K) := continuousOn_memLp_of_isCompact (hKCompact (m + 1)) hψ.continuous.continuousOn
      have hψyCont : Continuous ψ_y := by
        have hEq : ψ_y = fun p => fderiv ℝ ψ p (0, 1) := funext fun p =>
          ((hψ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
            ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
        rw [hEq]; exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hδGap : 0 < δ_seq m - δ_seq (m + 1) := sub_pos.mpr (div_lt_div_of_pos_left hδ₀Pos
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.lt_succ_self (m + 1)))
      have hψCellUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |ψ_cell n p - ψ p| ≤ ε := by
        intro ε hε
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ hSupp hSub ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono (lt_min hh₀Pos (hδPos (m + 1)))
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono (lt_min hh₀Pos (hδPos (m + 1)))
        refine ⟨max N₁ N₂, fun n hn p hp => ?_⟩
        have hMt : ht_seq (φ n) < min h₀ (δ_seq (m + 1)) := hN₁ n ((le_max_left N₁ N₂).trans hn)
        have hMy : hy_seq (φ n) < min h₀ (δ_seq (m + 1)) := hN₂ n ((le_max_right N₁ N₂).trans hn)
        have hEqCell : ψ_cell n p = gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (ψ_g n) p := by
          have hNotLast : ∀ i : Fin (M (φ n) + 2), p ∉ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val (N (φ n) + 1) := by
            intro i hpL
            simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hpL
            have hEnd : y₁ + ((N (φ n) + 1 : ℕ) : ℝ) * hy_seq (φ n) = y₂ := by
              dsimp only [hy_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            linarith only [hpL.2.1, hp.2.2, hEnd, hδPos (m + 1)]
          unfold ψ_cell gridCellConst
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_castSucc (n := N (φ n) + 1)]
          simp only [Fin.val_last]
          rw [Set.indicator_of_notMem (hNotLast i), add_zero]
          rfl
        rw [hEqCell]
        exact (hApp (hMt.trans_le (min_le_left _ _)) (hMy.trans_le (min_le_left _ _))).2.1 p
      have hLimLHS : Tendsto (fun n => ∫ p in K, Gy_seq (φ n) p * ψ_cell n p) atTop (𝓝 (∫ p in K, g_y p * ψ p)) :=
        tendsto_setIntegral_mul_of_weak_L2_unif (hKMeas (m + 1)) (hKFin (m + 1)) hBm1NN
          (fun n => hGyLp (m + 1) (φ n)) (hgyLpK (m + 1)) (fun n => hGyB (φ n))
          (fun v => by rw [hgyToLp (m + 1)]; exact hφGyW (m + 1) v)
          (fun n => gridCellConst_memLp (hhtPos (φ n)) (hhyPos (φ n)) _ _) hψLp hψCellUnif
      have hDψyUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |Dψ_y n p - ψ_y p| ≤ ε := by
        intro ε hε
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ hSupp hSub ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hh₀Pos
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hh₀Pos
        refine ⟨max N₁ N₂, fun n hn p _ => ?_⟩
        exact (hApp (hN₁ n ((le_max_left N₁ N₂).trans hn)) (hN₂ n ((le_max_right N₁ N₂).trans hn))).2.2.2 p
      have hWshUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |W_sh n p - w p| ≤ ε := by
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := hCellWConv (m + 1) 0 1 (Nat.zero_le 1) le_rfl ε hε
        refine ⟨N₁, fun n hn p hp => ?_⟩
        let i_n := ⌊(p.1 - t₁) / ht_seq (φ n)⌋₊
        let j_n := ⌊(p.2 - y₁) / hy_seq (φ n)⌋₊
        have hNnT : 0 ≤ (p.1 - t₁) / ht_seq (φ n) := div_nonneg (by linarith only [hp.1.1, hδPos (m + 1)]) (hhtPos (φ n)).le
        have hNnY : 0 ≤ (p.2 - y₁) / hy_seq (φ n) := div_nonneg (by linarith only [hp.2.1, hδPos (m + 1)]) (hhyPos (φ n)).le
        have hiLt : i_n < M (φ n) + 1 := by
          have h1 : (p.1 - t₁) / ht_seq (φ n) < ((M (φ n) + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ (hhtPos (φ n))]
            have hEnd : ((M (φ n) + 1 : ℕ) : ℝ) * ht_seq (φ n) = t₂ - t₁ := by
              dsimp only [ht_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
            linarith only [hp.1.2, hδPos (m + 1), hEnd]
          exact_mod_cast (Nat.floor_le hNnT).trans_lt h1
        have hjLt : j_n < N (φ n) + 1 := by
          have h1 : (p.2 - y₁) / hy_seq (φ n) < ((N (φ n) + 1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀ (hhyPos (φ n))]
            have hEnd : ((N (φ n) + 1 : ℕ) : ℝ) * hy_seq (φ n) = y₂ - y₁ := by
              dsimp only [hy_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
            linarith only [hp.2.2, hδPos (m + 1), hEnd]
          exact_mod_cast (Nat.floor_le hNnY).trans_lt h1
        have hpC : p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i_n j_n := by
          simp only [gridCell, Set.mem_prod, Set.mem_Ico]
          have ht1 := (le_div_iff₀ (hhtPos (φ n))).mp (Nat.floor_le hNnT)
          have ht2 := (div_lt_iff₀ (hhtPos (φ n))).mp (Nat.lt_floor_add_one ((p.1 - t₁) / ht_seq (φ n)))
          have hy1 := (le_div_iff₀ (hhyPos (φ n))).mp (Nat.floor_le hNnY)
          have hy2 := (div_lt_iff₀ (hhyPos (φ n))).mp (Nat.lt_floor_add_one ((p.2 - y₁) / hy_seq (φ n)))
          exact ⟨⟨by linarith only [ht1], by push_cast; linarith only [ht2]⟩,
            ⟨by linarith only [hy1], by push_cast; linarith only [hy2]⟩⟩
        have hVal : W_sh n p = w_disc (φ n) ⟨i_n + 0, by omega⟩ ⟨j_n + 1, by omega⟩ := by
          have := gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n))
            (fun (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1)) => w_disc (φ n) i j.succ)
            (i₀ := ⟨i_n, by omega⟩) (j₀ := ⟨j_n, hjLt⟩) hpC
          simpa only [W_sh, Fin.succ_mk, add_zero] using this
        rw [hVal]
        exact hN₁ n hn p hp ⟨i_n, hiLt⟩ ⟨j_n, hjLt⟩ hpC
      have hLimRHS : Tendsto (fun n => -(∫ p in K, W_sh n p * Dψ_y n p)) atTop (𝓝 (-(∫ p in K, w p * ψ_y p))) := by
        apply Tendsto.neg
        have hWshBdd (n : ℕ) (p : ℝ × ℝ) : |W_sh n p| ≤ W := by
          by_cases hEx : ∃ (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1)),
              p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            dsimp only [W_sh]
            rw [gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC]; exact hwBdd (φ n) _ _
          · push_neg at hEx
            have hZ : W_sh n p = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
            rw [hZ, abs_zero]; exact hW
        obtain ⟨C_y, hCy⟩ := ((hKCompact (m + 1)).image_of_continuousOn hψyCont.continuousOn.abs).bddAbove
        let Cy := max C_y 0
        have hCyNN : 0 ≤ Cy := le_max_right _ _
        have hCyB : ∀ p ∈ K, |ψ_y p| ≤ Cy := fun p hp => (hCy ⟨p, hp, rfl⟩).trans (le_max_left _ _)
        have hProdUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |W_sh n p * Dψ_y n p - w p * ψ_y p| ≤ ε := by
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := hDψyUnif (ε / (2 * (W + 1))) (by positivity)
          obtain ⟨N₂, hN₂⟩ := hWshUnif (ε / (2 * (Cy + 1))) (by positivity)
          refine ⟨max N₁ N₂, fun n hn p hp => ?_⟩
          have hSplit : W_sh n p * Dψ_y n p - w p * ψ_y p =
              W_sh n p * (Dψ_y n p - ψ_y p) + (W_sh n p - w p) * ψ_y p := by ring
          rw [hSplit]
          have h1 : |W_sh n p * (Dψ_y n p - ψ_y p)| ≤ ε / 2 := by
            rw [abs_mul]
            refine (mul_le_mul (hWshBdd n p) (hN₁ n ((le_max_left N₁ N₂).trans hn) p hp) (abs_nonneg _) hW).trans ?_
            rw [mul_div_assoc', div_le_iff₀ (by linarith only [hW])]; nlinarith only [hε, hW]
          have h2 : |(W_sh n p - w p) * ψ_y p| ≤ ε / 2 := by
            rw [abs_mul]
            refine (mul_le_mul (hN₂ n ((le_max_right N₁ N₂).trans hn) p hp) (hCyB p hp) (abs_nonneg _) (by positivity)).trans ?_
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hCyNN])]; nlinarith only [hε, hCyNN]
          exact (abs_add_le _ _).trans (by linarith only [h1, h2])
        rw [Metric.tendsto_atTop]
        intro ε hε
        let V := volume.real K + 1
        have hVPos : 0 < V := by dsimp only [V]; linarith only [measureReal_nonneg (μ := volume) (s := K)]
        obtain ⟨N₀, hN₀⟩ := hProdUnif (ε / (2 * V)) (by positivity)
        refine ⟨N₀, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hInt1 : Integrable (fun p => W_sh n p * Dψ_y n p) (volume.restrict K) := by
          have hEq : (fun p => W_sh n p * Dψ_y n p) = gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n))
              (fun i j => w_disc (φ n) i j.succ * discDy (hy_seq (φ n)) (ψ_g n) i j) :=
            funext fun p => gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n)) _ _ p
          rw [hEq]; exact (gridCellConst_integrable (hhtPos (φ n)) (hhyPos (φ n)) _).integrableOn
        have hInt2 : Integrable (fun p => w p * ψ_y p) (volume.restrict K) :=
          ((hwContΩ.mono (hKSubΩ (m + 1))).mul hψyCont.continuousOn).integrableOn_compact (hKCompact (m + 1))
        rw [← integral_sub hInt1 hInt2]
        have hAbsLe : |∫ p in K, (W_sh n p * Dψ_y n p - w p * ψ_y p)| ≤
            ∫ p in K, |W_sh n p * Dψ_y n p - w p * ψ_y p| := abs_integral_le_integral_abs
        have hMono : (∫ p in K, |W_sh n p * Dψ_y n p - w p * ψ_y p|) ≤ ∫ _p in K, (ε / (2 * V)) :=
          setIntegral_mono_on (hInt1.sub hInt2).abs (integrableOn_const (hKFin (m + 1)).ne) (hKMeas (m + 1)) fun p hp => hN₀ n hn p hp
        rw [setIntegral_const, smul_eq_mul] at hMono
        have hLt : volume.real K * (ε / (2 * V)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          dsimp only [V]; nlinarith only [hε, measureReal_nonneg (μ := volume) (s := K)]
        exact (hAbsLe.trans hMono).trans_lt hLt
      have hEvEq : ∀ᶠ n in atTop, (∫ p in K, Gy_seq (φ n) p * ψ_cell n p) = -(∫ p in K, W_sh n p * Dψ_y n p) := by
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hδGap
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hδGap
        refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
        have hMt : ht_seq (φ n) < δ_seq m - δ_seq (m + 1) := hN₁ n ((le_max_left N₁ N₂).trans hn)
        have hMy : hy_seq (φ n) < δ_seq m - δ_seq (m + 1) := hN₂ n ((le_max_right N₁ N₂).trans hn)
        have hOutZero (p : ℝ × ℝ) (hpNotK : p ∉ K) : ψ_cell n p = 0 ∧ Dψ_y n p = 0 := by
          have hNodeOut (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1))
              (hpC : p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val) :
              ψ_g n i j.castSucc = 0 ∧ ψ_g n i j.succ = 0 := by
            have hNotM (q : ℝ × ℝ) (h1 : |q.1 - p.1| ≤ ht_seq (φ n)) (h2 : |q.2 - p.2| ≤ hy_seq (φ n)) : q ∉ K_box m := by
              intro hqM; apply hpNotK
              have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
              exact ⟨⟨by linarith only [hqM.1.1, h1'.2, hMt, hδGap], by linarith only [hqM.1.2, h1'.1, hMt, hδGap]⟩,
                ⟨by linarith only [hqM.2.1, h2'.2, hMy, hδGap], by linarith only [hqM.2.2, h2'.1, hMy, hδGap]⟩⟩
            have hC00 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            have hC01 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) (Nat.zero_le 1) le_rfl hpC
            have h0 : (t₁ + (i.val : ℝ) * ht_seq (φ n), y₁ + (j.castSucc.val : ℝ) * hy_seq (φ n)) ∉ tsupport ψ :=
              fun h => hNotM _ (by simpa only [add_zero] using hC00.1)
                (by simpa only [Fin.coe_castSucc, add_zero] using hC00.2) (hm h)
            have h1 : (t₁ + (i.val : ℝ) * ht_seq (φ n), y₁ + (j.succ.val : ℝ) * hy_seq (φ n)) ∉ tsupport ψ :=
              fun h => hNotM _ (by simpa only [add_zero] using hC01.1)
                (by simpa only [Fin.val_succ] using hC01.2) (hm h)
            exact ⟨by dsimp only [ψ_g]; exact image_eq_zero_of_notMem_tsupport h0,
              by dsimp only [ψ_g]; exact image_eq_zero_of_notMem_tsupport h1⟩
          by_cases hEx : ∃ (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1)),
              p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            obtain ⟨h0, h1⟩ := hNodeOut i j hpC
            dsimp only [ψ_cell, Dψ_y]
            rw [gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC,
              gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC]
            exact ⟨h0, by unfold discDy; rw [h1, h0, sub_self, zero_div]⟩
          · push_neg at hEx
            exact ⟨Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _,
              Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _⟩
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [(hOutZero p hp).1, mul_zero],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [(hOutZero p hp).2, mul_zero]]
        dsimp only [Gy_seq, ψ_cell, W_sh, Dψ_y]
        simp_rw [gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n))]
        rw [integral_gridCellConst (hhtPos (φ n)) (hhyPos (φ n)),
          integral_gridCellConst (hhtPos (φ n)) (hhyPos (φ n)), ← mul_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hψ0 : ψ_g n i 0 = 0 := by
          dsimp only [ψ_g]
          exact image_eq_zero_of_notMem_tsupport fun h => by
            have := hm h
            simp only [K_box, Set.mem_prod, Set.mem_Icc, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at this
            linarith only [this.2.1, hδPos m]
        have hψEnd : ψ_g n i (Fin.last (N (φ n) + 1)) = 0 := by
          dsimp only [ψ_g]
          exact image_eq_zero_of_notMem_tsupport fun h => by
            have := hm h; simp only [K_box, Set.mem_prod, Set.mem_Icc] at this
            have hEnd : y₁ + ((N (φ n) + 1 : ℕ) : ℝ) * hy_seq (φ n) = y₂ := by
              dsimp only [hy_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            simp only [Fin.val_last] at this; linarith only [this.2.2, hEnd, hδPos m]
        have hSBP := sum_by_parts_1d_forward (fun j => w_disc (φ n) i j) (fun j => ψ_g n i j) hψ0 hψEnd
        have hL : (∑ j : Fin (N (φ n) + 1), discDy (hy_seq (φ n)) (w_disc (φ n)) i j * ψ_g n i j.castSucc) =
            (∑ j : Fin (N (φ n) + 1), (w_disc (φ n) i j.succ - w_disc (φ n) i j.castSucc) * ψ_g n i j.castSucc) / hy_seq (φ n) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by unfold discDy; ring
        have hR : (∑ j : Fin (N (φ n) + 1), w_disc (φ n) i j.succ * discDy (hy_seq (φ n)) (ψ_g n) i j) =
            (∑ j : Fin (N (φ n) + 1), w_disc (φ n) i j.succ * (ψ_g n i j.succ - ψ_g n i j.castSucc)) / hy_seq (φ n) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by unfold discDy; ring
        rw [hL, hR, hSBP, neg_div]
      exact tendsto_nhds_unique hLimLHS (hLimRHS.congr' (hEvEq.mono fun _ h => h.symm))
    · -- `weak_pde`: pass to the limit in `discLinElliptic_sum_by_parts`!
      intro ψ hψ hSupp hSub
      obtain ⟨m, hm⟩ := hCompactInK (tsupport ψ) hSupp hSub
      let K := K_box (m + 1)
      have hSuppK : tsupport ψ ⊆ K := hm.trans (hKMono (Nat.le_succ m))
      let ψ_t (p : ℝ × ℝ) : ℝ := deriv (fun t => ψ (t, p.2)) p.1
      let ψ_y (p : ℝ × ℝ) : ℝ := deriv (fun y => ψ (p.1, y)) p.2
      have hSupp_t : tsupport ψ_t ⊆ tsupport ψ := by
        refine closure_minimal (fun p hp => ?_) (isClosed_tsupport ψ)
        by_contra hNot
        have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
        obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
        have hEv : (fun t => ψ (t, p.2)) =ᶠ[𝓝 p.1] (fun _ => 0) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds p.1 hrPos) fun t ht =>
            image_eq_zero_of_notMem_tsupport (hrBall (by
              rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact Metric.mem_ball.mp ht))
        exact hp (by unfold ψ_t; rw [hEv.deriv_eq, deriv_const])
      have hSupp_y : tsupport ψ_y ⊆ tsupport ψ := by
        refine closure_minimal (fun p hp => ?_) (isClosed_tsupport ψ)
        by_contra hNot
        have hOpen : (tsupport ψ)ᶜ ∈ 𝓝 p := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot
        obtain ⟨r, hrPos, hrBall⟩ := Metric.mem_nhds_iff.mp hOpen
        have hEv : (fun y => ψ (p.1, y)) =ᶠ[𝓝 p.2] (fun _ => 0) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds p.2 hrPos) fun y hy =>
            image_eq_zero_of_notMem_tsupport (hrBall (by
              rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact Metric.mem_ball.mp hy))
        exact hp (by unfold ψ_y; rw [hEv.deriv_eq, deriv_const])
      have hψtCont : Continuous ψ_t := by
        have hEq : ψ_t = fun p => fderiv ℝ ψ p (1, 0) := funext fun p =>
          ((hψ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
            ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
        rw [hEq]; exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hψyCont : Continuous ψ_y := by
        have hEq : ψ_y = fun p => fderiv ℝ ψ p (0, 1) := funext fun p =>
          ((hψ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
            ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
        rw [hEq]; exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hIntEq : (∫ p, (g_t p * ψ_t p + a p * g_y p * ψ_y p)) =
          (∫ p in K, g_t p * ψ_t p) + (∫ p in K, g_y p * (a p * ψ_y p)) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hSuppK (hSupp_t h))),
            image_eq_zero_of_notMem_tsupport (fun h => hp (hSuppK (hSupp_y h))), mul_zero, mul_zero, add_zero]]
        have h1 : Integrable (fun p => g_t p * ψ_t p) (volume.restrict K) :=
          (hgtLpK (m + 1)).integrable_mul (continuousOn_memLp_of_isCompact (hKCompact (m + 1)) hψtCont.continuousOn)
        have h2 : Integrable (fun p => g_y p * (a p * ψ_y p)) (volume.restrict K) :=
          (hgyLpK (m + 1)).integrable_mul (continuousOn_memLp_of_isCompact (hKCompact (m + 1))
            ((haCont.mono (hKSubΩ (m + 1))).mul hψyCont.continuousOn))
        have hRearr : (fun p => g_t p * ψ_t p + a p * g_y p * ψ_y p) =
            fun p => g_t p * ψ_t p + g_y p * (a p * ψ_y p) := funext fun p => by ring
        rw [hRearr, integral_add h1 h2]
      rw [hIntEq]
      let ψ_g (n : ℕ) : GridFn (M (φ n)) (N (φ n)) :=
        fun i j => ψ (t₁ + (i.val : ℝ) * ht_seq (φ n), y₁ + (j.val : ℝ) * hy_seq (φ n))
      let Dψ_t (n : ℕ) : ℝ × ℝ → ℝ := gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (discDt (ht_seq (φ n)) (ψ_g n))
      let Dψ_y (n : ℕ) : ℝ × ℝ → ℝ := gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (discDy (hy_seq (φ n)) (ψ_g n))
      let A_c (n : ℕ) : ℝ × ℝ → ℝ := gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) (a_disc (φ n))
      let ADψ_y (n : ℕ) : ℝ × ℝ → ℝ := fun p => A_c n p * Dψ_y n p
      obtain ⟨B_m1, hBm1NN, hGtB, hGyB⟩ := hGradBddOnK (m + 1)
      have hDψtUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |Dψ_t n p - ψ_t p| ≤ ε := by
        intro ε hε
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ hSupp hSub ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hh₀Pos
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hh₀Pos
        refine ⟨max N₁ N₂, fun n hn p _ => ?_⟩
        exact (hApp (hN₁ n ((le_max_left N₁ N₂).trans hn)) (hN₂ n ((le_max_right N₁ N₂).trans hn))).2.2.1 p
      have hADψyUnif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ K, |ADψ_y n p - a p * ψ_y p| ≤ ε := by
        intro ε hε
        obtain ⟨C_y, hCy⟩ := ((hKCompact (m + 1)).image_of_continuousOn hψyCont.continuousOn.abs).bddAbove
        let Cy := max C_y 0
        have hCyNN : 0 ≤ Cy := le_max_right _ _
        have hCyB : ∀ p ∈ K, |ψ_y p| ≤ Cy := fun p hp => (hCy ⟨p, hp, rfl⟩).trans (le_max_left _ _)
        let Lam' := max 1 Lam
        have hLam'Pos : 0 < Lam' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hAcBdd (n : ℕ) (p : ℝ × ℝ) : |A_c n p| ≤ Lam' := by
          by_cases hEx : ∃ (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1)),
              p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            dsimp only [A_c]
            rw [gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC]
            rw [abs_of_pos (hlam.trans_le (haLo (φ n) i j))]
            exact (haHi (φ n) i j).trans (le_max_right _ _)
          · push_neg at hEx
            have hZ : A_c n p = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
            rw [hZ, abs_zero]; exact hLam'Pos.le
        obtain ⟨h₀, hh₀Pos, hApp⟩ := gridCellConst_C1c_approx ht hy hψ hSupp hSub (ε / (2 * Lam')) (by positivity)
        obtain ⟨N_a, hNa⟩ := haConv K (hKCompact (m + 1)) (hKSubΩ (m + 1)) (ε / (2 * (Cy + 1))) (by positivity)
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hh₀Pos
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hh₀Pos
        refine ⟨max N_a (max N₁ N₂), fun n hn p hp => ?_⟩
        have hMt : ht_seq (φ n) < h₀ := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right N_a _).trans hn))
        have hMy : hy_seq (φ n) < h₀ := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right N_a _).trans hn))
        have h1 : |A_c n p * (Dψ_y n p - ψ_y p)| ≤ ε / 2 := by
          rw [abs_mul]
          refine (mul_le_mul (hAcBdd n p) ((hApp hMt hMy).2.2.2 p) (abs_nonneg _) hLam'Pos.le).trans_eq ?_
          field_simp [hLam'Pos.ne']
        have h2 : |(A_c n p - a p) * ψ_y p| ≤ ε / 2 := by
          rw [abs_mul]
          have hNa' := hNa (φ n) (((le_max_left N_a _).trans hn).trans (hφMono.id_le n)) p hp
          refine (mul_le_mul hNa' (hCyB p hp) (abs_nonneg _) (by positivity)).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hCyNN])]; nlinarith only [hε, hCyNN]
        have hSp : ADψ_y n p - a p * ψ_y p = A_c n p * (Dψ_y n p - ψ_y p) + (A_c n p - a p) * ψ_y p := by
          dsimp only [ADψ_y]; ring
        rw [hSp]; exact (abs_add_le _ _).trans (by linarith only [h1, h2])
      have hLim1 : Tendsto (fun n => ∫ p in K, Gt_seq (φ n) p * Dψ_t n p) atTop (𝓝 (∫ p in K, g_t p * ψ_t p)) :=
        tendsto_setIntegral_mul_of_weak_L2_unif (hKMeas (m + 1)) (hKFin (m + 1)) hBm1NN
          (fun n => hGtLp (m + 1) (φ n)) (hgtLpK (m + 1)) (fun n => hGtB (φ n))
          (fun v => by rw [hgtToLp (m + 1)]; exact hφGtW (m + 1) v)
          (fun n => gridCellConst_memLp (hhtPos (φ n)) (hhyPos (φ n)) _ _)
          (continuousOn_memLp_of_isCompact (hKCompact (m + 1)) hψtCont.continuousOn) hDψtUnif
      have hADψyLp (n : ℕ) : MemLp (ADψ_y n) 2 (volume.restrict K) := by
        have hEq : ADψ_y n = gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n))
            (fun i j => a_disc (φ n) i j * discDy (hy_seq (φ n)) (ψ_g n) i j) :=
          funext fun p => gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n)) _ _ p
        rw [hEq]; exact gridCellConst_memLp (hhtPos (φ n)) (hhyPos (φ n)) _ _
      have hLim2 : Tendsto (fun n => ∫ p in K, Gy_seq (φ n) p * ADψ_y n p) atTop (𝓝 (∫ p in K, g_y p * (a p * ψ_y p))) :=
        tendsto_setIntegral_mul_of_weak_L2_unif (hKMeas (m + 1)) (hKFin (m + 1)) hBm1NN
          (fun n => hGyLp (m + 1) (φ n)) (hgyLpK (m + 1)) (fun n => hGyB (φ n))
          (fun v => by rw [hgyToLp (m + 1)]; exact hφGyW (m + 1) v)
          hADψyLp (continuousOn_memLp_of_isCompact (hKCompact (m + 1))
            ((haCont.mono (hKSubΩ (m + 1))).mul hψyCont.continuousOn)) hADψyUnif
      -- For large `n`, the sum of the two integrals is IDENTICALLY `0` by `discLinElliptic_sum_by_parts`!
      have hEvZero : ∀ᶠ n in atTop,
          (∫ p in K, Gt_seq (φ n) p * Dψ_t n p) + (∫ p in K, Gy_seq (φ n) p * ADψ_y n p) = 0 := by
        have hδGap : 0 < δ_seq m - δ_seq (m + 1) := sub_pos.mpr (div_lt_div_of_pos_left hδ₀Pos
          (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.lt_succ_self (m + 1)))
        obtain ⟨N₁, hN₁⟩ := eventually_subseq_lt_of_tendsto_zero hhtZero hhtPos hφMono hδGap
        obtain ⟨N₂, hN₂⟩ := eventually_subseq_lt_of_tendsto_zero hhyZero hhyPos hφMono hδGap
        refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
        have hMt : ht_seq (φ n) < δ_seq m - δ_seq (m + 1) := hN₁ n ((le_max_left N₁ N₂).trans hn)
        have hMy : hy_seq (φ n) < δ_seq m - δ_seq (m + 1) := hN₂ n ((le_max_right N₁ N₂).trans hn)
        have hBdryZero : ∀ i j, isGridBoundary i j → ψ_g n i j = 0 := by
          intro i j hb
          dsimp only [ψ_g]
          refine image_eq_zero_of_notMem_tsupport fun h => ?_
          have hIn := hm h; simp only [K_box, Set.mem_prod, Set.mem_Icc] at hIn
          rcases hb with hi0 | hiEnd | hj0 | hjEnd
          · rw [hi0] at hIn; simp at hIn; linarith only [hIn.1.1, hδPos m]
          · have hEnd : t₁ + (i.val : ℝ) * ht_seq (φ n) = t₂ := by
              rw [hiEnd]; dsimp only [ht_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            linarith only [hIn.1.2, hEnd, hδPos m]
          · rw [hj0] at hIn; simp at hIn; linarith only [hIn.2.1, hδPos m]
          · have hEnd : y₁ + (j.val : ℝ) * hy_seq (φ n) = y₂ := by
              rw [hjEnd]; dsimp only [hy_seq]; field_simp [(Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; ring
            linarith only [hIn.2.2, hEnd, hδPos m]
        have hOutDt (p : ℝ × ℝ) (hpNotK : p ∉ K) : Dψ_t n p = 0 := by
          by_cases hEx : ∃ (i : Fin (M (φ n) + 1)) (j : Fin (N (φ n) + 2)),
              p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            dsimp only [Dψ_t]
            rw [gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC]
            have hNotM (q : ℝ × ℝ) (h1 : |q.1 - p.1| ≤ ht_seq (φ n)) (h2 : |q.2 - p.2| ≤ hy_seq (φ n)) : q ∉ K_box m := by
              intro hqM; apply hpNotK
              have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
              exact ⟨⟨by linarith only [hqM.1.1, h1'.2, hMt, hδGap], by linarith only [hqM.1.2, h1'.1, hMt, hδGap]⟩,
                ⟨by linarith only [hqM.2.1, h2'.2, hMy, hδGap], by linarith only [hqM.2.2, h2'.1, hMy, hδGap]⟩⟩
            have hC00 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            have hC10 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) le_rfl (Nat.zero_le 1) hpC
            have h0 : ψ_g n i.castSucc j = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport fun h =>
                hNotM _ (by simpa only [Fin.coe_castSucc, add_zero] using hC00.1)
                  (by simpa only [add_zero] using hC00.2) (hm h)
            have h1 : ψ_g n i.succ j = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport fun h =>
                hNotM _ (by simpa only [Fin.val_succ] using hC10.1)
                  (by simpa only [add_zero] using hC10.2) (hm h)
            unfold discDt; rw [h1, h0, sub_self, zero_div]
          · push_neg at hEx
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
        have hOutDy (p : ℝ × ℝ) (hpNotK : p ∉ K) : Dψ_y n p = 0 := by
          by_cases hEx : ∃ (i : Fin (M (φ n) + 2)) (j : Fin (N (φ n) + 1)),
              p ∈ gridCell t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n)) i.val j.val
          · rcases hEx with ⟨i, j, hpC⟩
            dsimp only [Dψ_y]
            rw [gridCellConst_apply_mem (hhtPos (φ n)) (hhyPos (φ n)) _ hpC]
            have hNotM (q : ℝ × ℝ) (h1 : |q.1 - p.1| ≤ ht_seq (φ n)) (h2 : |q.2 - p.2| ≤ hy_seq (φ n)) : q ∉ K_box m := by
              intro hqM; apply hpNotK
              have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
              exact ⟨⟨by linarith only [hqM.1.1, h1'.2, hMt, hδGap], by linarith only [hqM.1.2, h1'.1, hMt, hδGap]⟩,
                ⟨by linarith only [hqM.2.1, h2'.2, hMy, hδGap], by linarith only [hqM.2.2, h2'.1, hMy, hδGap]⟩⟩
            have hC00 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) (Nat.zero_le 1) (Nat.zero_le 1) hpC
            have hC01 := gridCell_corner_dist_le (hhtPos (φ n)) (hhyPos (φ n)) (Nat.zero_le 1) le_rfl hpC
            have h0 : ψ_g n i j.castSucc = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport fun h =>
                hNotM _ (by simpa only [add_zero] using hC00.1)
                  (by simpa only [Fin.coe_castSucc, add_zero] using hC00.2) (hm h)
            have h1 : ψ_g n i j.succ = 0 := by
              dsimp only [ψ_g]
              exact image_eq_zero_of_notMem_tsupport fun h =>
                hNotM _ (by simpa only [add_zero] using hC01.1)
                  (by simpa only [Fin.val_succ] using hC01.2) (hm h)
            unfold discDy; rw [h1, h0, sub_self, zero_div]
          · push_neg at hEx
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hEx i j) _
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hOutDt p hp, mul_zero],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by dsimp only [ADψ_y]; rw [hOutDy p hp, mul_zero, mul_zero]]
        have hEq1 : (fun p => Gt_seq (φ n) p * Dψ_t n p) = gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n))
            (fun i j => discDt (ht_seq (φ n)) (w_disc (φ n)) i j * discDt (ht_seq (φ n)) (ψ_g n) i j) :=
          funext fun p => gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n)) _ _ p
        have hEq2 : (fun p => Gy_seq (φ n) p * ADψ_y n p) = gridCellConst t₁ (ht_seq (φ n)) y₁ (hy_seq (φ n))
            (fun i j => a_disc (φ n) i j * discDy (hy_seq (φ n)) (w_disc (φ n)) i j * discDy (hy_seq (φ n)) (ψ_g n) i j) := by
          funext p; dsimp only [ADψ_y]
          rw [gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n)), gridCellConst_mul (hhtPos (φ n)) (hhyPos (φ n))]
          congr 1; funext i j; ring
        rw [hEq1, hEq2, integral_gridCellConst (hhtPos (φ n)) (hhyPos (φ n)),
          integral_gridCellConst (hhtPos (φ n)) (hhyPos (φ n)), ← mul_add]
        have hSBP := discLinElliptic_sum_by_parts (ht := ht_seq (φ n)) (hy := hy_seq (φ n))
          (a_disc (φ n)) (w_disc (φ n)) (ψ_g n) hBdryZero
        have hLHS0 : (∑ i : Fin (M (φ n)), ∑ j : Fin (N (φ n)),
            discLinElliptic (ht_seq (φ n)) (hy_seq (φ n)) (a_disc (φ n)) (w_disc (φ n)) i j *
              ψ_g n i.succ.castSucc j.succ.castSucc) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hwEL (φ n) i j, zero_mul]
        rw [hLHS0] at hSBP
        have hSum0 : (∑ i : Fin (M (φ n) + 1), ∑ j : Fin (N (φ n) + 2),
              discDt (ht_seq (φ n)) (w_disc (φ n)) i j * discDt (ht_seq (φ n)) (ψ_g n) i j) +
            (∑ i : Fin (M (φ n) + 2), ∑ j : Fin (N (φ n) + 1),
              a_disc (φ n) i j * discDy (hy_seq (φ n)) (w_disc (φ n)) i j * discDy (hy_seq (φ n)) (ψ_g n) i j) = 0 := by
          linarith only [hSBP]
        rw [hSum0, mul_zero]
      exact tendsto_nhds_unique (hLim1.add hLim2) (tendsto_const_nhds.congr' (hEvZero.mono fun _ h => h.symm))

end

end AggarwalHuang

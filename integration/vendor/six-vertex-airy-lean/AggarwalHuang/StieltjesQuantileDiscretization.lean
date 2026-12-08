import AggarwalHuang.StieltjesSubordinationPDE
import AggarwalHuang.DysonEmpiricalConvergence
import AggarwalHuang.ClosedDysonCountMomentLimit

/-!
# Discrete Empirical Quantile Approximation for Subordinated Free-Convolution PDEs

Given a compactly supported positive probability density `ρ₀` on `[a_box, b_box]` and its smooth
subordinated inverse-height PDE solution `S` (produced by
`exists_subordinated_inverseHeight_matching_cauchyJet`), this module constructs an `N`-particle
equal-mass discrete approximation `x_dbm : closedChamber N` (`N = m + 1`) with empirical law
`μ_N := dysonEmpiricalLaw x_dbm.val` and proves:

1. **Equal-mass partition (`exists_equalMass_partition`)**: `a_box = z 0 < z 1 < ... < z N = b_box`
   with `∫_{z k}^{z (k+1)} ρ₀ = 1 / N` and `2 / (3 * ρs * N) ≤ z (k+1) - z k ≤ 2 / (ρs * N)`.
   The cell midpoints `x_dbm i = (z i + z (i+1)) / 2` are strictly increasing, lie in `[a_box, b_box]`,
   and satisfy `x_dbm (i+1) - x_dbm i ≥ 2 / (3 * ρs * N)`.
2. **Global density cap (`empirical_semicircleDensity_le`)**: Using `semicircleConvolutionDensity_eq_verticalRoot`,
   `stieltjesHeightIntegral_verticalRoot_eq`, and `lintegral_cauchy_kernel_eq`, the semicircle free
   convolution density `ρ_N(τ, x)` is bounded globally by `3 * B` for all `x ∈ ℝ` and all `τ ≥ τs / 2`.
3. **Exact discrete quantiles & uniform separation (`exists_exact_empirical_quantiles`)**:
   For every `τ ≥ τs / 2`, there exist exact mid-quantiles `Γ_N(τ, j)` (`j < N`) with
   `ν_N(τ)(Ioi (Γ_N(τ, j))) = (j + 1/2) / N` and uniform separation
   `Γ_N(τ, j) + 1 / (3 * B * N) ≤ Γ_N(τ, i)` for `i < j < N`.
4. **Cell-integral Stieltjes error & `O(1/N)` quantile comparison
   (`exists_discrete_dyson_approximating_subordinated_PDE`)**:
   Exact cancellation of `ρs` and `L` gives `‖m_N w - m₀ w‖ ≤ 12 π / (η N)`,
   `‖m_N' w - m₀' w‖ ≤ 120 π / (η² N)`, `‖w_N - w_0‖ ≤ 24 B / N`, and finally
   `|Γ_N(τ, j) - S(τ, y_star + ((j + 1/2)/N - y_star_N))| ≤ C_disc / N` uniformly on an
   `L`-independent local space-time window around `(τs, y_star_N)`.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set Finset
open SixVertexJams.Dyson
open scoped Topology BigOperators ENNReal ComplexConjugate

noncomputable section

/-! ### Part 1: Equal-Mass Partition and Cell-Midpoint Configuration -/

/-- Equal-mass partition of `[a, b]` for a continuous density `ρ₀` with `ρs / 2 ≤ ρ₀ ≤ (3 / 2) ρs`
and `∫_a^b ρ₀ = 1`. Produces cell boundaries `z : ℕ → ℝ` (`z 0 = a`, `z N = b`) and strictly
increasing cell midpoints `x_dbm : closedChamber (m + 1)`. -/
lemma exists_equalMass_partition {a b ρs : ℝ} {ρ₀ : ℝ → ℝ} (hρs : 0 < ρs) (hab : a < b)
    (hCont : ContinuousOn ρ₀ (Icc a b))
    (hBds : ∀ ξ ∈ Icc a b, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs)
    (hInt1 : ∫ ξ in a..b, ρ₀ ξ = 1) (m : ℕ) :
    let N : ℕ := m + 1
    ∃ (z : ℕ → ℝ) (x_dbm : closedChamber (m + 1)),
      z 0 = a ∧ z N = b ∧
      (∀ k ≤ N, z k ∈ Icc a b) ∧
      (∀ k < N, ∫ ξ in z k..z (k + 1), ρ₀ ξ = (N : ℝ)⁻¹) ∧
      (∀ k < N, 2 / (3 * ρs * (N : ℝ)) ≤ z (k + 1) - z k ∧ z (k + 1) - z k ≤ 2 / (ρs * (N : ℝ))) ∧
      (∀ i : Fin (m + 1), x_dbm.val i = (z i.val + z (i.val + 1)) / 2) ∧
      (∀ i : Fin (m + 1), x_dbm.val i ∈ Icc (z i.val) (z (i.val + 1))) ∧
      (∀ i : Fin (m + 1), x_dbm.val i ∈ Icc a b) ∧
      StrictMono x_dbm.val ∧
      (∀ i : Fin m, 2 / (3 * ρs * (N : ℝ)) ≤ x_dbm.val i.succ - x_dbm.val i.castSucc) := by
  intro N
  have hNPos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  let M (x : ℝ) : ℝ := ∫ ξ in a..x, ρ₀ ξ
  have hIntSub (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      IntervalIntegrable ρ₀ volume u v := by
    refine (hCont.mono ?_).intervalIntegrable
    intro ξ hξ
    rcases le_total u v with hle | hle
    · rw [Set.uIcc_of_le hle] at hξ
      exact ⟨hu.1.trans hξ.1, hξ.2.trans hv.2⟩
    · rw [Set.uIcc_of_ge hle] at hξ
      exact ⟨hv.1.trans hξ.1, hξ.2.trans hu.2⟩
  have hMStep (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      (ρs / 2) * (v - u) ≤ M v - M u ∧ M v - M u ≤ (3 / 2 * ρs) * (v - u) := by
    have hSub : M v - M u = ∫ ξ in u..v, ρ₀ ξ := by
      dsimp only [M]
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hIntSub a u ⟨le_rfl, hab.le⟩ hu) (hIntSub u v hu hv)
      linarith
    rw [hSub]
    have hLo := intervalIntegral.integral_mono_on (μ := volume) huv
      (continuous_const.intervalIntegrable u v) (hIntSub u v hu hv)
      fun ξ hξ => (hBds ξ ⟨hu.1.trans hξ.1, hξ.2.trans hv.2⟩).1
    have hHi := intervalIntegral.integral_mono_on (μ := volume) huv
      (hIntSub u v hu hv) (continuous_const.intervalIntegrable u v)
      fun ξ hξ => (hBds ξ ⟨hu.1.trans hξ.1, hξ.2.trans hv.2⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hLo hHi
    exact ⟨hLo, hHi⟩
  have hMCont : ContinuousOn M (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (3 / 2 * ρs), div_pos hε (by positivity), fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · have ⟨h1, h2⟩ := hMStep x y hx hy hle
      have hPos : 0 ≤ M y - M x := (mul_nonneg (by positivity) (sub_nonneg.mpr hle)).trans h1
      rw [abs_of_nonneg hPos]
      have hAbs : y - x < ε / (3 / 2 * ρs) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy; exact hxy
      calc M y - M x ≤ (3 / 2 * ρs) * (y - x) := h2
        _ < (3 / 2 * ρs) * (ε / (3 / 2 * ρs)) := mul_lt_mul_of_pos_left hAbs (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · have ⟨h1, h2⟩ := hMStep y x hy hx hle
      have hPos : 0 ≤ M x - M y := (mul_nonneg (by positivity) (sub_nonneg.mpr hle)).trans h1
      rw [abs_sub_comm, abs_of_nonneg hPos]
      have hAbs : x - y < ε / (3 / 2 * ρs) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy; exact hxy
      calc M x - M y ≤ (3 / 2 * ρs) * (x - y) := h2
        _ < (3 / 2 * ρs) * (ε / (3 / 2 * ρs)) := mul_lt_mul_of_pos_left hAbs (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  have hMa : M a = 0 := intervalIntegral.integral_same
  have hMb : M b = 1 := hInt1
  have hEx (k : ℕ) (hk : k ≤ N) : ∃ t ∈ Icc a b, M t = (k : ℝ) / (N : ℝ) := by
    have hIn : (k : ℝ) / (N : ℝ) ∈ Icc (M a) (M b) := by
      rw [hMa, hMb]
      exact ⟨by positivity, (div_le_one hNPos).mpr (by exact_mod_cast hk)⟩
    exact intermediate_value_Icc hab.le hMCont hIn
  let z : ℕ → ℝ := fun k =>
    if h0 : k = 0 then a
    else if hN' : k = N then b
    else if hk : k ≤ N then (hEx k hk).choose else b
  have hz0 : z 0 = a := by simp [z]
  have hzN : z N = b := by
    have hNe : N ≠ 0 := Nat.succ_ne_zero m
    simp [z, hNe]
  have hzMem (k : ℕ) (hk : k ≤ N) : z k ∈ Icc a b := by
    dsimp only [z]
    split_ifs with h0 hN'
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact (hEx k hk).choose_spec.1
  have hzVal (k : ℕ) (hk : k ≤ N) : M (z k) = (k : ℝ) / (N : ℝ) := by
    dsimp only [z]
    split_ifs with h0 hN'
    · subst h0; simp [hMa]
    · subst hN'; rw [hMb, div_self hNPos.ne']
    · exact (hEx k hk).choose_spec.2
  have hzStepInt (k : ℕ) (hk : k < N) : ∫ ξ in z k..z (k + 1), ρ₀ ξ = (N : ℝ)⁻¹ := by
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hIntSub a (z k) ⟨le_rfl, hab.le⟩ (hzMem k hk.le))
      (hIntSub (z k) (z (k + 1)) (hzMem k hk.le) (hzMem (k + 1) hk))
    have h1 : M (z (k + 1)) - M (z k) = (N : ℝ)⁻¹ := by
      rw [hzVal (k + 1) hk, hzVal k hk.le]
      push_cast; field_simp [hNPos.ne']; ring
    dsimp only [M] at h1; linarith
  have hzMono (k : ℕ) (hk : k < N) : z k ≤ z (k + 1) := by
    by_contra hLt
    push_neg at hLt
    have ⟨h1, _⟩ := hMStep (z (k + 1)) (z k) (hzMem (k + 1) hk) (hzMem k hk.le) hLt.le
    have hDiff : M (z k) - M (z (k + 1)) = -(N : ℝ)⁻¹ := by
      rw [hzVal k hk.le, hzVal (k + 1) hk]; push_cast; field_simp [hNPos.ne']; ring
    have hPos : 0 < (ρs / 2) * (z k - z (k + 1)) := mul_pos (by positivity) (sub_pos.mpr hLt)
    have hNeg : -(N : ℝ)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hNPos)
    linarith
  have hzWidth (k : ℕ) (hk : k < N) :
      2 / (3 * ρs * (N : ℝ)) ≤ z (k + 1) - z k ∧ z (k + 1) - z k ≤ 2 / (ρs * (N : ℝ)) := by
    have ⟨hLo, hHi⟩ := hMStep (z k) (z (k + 1)) (hzMem k hk.le) (hzMem (k + 1) hk) (hzMono k hk)
    have hDiff : M (z (k + 1)) - M (z k) = (N : ℝ)⁻¹ := by
      rw [hzVal (k + 1) hk, hzVal k hk.le]; push_cast; field_simp [hNPos.ne']; ring
    rw [hDiff] at hLo hHi
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have h1 : 1 = (N : ℝ)⁻¹ * (N : ℝ) := (inv_mul_cancel₀ hNPos.ne').symm
      nlinarith [hHi, h1]
    · rw [le_div_iff₀ (by positivity)]
      have h1 : 1 = (N : ℝ)⁻¹ * (N : ℝ) := (inv_mul_cancel₀ hNPos.ne').symm
      nlinarith [hLo, h1]
  let x_val (i : Fin (m + 1)) : ℝ := (z i.val + z (i.val + 1)) / 2
  have hxGap (i : Fin m) : 2 / (3 * ρs * (N : ℝ)) ≤ x_val i.succ - x_val i.castSucc := by
    simp only [x_val, Fin.val_succ, Fin.coe_castSucc]
    have h1 := (hzWidth i.val (by omega)).1
    have h2 := (hzWidth (i.val + 1) (by omega)).1
    linarith
  have hxStrict : StrictMono x_val := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have h1 := hxGap i
    have hPos : (0 : ℝ) < 2 / (3 * ρs * (N : ℝ)) := by positivity
    linarith
  let x_dbm : closedChamber (m + 1) := ⟨x_val, hxStrict.monotone⟩
  refine ⟨z, x_dbm, hz0, hzN, hzMem, hzStepInt, hzWidth, fun _ => rfl, fun i => ?_, fun i => ?_,
    hxStrict, hxGap⟩
  · have hle := hzMono i.val i.isLt
    exact ⟨by dsimp only [x_dbm, x_val]; linarith, by dsimp only [x_dbm, x_val]; linarith⟩
  · have h1 := hzMem i.val i.isLt.le
    have h2 := hzMem (i.val + 1) i.isLt
    exact ⟨by dsimp only [x_dbm, x_val]; linarith [h1.1, h2.1],
           by dsimp only [x_dbm, x_val]; linarith [h1.2, h2.2]⟩

/-! ### Part 2: Global Density Cap and Uniform Quantile Separation -/

/-- **Global `3 * B` density cap:** If `x : Fin (m + 1) → ℝ` is strictly increasing with minimum
adjacent spacing `≥ 2 / (3 * ρs * (m + 1))` (`ρs ≤ B`, `2 ≤ B`), then for any `τ ≥ c₀ * L⁻¹ / 2`
and `m + 1 ≥ L / c₀`, the semicircle free convolution density of `μ_N := dysonEmpiricalLaw x`
is bounded globally by `3 * B` everywhere on `ℝ`. -/
lemma empirical_semicircleDensity_le {m : ℕ} {B ρs c₀ L τ : ℝ}
    (hB : 2 ≤ B) (hρsPos : 0 < ρs) (hρsHi : ρs ≤ B) (hc₀ : 0 < c₀) (hL : 0 < L)
    (hτLo : c₀ * L⁻¹ / 2 ≤ τ) (hNGe : L / c₀ ≤ ((m + 1 : ℕ) : ℝ))
    {x : Fin (m + 1) → ℝ} (hxStrict : StrictMono x)
    (hxGap : ∀ i : Fin m, 2 / (3 * ρs * ((m + 1 : ℕ) : ℝ)) ≤ x i.succ - x i.castSucc)
    (ξ : ℝ) :
    let μ_N : Measure ℝ := dysonEmpiricalLaw x
    let hμ_N := dysonEmpiricalLaw_ne_zero x
    let hτ : 0 < τ := lt_of_lt_of_le (by positivity) hτLo
    semicircleConvolutionDensity μ_N hμ_N hτ ξ ≤ 3 * B := by
  intro μ_N hμ_N hτ
  rw [semicircleConvolutionDensity_eq_verticalRoot]
  let E := stieltjesSubordinationReal μ_N hμ_N hτ (ξ : ℂ)
  let v := stieltjesVerticalRoot μ_N τ⁻¹ E
  by_cases hv : v ≤ 0
  · have hv0 : v = 0 := le_antisymm hv (stieltjesVerticalRoot_nonneg _ _ _)
    change v / (τ * Real.pi) ≤ 3 * B
    rw [hv0, zero_div]; positivity
  · push_neg at hv
    have hEq : stieltjesHeightIntegral μ_N E v = τ⁻¹ := stieltjesHeightIntegral_verticalRoot_eq hv
    let N : ℕ := m + 1
    have hNPos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
    let h_min : ℝ := 2 / (3 * ρs * (N : ℝ))
    have hhMinPos : 0 < h_min := by dsimp only [h_min]; positivity
    -- Express `stieltjesHeightIntegral μ_N E v` as a finite average over `Fin (m + 1)`!
    let g (t : ℝ) : ℝ := ((t - E) ^ 2 + v ^ 2)⁻¹
    have hgPos (t : ℝ) : 0 < g t := inv_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv))
    have hgCont : Continuous g :=
      ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).inv₀
        fun t => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)).ne'
    have hSumEq : stieltjesHeightIntegral μ_N E v = (∑ i : Fin (m + 1), g (x i)) / (N : ℝ) := by
      dsimp only [stieltjesHeightIntegral, μ_N]
      have hFun : (fun y : ℝ => (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) y)⁻¹) = g := by
        funext y
        simp only [stieltjesQuadraticDenominator, stieltjesSpectralPoint_re, stieltjesSpectralPoint_im, g]
      rw [hFun, integral_dysonEmpiricalLaw x hgCont.measurable]
      push_cast [N]; rfl
    -- Split `Fin (m + 1)` at `k₀ = #{i | x i < E}` and compare every non-boundary term to adjacent intervals!
    let k₀ : ℕ := (Finset.univ.filter fun i : Fin (m + 1) => x i < E).card
    have hLtOfLt (i : Fin (m + 1)) (hi : i.val < k₀) : x i < E := by
      by_contra hGe; push_neg at hGe
      have hSub : (Finset.univ.filter fun j : Fin (m + 1) => x j < E) ⊆
          Finset.univ.filter fun j : Fin (m + 1) => j.val < i.val := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        exact hxStrict.lt_iff_lt.mp (hj.2.trans_le hGe)
      have hCardLe : k₀ ≤ i.val := by
        have h1 := Finset.card_le_card hSub
        have h2 : (Finset.univ.filter fun j : Fin (m + 1) => j.val < i.val).card = i.val := by
          have hBij : (Finset.univ.filter fun j : Fin (m + 1) => j.val < i.val).card =
              (Finset.range i.val).card := by
            refine Finset.card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) i.isLt⟩, ?_, rfl⟩)
            · exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩
          rw [hBij, Finset.card_range]
        omega
      omega
    have hGeOfGe (i : Fin (m + 1)) (hi : k₀ ≤ i.val) : E ≤ x i := by
      by_contra hLt; push_neg at hLt
      have hSub : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val) ⊆
          Finset.univ.filter fun j : Fin (m + 1) => x j < E := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, (hxStrict.monotone hj.2).trans_lt hLt⟩
      have hCardLe : i.val + 1 ≤ k₀ := by
        have h1 := Finset.card_le_card hSub
        have h2 : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val).card = i.val + 1 := by
          have hBij : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val).card =
              (Finset.range (i.val + 1)).card := by
            refine Finset.card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩, ?_, rfl⟩)
            · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩
          rw [hBij, Finset.card_range]
        omega
      omega
    -- Bound `∑ i : Fin (m + 1), g (x i) ≤ 2 * v⁻² + h_min⁻¹ * (π / v)`!
    let I_seg (j : Fin m) : ℝ := ∫ t in x j.castSucc..x j.succ, g t
    have hIsegNN (j : Fin m) : 0 ≤ I_seg j :=
      intervalIntegral.integral_nonneg (hxStrict.monotone (Nat.le_succ _)) fun t _ => (hgPos t).le
    have hIsegSum : ∑ j : Fin m, I_seg j ≤ Real.pi / v := by
      have hAdj : ∑ j : Fin m, I_seg j = ∫ t in x ⟨0, Nat.succ_pos m⟩..x ⟨m, Nat.lt_succ_self m⟩, g t := by
        have h1 := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun k : ℕ => if hk : k < m + 1 then x ⟨k, hk⟩ else x ⟨m, Nat.lt_succ_self m⟩)
          (f := g) (μ := volume) (n := m)
          fun k _ => hgCont.intervalIntegrable _ _
        have hRew : ∑ j : Fin m, I_seg j =
            ∑ j : Fin m, (if hj : j.val < m then I_seg ⟨j.val, hj⟩ else 0) :=
          Finset.sum_congr rfl fun j _ => by rw [dif_pos j.isLt]
        rw [hRew, Fin.sum_univ_eq_sum_range (fun k => if hk : k < m then I_seg ⟨k, hk⟩ else 0)]
        have hCongr : ∑ k ∈ Finset.range m, (if hk : k < m then I_seg ⟨k, hk⟩ else 0) =
            ∑ k ∈ Finset.range m, ∫ t in (if hk : k < m + 1 then x ⟨k, hk⟩ else x ⟨m, Nat.lt_succ_self m⟩)..
              (if hk : k + 1 < m + 1 then x ⟨k + 1, hk⟩ else x ⟨m, Nat.lt_succ_self m⟩), g t := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k < m := Finset.mem_range.mp hk
          rw [dif_pos hk', dif_pos (by omega), dif_pos (by omega)]; rfl
        rw [hCongr, h1]
        rw [dif_pos (Nat.succ_pos m), dif_pos (Nat.lt_succ_self m)]
      rw [hAdj, intervalIntegral.integral_of_le (hxStrict.monotone (Nat.zero_le m))]
      calc ∫ t in Ioc (x ⟨0, Nat.succ_pos m⟩) (x ⟨m, Nat.lt_succ_self m⟩), g t
          ≤ ∫ t : ℝ, g t :=
            setIntegral_le_integral (integrable_cauchy_kernel hv) (ae_of_all _ fun t => (hgPos t).le)
        _ = Real.pi / v := lintegral_cauchy_kernel_eq hv
    have hkLe : k₀ ≤ m + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le Finset.univ (fun j : Fin (m + 1) => x j < E)
    -- Termwise bound for `i : Fin (m + 1)`:
    let termBd (i : Fin (m + 1)) : ℝ :=
      if h1 : i.val + 1 < k₀ then h_min⁻¹ * I_seg ⟨i.val, by omega⟩
      else if h2 : k₀ < i.val then h_min⁻¹ * I_seg ⟨i.val - 1, by have := i.isLt; omega⟩
      else (v ^ 2)⁻¹
    have hTermLe (i : Fin (m + 1)) : g (x i) ≤ termBd i := by
      dsimp only [termBd]
      split_ifs with h1 h2
      · have hj : i.val < m := by omega
        let j : Fin m := ⟨i.val, hj⟩
        have hSuccLt : x j.succ < E := hLtOfLt j.succ (by simpa only [Fin.val_succ] using h1)
        have hMono : ∀ t ∈ Icc (x j.castSucc) (x j.succ), g (x i) ≤ g t := fun t ht => by
          have hSub : E - t ≤ E - x i := by
            have hEq : x j.castSucc = x i := rfl
            linarith [ht.1]
          have hNN : 0 ≤ E - t := by linarith [ht.2, hSuccLt]
          have hSq : (t - E) ^ 2 ≤ (x i - E) ^ 2 := by
            have hA : (t - E) ^ 2 = (E - t) ^ 2 := by ring
            have hB' : (x i - E) ^ 2 = (E - x i) ^ 2 := by ring
            rw [hA, hB']; exact pow_le_pow_left₀ hNN hSub 2
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
        have hInt := intervalIntegral.integral_mono_on (μ := volume)
          (hxStrict.monotone (Nat.le_succ _)) (continuous_const.intervalIntegrable _ _)
          (hgCont.intervalIntegrable _ _) hMono
        rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
        have hGap : h_min ≤ x j.succ - x j.castSucc := hxGap j
        have hMul : h_min * g (x i) ≤ I_seg j :=
          (mul_le_mul_of_nonneg_right hGap (hgPos _).le).trans hInt
        rw [← div_eq_inv_mul, le_div_iff₀' hhMinPos]; exact hMul
      · have hj : i.val - 1 < m := by omega
        let j : Fin m := ⟨i.val - 1, hj⟩
        have hPrevGe : E ≤ x j.castSucc := hGeOfGe j.castSucc (by simp only [Fin.coe_castSucc, j]; omega)
        have hEqSucc : x j.succ = x i := by congr 1; apply Fin.ext; simp only [Fin.val_succ, j]; omega
        have hMono : ∀ t ∈ Icc (x j.castSucc) (x j.succ), g (x i) ≤ g t := fun t ht => by
          have hSub : t - E ≤ x i - E := by rw [← hEqSucc]; linarith [ht.2]
          have hNN : 0 ≤ t - E := by linarith [ht.1, hPrevGe]
          have hSq : (t - E) ^ 2 ≤ (x i - E) ^ 2 := pow_le_pow_left₀ hNN hSub 2
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
        have hInt := intervalIntegral.integral_mono_on (μ := volume)
          (hxStrict.monotone (Nat.le_succ _)) (continuous_const.intervalIntegrable _ _)
          (hgCont.intervalIntegrable _ _) hMono
        rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
        have hGap : h_min ≤ x j.succ - x j.castSucc := hxGap j
        have hMul : h_min * g (x i) ≤ I_seg j :=
          (mul_le_mul_of_nonneg_right hGap (hgPos _).le).trans hInt
        rw [← div_eq_inv_mul, le_div_iff₀' hhMinPos]; exact hMul
      · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    -- Sum `termBd` over `Fin (m + 1)`: at most 2 indices fall in the `else` branch, and the two `I_seg` branches are disjoint!
    let S_L := Finset.univ.filter fun i : Fin (m + 1) => i.val + 1 < k₀
    let S_R := Finset.univ.filter fun i : Fin (m + 1) => ¬(i.val + 1 < k₀) ∧ k₀ < i.val
    let S_M := Finset.univ.filter fun i : Fin (m + 1) => ¬(i.val + 1 < k₀) ∧ ¬(k₀ < i.val)
    have hSMCard : S_M.card ≤ 2 := by
      have hSub : S_M.image Fin.val ⊆ {k₀ - 1, k₀} := by
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        have hP := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc S_M.card = (S_M.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ ({k₀ - 1, k₀} : Finset ℕ).card := Finset.card_le_card hSub
        _ ≤ 2 := Finset.card_le_two
    have hSumTerm : ∑ i : Fin (m + 1), termBd i ≤ 2 * (v ^ 2)⁻¹ + h_min⁻¹ * (∑ j : Fin m, I_seg j) := by
      have hPart : (Finset.univ : Finset (Fin (m + 1))) = S_L ∪ (S_R ∪ S_M) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S_L, S_R, S_M]; tauto
      have hDisj1 : Disjoint S_L (S_R ∪ S_M) := Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_filter, S_L, S_R, S_M] at h1 h2; tauto
      have hDisj2 : Disjoint S_R S_M := Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_filter, S_R, S_M] at h1 h2; tauto
      rw [hPart, Finset.sum_union hDisj1, Finset.sum_union hDisj2]
      have hMid : ∑ i ∈ S_M, termBd i ≤ 2 * (v ^ 2)⁻¹ := by
        have hEq : ∑ i ∈ S_M, termBd i = ∑ _i ∈ S_M, (v ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun i hi => by
            have hP := (Finset.mem_filter.mp hi).2
            dsimp only [termBd]; rw [dif_neg hP.1, dif_neg hP.2]
        rw [hEq, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSMCard) (by positivity)
      -- Embed `S_L ∪ S_R` injectively into `Fin m`!
      let T_L : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.val + 1 < k₀
      let T_R : Finset (Fin m) := Finset.univ.filter fun j : Fin m => k₀ ≤ j.val + 1 ∧ k₀ < j.val + 1
      have hDisjT : Disjoint T_L T_R := Finset.disjoint_left.mpr fun j h1 h2 => by
        simp only [Finset.mem_filter, T_L, T_R] at h1 h2; omega
      have hSL : ∑ i ∈ S_L, termBd i = ∑ j ∈ T_L, h_min⁻¹ * I_seg j := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
          (fun i hi => by
            have h1 := (Finset.mem_filter.mp hi).2
            dsimp only [termBd]; rw [dif_pos h1])
      have hSR : ∑ i ∈ S_R, termBd i = ∑ j ∈ T_R, h_min⁻¹ * I_seg j := by
        refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun i hi => by
            have hP := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
          (fun i₁ h₁ i₂ h₂ h => by
            have hP1 := (Finset.mem_filter.mp h₁).2
            have hP2 := (Finset.mem_filter.mp h₂).2
            have hvEq : i₁.val - 1 = i₂.val - 1 := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun j hj => ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hP := (Finset.mem_filter.mp hj).2; simp only [Fin.val_succ]; omega⟩, Fin.ext (by simp)⟩)
          (fun i hi => by
            have hP := (Finset.mem_filter.mp hi).2
            dsimp only [termBd]; rw [dif_neg hP.1, dif_pos hP.2])
      have hLR : ∑ i ∈ S_L, termBd i + ∑ i ∈ S_R, termBd i ≤ h_min⁻¹ * ∑ j : Fin m, I_seg j := by
        rw [hSL, hSR, ← Finset.sum_union hDisjT, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hhMinPos.le)
        exact Finset.sum_le_univ_sum_of_nonneg hIsegNN
      linarith
    have hTauInvLe : τ⁻¹ ≤ 2 / ((N : ℝ) * v ^ 2) + (3 * Real.pi * ρs) / (2 * v) := by
      have h1 : τ⁻¹ ≤ (2 * (v ^ 2)⁻¹ + h_min⁻¹ * (Real.pi / v)) / (N : ℝ) := by
        rw [← hEq, hSumEq]
        refine div_le_div_of_nonneg_right ?_ hNPos.le
        exact (Finset.sum_le_sum fun i _ => hTermLe i).trans
          (hSumTerm.trans (add_le_add_right (mul_le_mul_of_nonneg_left hIsegSum (inv_nonneg.mpr hhMinPos.le)) _))
      have hAlg : (2 * (v ^ 2)⁻¹ + h_min⁻¹ * (Real.pi / v)) / (N : ℝ) =
          2 / ((N : ℝ) * v ^ 2) + (3 * Real.pi * ρs) / (2 * v) := by
        dsimp only [h_min]; field_simp [hNPos.ne', hv.ne', hρsPos.ne']
      rwa [hAlg] at h1
    -- Conclude `v / (τ * π) ≤ 3 * B` by contradiction!
    change v / (τ * Real.pi) ≤ 3 * B
    by_contra hGt
    push_neg at hGt
    have hvGt : 3 * B * τ * Real.pi < v := by
      have h1 := (lt_div_iff₀ (mul_pos hτ Real.pi_pos)).mp hGt; linarith
    have hMul : v / τ ≤ 2 / ((N : ℝ) * v) + (3 / 2) * Real.pi * ρs := by
      have h1 := mul_le_mul_of_nonneg_right hTauInvLe hv.le
      have hLhs : τ⁻¹ * v = v / τ := by ring
      have hRhs : (2 / ((N : ℝ) * v ^ 2) + (3 * Real.pi * ρs) / (2 * v)) * v =
          2 / ((N : ℝ) * v) + (3 / 2) * Real.pi * ρs := by
        field_simp [hNPos.ne', hv.ne']
      linarith only [h1, hLhs, hRhs]
    have hNvGt : (3 / 2) * B * Real.pi ≤ (N : ℝ) * v := by
      have h1 : (3 / 2) * B * (c₀ * L⁻¹) * Real.pi < v := by
        have hA : (3 / 2) * B * (c₀ * L⁻¹) ≤ 3 * B * τ := by nlinarith only [hτLo, hB]
        nlinarith only [hvGt, hA, Real.pi_pos]
      have h2 : L / c₀ ≤ (N : ℝ) := hNGe
      have h3 : (3 / 2) * B * Real.pi = (L / c₀) * ((3 / 2) * B * (c₀ * L⁻¹) * Real.pi) := by
        field_simp [hc₀.ne', hL.ne']
      calc (3 / 2) * B * Real.pi = (L / c₀) * ((3 / 2) * B * (c₀ * L⁻¹) * Real.pi) := h3
        _ ≤ (N : ℝ) * ((3 / 2) * B * (c₀ * L⁻¹) * Real.pi) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ (N : ℝ) * v := mul_le_mul_of_nonneg_left h1.le hNPos.le
    have hSmall : 2 / ((N : ℝ) * v) ≤ (3 / 2) * Real.pi * B := by
      have h1 : 2 / ((N : ℝ) * v) ≤ 2 / ((3 / 2) * B * Real.pi) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hNvGt
      have h2 : 2 / ((3 / 2) * B * Real.pi) ≤ (3 / 2) * Real.pi * B := by
        rw [div_le_iff₀ (by positivity)]
        have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hBPi : (6 : ℝ) ≤ B * Real.pi := by nlinarith only [hB, hPi]
        nlinarith only [hBPi]
      exact h1.trans h2
    have hρB : (3 / 2) * Real.pi * ρs ≤ (3 / 2) * Real.pi * B := by
      nlinarith only [hρsHi, Real.pi_pos]
    have hVdivGt : 3 * Real.pi * B < v / τ := by
      rw [lt_div_iff₀ hτ]; linarith only [hvGt]
    linarith only [hMul, hSmall, hρB, hVdivGt]

/-- Given a compactly supported probability measure `μ ≠ 0` whose semicircle free convolution density
at `τ > 0` is bounded globally by `M_ρ > 0`, there exist exact mid-quantiles `Γ : ℕ → ℝ` for
`j < N` with `ν.real (Ioi (Γ j)) = (j + 1/2) / N` and uniform separation `1 / (M_ρ * N)`. -/
lemma exists_exact_quantiles_of_density_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≠ 0)
    {τ R M_ρ : ℝ} (hτ : 0 < τ) (hR : ∀ᵐ ξ : ℝ ∂μ, |ξ| ≤ R) (hMρ : 0 < M_ρ)
    (hDensLe : ∀ ξ : ℝ, semicircleConvolutionDensity μ hμ hτ ξ ≤ M_ρ) (N : ℕ) (hN : 0 < N) :
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    ∃ Γ : ℕ → ℝ,
      (∀ j < N, ν.real (Ioi (Γ j)) = ((j : ℝ) + 1 / 2) / (N : ℝ)) ∧
      (∀ i j : ℕ, i < j → j < N → Γ j + 1 / (M_ρ * (N : ℝ)) ≤ Γ i) := by
  intro ν
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hνUniv : ν.real univ = 1 := by
    rw [measureReal_def, semicircleFreeConvolutionMeasure_univ μ hμ hτ hR, measure_univ, ENNReal.toReal_one]
  obtain ⟨S_supp, hSupp⟩ := ae_supportBound_semicircleFreeConvolutionMeasure μ hμ hτ hR
  let a := -max S_supp 0 - 1
  let b := max S_supp 0 + 1
  have hab : a < b := by dsimp only [a, b]; linarith [le_max_right S_supp 0]
  have hTailSub (u v : ℝ) (huv : u ≤ v) :
      ν.real (Ioi u) - ν.real (Ioi v) = ∫ ξ in u..v, semicircleConvolutionDensity μ hμ hτ ξ := by
    have hUnion : Ioi u = Ioc u v ∪ Ioi v := (Set.Ioc_union_Ioi_eq_Ioi huv).symm
    have hDisj : Disjoint (Ioc u v) (Ioi v) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
    have hAdd : ν.real (Ioi u) = ν.real (Ioc u v) + ν.real (Ioi v) := by
      rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
    have hIoc : ν.real (Ioc u v) = ∫ ξ in u..v, semicircleConvolutionDensity μ hμ hτ ξ := by
      rw [intervalIntegral.integral_of_le huv]
      dsimp only [ν, semicircleFreeConvolutionMeasure]
      rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
        ← integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ hμ hτ ξ)
          (continuous_semicircleConvolutionDensity μ hμ hτ).aestronglyMeasurable]
    linarith
  have hTailLip (u v : ℝ) (huv : u ≤ v) :
      0 ≤ ν.real (Ioi u) - ν.real (Ioi v) ∧ ν.real (Ioi u) - ν.real (Ioi v) ≤ M_ρ * (v - u) := by
    rw [hTailSub u v huv]
    constructor
    · exact intervalIntegral.integral_nonneg huv fun ξ _ => semicircleConvolutionDensity_nonneg μ hμ hτ ξ
    · have hHi := intervalIntegral.integral_mono_on (μ := volume) huv
        ((continuous_semicircleConvolutionDensity μ hμ hτ).intervalIntegrable u v)
        (continuous_const.intervalIntegrable u v) (fun ξ _ => hDensLe ξ)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hHi
      exact hHi
  have hTailCont : Continuous (fun x : ℝ => ν.real (Ioi x)) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / M_ρ, div_pos hε hMρ, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hle | hle
    · have ⟨h1, h2⟩ := hTailLip x y hle
      rw [abs_sub_comm, abs_of_nonneg h1]
      have hy' : y - x < ε / M_ρ := by rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hy; exact hy
      calc ν.real (Ioi x) - ν.real (Ioi y) ≤ M_ρ * (y - x) := h2
        _ < M_ρ * (ε / M_ρ) := mul_lt_mul_of_pos_left hy' hMρ
        _ = ε := mul_div_cancel₀ ε hMρ.ne'
    · have ⟨h1, h2⟩ := hTailLip y x hle
      rw [abs_of_nonneg h1]
      have hy' : x - y < ε / M_ρ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hy; exact hy
      calc ν.real (Ioi y) - ν.real (Ioi x) ≤ M_ρ * (x - y) := h2
        _ < M_ρ * (ε / M_ρ) := mul_lt_mul_of_pos_left hy' hMρ
        _ = ε := mul_div_cancel₀ ε hMρ.ne'
  have hTailA : ν.real (Ioi a) = 1 := by
    have hNull : ν (Iic a) = 0 := by
      have hSupp' : ν {x : ℝ | ¬ |x| ≤ S_supp} = 0 := by
        simpa only [ae_iff] using hSupp
      refine measure_mono_null (fun ξ hξ => ?_) hSupp'
      intro hAbs
      simp only [Set.mem_Iic, a] at hξ
      linarith [(abs_le.mp hAbs).1, le_max_left S_supp 0]
    have hAdd : ν.real (Iic a) + ν.real (Ioi a) = ν.real univ := by
      have hDisj : Disjoint (Iic a) (Ioi a) :=
        Set.disjoint_left.mpr fun (ξ : ℝ) (h1 : ξ ≤ a) (h2 : a < ξ) => not_lt_of_ge h1 h2
      have hU : ν.real (Iic a ∪ Ioi a) = ν.real (Iic a) + ν.real (Ioi a) :=
        measureReal_union hDisj measurableSet_Ioi
      rw [Set.Iic_union_Ioi] at hU
      exact hU.symm
    rw [measureReal_def, hNull, ENNReal.toReal_zero, zero_add, hνUniv] at hAdd
    exact hAdd
  have hTailB : ν.real (Ioi b) = 0 := by
    rw [measureReal_def]
    have hNull : ν (Ioi b) = 0 := by
      have hSupp' : ν {x : ℝ | ¬ |x| ≤ S_supp} = 0 := by
        simpa only [ae_iff] using hSupp
      refine measure_mono_null (fun ξ hξ => ?_) hSupp'
      intro hAbs
      simp only [Set.mem_Ioi, b] at hξ
      linarith [(abs_le.mp hAbs).2, le_max_left S_supp 0]
    rw [hNull, ENNReal.toReal_zero]
  have hEx (j : ℕ) (hj : j < N) : ∃ x ∈ Icc a b, ν.real (Ioi x) = ((j : ℝ) + 1 / 2) / (N : ℝ) := by
    have hIn : ((j : ℝ) + 1 / 2) / (N : ℝ) ∈ Icc (ν.real (Ioi b)) (ν.real (Ioi a)) := by
      rw [hTailA, hTailB]
      refine ⟨by positivity, (div_le_one hNPos).mpr ?_⟩
      have h1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
      linarith
    exact intermediate_value_Icc' hab.le hTailCont.continuousOn hIn
  let Γ : ℕ → ℝ := fun j => if hj : j < N then (hEx j hj).choose else 0
  have hΓEq (j : ℕ) (hj : j < N) : ν.real (Ioi (Γ j)) = ((j : ℝ) + 1 / 2) / (N : ℝ) := by
    dsimp only [Γ]; rw [dif_pos hj]; exact (hEx j hj).choose_spec.2
  refine ⟨Γ, hΓEq, fun i j hij hjN => ?_⟩
  have hDiff : ν.real (Ioi (Γ j)) - ν.real (Ioi (Γ i)) = ((j : ℝ) - (i : ℝ)) / (N : ℝ) := by
    rw [hΓEq j hjN, hΓEq i (hij.trans hjN)]; ring
  have hPosDiff : (N : ℝ)⁻¹ ≤ ν.real (Ioi (Γ j)) - ν.real (Ioi (Γ i)) := by
    rw [hDiff, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hNPos.le
    have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    linarith
  have hLe : Γ j ≤ Γ i := by
    by_contra hGt; push_neg at hGt
    have h1 := (hTailLip (Γ i) (Γ j) hGt.le).1
    have h2 : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNPos
    linarith
  have hLip := (hTailLip (Γ j) (Γ i) hLe).2
  have hSep : (N : ℝ)⁻¹ ≤ M_ρ * (Γ i - Γ j) := hPosDiff.trans hLip
  have hDiv : 1 / (M_ρ * (N : ℝ)) ≤ Γ i - Γ j := by
    rw [div_le_iff₀ (mul_pos hMρ hNPos)]
    have h1 := mul_le_mul_of_nonneg_right hSep hNPos.le
    rw [inv_mul_cancel₀ hNPos.ne'] at h1
    linarith
  linarith

/-! ### Part 3: Cell-Integral Stieltjes Transform and Derivative Error Bounds -/

/-- Exact cell-by-cell Stieltjes transform and derivative comparison between a continuous probability
density `ρ₀` on `[a, b]` and its equal-mass empirical measure `μ_N = dysonEmpiricalLaw x_dbm.val`.
Crucially, `ρs` cancels completely, yielding `12 * π / (η * N)` and `120 * π / (η² * N)`! -/
lemma stieltjes_cell_error_bounds {m : ℕ} {a b ρs η : ℝ} {ρ₀ : ℝ → ℝ}
    (hρs : 0 < ρs) (hη : 0 < η)
    (hCont : ContinuousOn ρ₀ (Icc a b)) (hMeas : Measurable ρ₀)
    (hBds : ∀ ξ ∈ Icc a b, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs)
    (hOut : ∀ ξ, ξ ∉ Icc a b → ρ₀ ξ = 0)
    {z : ℕ → ℝ} {x : Fin (m + 1) → ℝ}
    (hz0 : z 0 = a) (hzN : z (m + 1) = b)
    (hzMem : ∀ k ≤ m + 1, z k ∈ Icc a b)
    (hzInt : ∀ k < m + 1, ∫ ξ in z k..z (k + 1), ρ₀ ξ = ((m + 1 : ℕ) : ℝ)⁻¹)
    (hzWidth : ∀ k < m + 1, 0 ≤ z (k + 1) - z k ∧ z (k + 1) - z k ≤ 2 / (ρs * ((m + 1 : ℕ) : ℝ)))
    (hxCell : ∀ i : Fin (m + 1), x i ∈ Icc (z i.val) (z (i.val + 1)))
    (hhSmall : 2 / (ρs * ((m + 1 : ℕ) : ℝ)) ≤ η / 4)
    {w : ℂ} (hwIm : η / 2 ≤ w.im) :
    let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
    let μ_N : Measure ℝ := dysonEmpiricalLaw x
    let N : ℝ := ((m + 1 : ℕ) : ℝ)
    ‖stieltjesTransform μ_N w - stieltjesTransform μ₀ w‖ ≤ 12 * Real.pi / (η * N) ∧
    ‖deriv (stieltjesTransform μ_N) w - deriv (stieltjesTransform μ₀) w‖ ≤ 120 * Real.pi / (η ^ 2 * N) := by
  intro μ₀ μ_N N
  have hNPos : 0 < N := by dsimp only [N]; positivity
  have hwPos : 0 < w.im := lt_of_lt_of_le (half_pos hη) hwIm
  let h_max : ℝ := 2 / (ρs * N)
  have hhMaxNN : 0 ≤ h_max := by dsimp only [h_max]; positivity
  have hρNN (ξ : ℝ) : 0 ≤ ρ₀ ξ := by
    by_cases hIn : ξ ∈ Icc a b
    · linarith [(hBds ξ hIn).1]
    · rw [hOut ξ hIn]
  have hIntSub (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : IntervalIntegrable ρ₀ volume u v := by
    refine (hCont.mono ?_).intervalIntegrable
    intro ξ hξ
    rcases le_total u v with hle | hle
    · rw [Set.uIcc_of_le hle] at hξ; exact ⟨hu.1.trans hξ.1, hξ.2.trans hv.2⟩
    · rw [Set.uIcc_of_ge hle] at hξ; exact ⟨hv.1.trans hξ.1, hξ.2.trans hu.2⟩
  have hCellSub (i : Fin (m + 1)) : Icc (z i.val) (z (i.val + 1)) ⊆ Icc a b := fun ξ hξ =>
    ⟨(hzMem i.val i.isLt.le).1.trans hξ.1, hξ.2.trans (hzMem (i.val + 1) i.isLt).2⟩
  -- Pointwise norm comparison on each cell: `‖(x i - w)‖ ∈ [‖ξ - w‖ / 2, 3/2 * ‖ξ - w‖]`!
  have hNormLower (ξ : ℝ) : η / 2 ≤ ‖(ξ : ℂ) - w‖ := by
    have h1 := Complex.abs_im_le_norm ((ξ : ℂ) - w)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hwPos] at h1
    exact hwIm.trans h1
  have hCellNorm (i : Fin (m + 1)) (ξ : ℝ) (hξ : ξ ∈ Icc (z i.val) (z (i.val + 1))) :
      |x i - ξ| ≤ h_max ∧
      (1 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ ≤ ‖(x i : ℂ) - w‖ ∧
      ‖(x i : ℂ) - w‖ ≤ (3 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ := by
    have hXi := hxCell i
    have hDist : |x i - ξ| ≤ h_max := by
      rw [abs_le]
      have hW := (hzWidth i.val i.isLt).2
      exact ⟨by linarith [hXi.1, hξ.2], by linarith [hXi.2, hξ.1]⟩
    have hDiffNorm : ‖((x i : ℂ) - w) - ((ξ : ℂ) - w)‖ ≤ h_max := by
      rw [show ((x i : ℂ) - w) - ((ξ : ℂ) - w) = ((x i - ξ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      exact hDist
    have hLow : (1 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ ≤ ‖(x i : ℂ) - w‖ := by
      have hRev := norm_sub_norm_le ((ξ : ℂ) - w) ((x i : ℂ) - w)
      have hSym : ‖((ξ : ℂ) - w) - ((x i : ℂ) - w)‖ = ‖((x i : ℂ) - w) - ((ξ : ℂ) - w)‖ :=
        norm_sub_rev _ _
      have hQuarter : h_max ≤ (1 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ := by linarith [hhSmall, hNormLower ξ]
      linarith only [hRev, hSym, hDiffNorm, hQuarter]
    have hHigh : ‖(x i : ℂ) - w‖ ≤ (3 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ := by
      have hTri : ‖(x i : ℂ) - w‖ ≤ ‖(ξ : ℂ) - w‖ + ‖((x i : ℂ) - w) - ((ξ : ℂ) - w)‖ :=
        norm_le_insert' ((x i : ℂ) - w) ((ξ : ℂ) - w)
      have hQuarter : h_max ≤ (1 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ := by linarith [hhSmall, hNormLower ξ]
      linarith
    exact ⟨hDist, hLow, hHigh⟩
  have hKernelCont (k : ℕ) : Continuous (fun ξ : ℝ => ((ξ : ℂ) - w)⁻¹ ^ k) :=
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ fun ξ => by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith).pow k
  have hSumCells (f : ℝ → ℂ) (hf : ContinuousOn f (Icc a b)) :
      (∫ ξ : ℝ, f ξ ∂μ₀) = ∑ i : Fin (m + 1), ∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * f ξ := by
    have hSub : ∀ ξ : ℝ, (ρ₀ ξ : ℂ) * f ξ = (ρ₀ ξ) • f ξ := fun ξ => by rw [Complex.real_smul]
    have hIntEq : (∫ ξ : ℝ, f ξ ∂μ₀) = ∫ ξ : ℝ, (ρ₀ ξ : ℂ) * f ξ := by
      dsimp only [μ₀]
      rw [integral_withDensity_eq_integral_toReal_smul hMeas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρNN ξ), Complex.real_smul]
    have hSupportEq : (∫ ξ : ℝ, (ρ₀ ξ : ℂ) * f ξ) = ∫ ξ in Ioc a b, (ρ₀ ξ : ℂ) * f ξ := by
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_ae_diff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (Set.subset_univ _) ?_
      have hAe : ∀ᵐ ξ : ℝ, ξ ≠ a := by
        rw [ae_iff]
        simp only [not_not]
        exact measure_singleton a
      filter_upwards [hAe] with ξ hξNe hξDiff
      have hNotIn : ξ ∉ Icc a b := fun hIn => by
        rcases eq_or_lt_of_le hIn.1 with rfl | hLt
        · exact hξNe rfl
        · exact hξDiff.2 ⟨hLt, hIn.2⟩
      rw [hOut ξ hNotIn, Complex.ofReal_zero, zero_mul]
    have habLe : a ≤ b := by
      have h0 := hzMem 0 (Nat.zero_le _); rw [hz0] at h0; exact h0.2
    rw [hIntEq, hSupportEq, ← intervalIntegral.integral_of_le habLe]
    -- Use `sum_integral_adjacent_intervals`!
    have hIntCell (k : ℕ) (hk : k < m + 1) :
        IntervalIntegrable (fun ξ : ℝ => (ρ₀ ξ : ℂ) * f ξ) volume (z k) (z (k + 1)) := by
      have hC : ContinuousOn (fun ξ : ℝ => (ρ₀ ξ : ℂ) * f ξ) (Icc (z k) (z (k + 1))) :=
        (Complex.continuous_ofReal.comp_continuousOn (hCont.mono (hCellSub ⟨k, hk⟩))).mul
          (hf.mono (hCellSub ⟨k, hk⟩))
      exact hC.intervalIntegrable_of_Icc (by linarith [(hzWidth k hk).1])
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals (a := z)
      (f := fun ξ : ℝ => (ρ₀ ξ : ℂ) * f ξ) (μ := volume) (n := m + 1) hIntCell
    rw [hz0, hzN] at hAdj
    rw [← hAdj, Fin.sum_univ_eq_sum_range (fun k => ∫ ξ in z k..z (k + 1), (ρ₀ ξ : ℂ) * f ξ)]
  -- General cell difference helper for `f_k(ξ) = ((ξ : ℂ) - w)⁻¹ ^ k` (`k = 1, 2`):
  have hBoundOfKernel (k : ℕ) (hk : 1 ≤ k) (C_cell : ℝ) (hCnn : 0 ≤ C_cell)
      (hPt : ∀ (i : Fin (m + 1)) (ξ : ℝ), ξ ∈ Icc (z i.val) (z (i.val + 1)) →
        ‖((x i : ℂ) - w)⁻¹ ^ k - ((ξ : ℂ) - w)⁻¹ ^ k‖ ≤ C_cell * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹) :
      ‖(∫ ξ : ℝ, ((ξ : ℂ) - w)⁻¹ ^ k ∂μ_N) - (∫ ξ : ℝ, ((ξ : ℂ) - w)⁻¹ ^ k ∂μ₀)‖ ≤
        C_cell * (3 / 2 * ρs) * (2 * Real.pi / η) := by
    let fk (ξ : ℝ) : ℂ := ((ξ : ℂ) - w)⁻¹ ^ k
    have hEmp : (∫ ξ : ℝ, fk ξ ∂μ_N) = ∑ i : Fin (m + 1), ∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * fk (x i) := by
      have hMap : (∫ ξ : ℝ, fk ξ ∂μ_N) = (∑ i : Fin (m + 1), fk (x i)) / (N : ℂ) := by
        change (∫ ξ : ℝ, fk ξ ∂(dysonEmpiricalLaw x : Measure ℝ)) = _
        rw [integral_dysonEmpiricalLaw_smul x (hKernelCont k).measurable.aestronglyMeasurable]
        simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one, div_eq_inv_mul, N, Nat.cast_add, Nat.cast_one, fk]
      rw [hMap, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hIntR : IntervalIntegrable ρ₀ volume (z i.val) (z (i.val + 1)) :=
        hIntSub _ _ (hzMem i.val i.isLt.le) (hzMem (i.val + 1) i.isLt)
      rw [intervalIntegral.integral_mul_const]
      have hOfR : (∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ)) = ((∫ ξ in z i.val..z (i.val + 1), ρ₀ ξ : ℝ) : ℂ) := by
        change (∫ ξ in z i.val..z (i.val + 1), Complex.ofRealCLM (ρ₀ ξ)) =
          Complex.ofRealCLM (∫ ξ in z i.val..z (i.val + 1), ρ₀ ξ)
        exact Complex.ofRealCLM.intervalIntegral_comp_comm hIntR
      rw [hOfR, hzInt i.val i.isLt]
      push_cast [N]; rfl
    have hCont0 := hSumCells fk (hKernelCont k).continuousOn
    rw [hEmp, hCont0, ← Finset.sum_sub_distrib]
    have hCellInt (i : Fin (m + 1)) :
        ‖(∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * fk (x i)) -
         (∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * fk ξ)‖ ≤
          ∫ ξ in z i.val..z (i.val + 1), C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
      have hle : z i.val ≤ z (i.val + 1) := by linarith [(hzWidth i.val i.isLt).1]
      have hI1 : IntervalIntegrable (fun ξ : ℝ => (ρ₀ ξ : ℂ) * fk (x i)) volume (z i.val) (z (i.val + 1)) :=
        ((Complex.continuous_ofReal.comp_continuousOn (hCont.mono (hCellSub i))).mul
          continuousOn_const).intervalIntegrable_of_Icc hle
      have hI2 : IntervalIntegrable (fun ξ : ℝ => (ρ₀ ξ : ℂ) * fk ξ) volume (z i.val) (z (i.val + 1)) :=
        ((Complex.continuous_ofReal.comp_continuousOn (hCont.mono (hCellSub i))).mul
          (hKernelCont k).continuousOn).intervalIntegrable_of_Icc hle
      rw [← intervalIntegral.integral_sub hI1 hI2]
      have hContRHS : Continuous (fun ξ : ℝ => C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹) :=
        continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).inv₀
          fun ξ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hwPos)).ne')
      refine intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ fun ξ hξ => ?_)
        (hContRHS.intervalIntegrable _ _)
      have hξIcc : ξ ∈ Icc (z i.val) (z (i.val + 1)) := Ioc_subset_Icc_self hξ
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρNN ξ)]
      have hρHi := (hBds ξ (hCellSub i hξIcc)).2
      calc ρ₀ ξ * ‖fk (x i) - fk ξ‖
          ≤ (3 / 2 * ρs) * (C_cell * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹) :=
            mul_le_mul hρHi (hPt i ξ hξIcc) (norm_nonneg _) (by positivity)
        _ = C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := by ring
    have hContKer : Continuous (fun ξ : ℝ => C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹) :=
      continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).inv₀
        fun ξ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hwPos)).ne')
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals (a := z)
      (f := fun ξ : ℝ => C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹) (μ := volume) (n := m + 1)
      fun k _ => hContKer.intervalIntegrable _ _
    rw [hz0, hzN] at hAdj
    have habLe : a ≤ b := by
      have h0 := hzMem 0 (Nat.zero_le _); rw [hz0] at h0; exact h0.2
    calc ‖∑ i : Fin (m + 1), ((∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * fk (x i)) -
            (∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * fk ξ))‖
        ≤ ∑ i : Fin (m + 1), ‖(∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * fk (x i)) -
            (∫ ξ in z i.val..z (i.val + 1), (ρ₀ ξ : ℂ) * fk ξ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (m + 1), ∫ ξ in z i.val..z (i.val + 1),
            C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := Finset.sum_le_sum fun i _ => hCellInt i
      _ = ∫ ξ in a..b, C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
            rw [Fin.sum_univ_eq_sum_range (fun k => ∫ ξ in z k..z (k + 1),
              C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹), hAdj]
      _ ≤ ∫ ξ : ℝ, C_cell * (3 / 2 * ρs) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
            rw [intervalIntegral.integral_of_le habLe]
            exact setIntegral_le_integral ((integrable_cauchy_kernel hwPos).const_mul _)
              (ae_of_all _ fun ξ => by positivity)
      _ = C_cell * (3 / 2 * ρs) * (Real.pi / w.im) := by
            rw [integral_const_mul, lintegral_cauchy_kernel_eq hwPos]
      _ ≤ C_cell * (3 / 2 * ρs) * (2 * Real.pi / η) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [show 2 * Real.pi / η = Real.pi / (η / 2) by field_simp [hη.ne']]
            exact div_le_div_of_nonneg_left Real.pi_pos.le (half_pos hη) hwIm
  -- Part 1: `k = 1` (`stieltjesTransform`): `C_cell = 2 * h_max`!
  have hK1 : ‖stieltjesTransform μ_N w - stieltjesTransform μ₀ w‖ ≤ 12 * Real.pi / (η * N) := by
    have hEq1 : ∀ μ : Measure ℝ, stieltjesTransform μ w = ∫ ξ : ℝ, ((ξ : ℂ) - w)⁻¹ ^ 1 ∂μ := fun μ => by
      simp only [stieltjesTransform, stieltjesPowerIntegral, stieltjesPowerIntegrand]
    rw [hEq1 μ_N, hEq1 μ₀]
    refine (hBoundOfKernel 1 le_rfl (2 * h_max) (by positivity) fun i ξ hξ => ?_).trans_eq ?_
    · obtain ⟨hDist, hLow, _⟩ := hCellNorm i ξ hξ
      have hNe1 : (x i : ℂ) - w ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hNe2 : (ξ : ℂ) - w ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      rw [pow_one, pow_one, inv_sub_inv hNe1 hNe2, norm_div, norm_mul]
      have hNum : ‖((ξ : ℂ) - w) - ((x i : ℂ) - w)‖ ≤ h_max := by
        rw [show ((ξ : ℂ) - w) - ((x i : ℂ) - w) = ((ξ - x i : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact hDist
      have hSq : ‖(ξ : ℂ) - w‖ ^ 2 = (ξ - w.re) ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
        ring
      have hDen : (1 / 2 : ℝ) * ((ξ - w.re) ^ 2 + w.im ^ 2) ≤ ‖(x i : ℂ) - w‖ * ‖(ξ : ℂ) - w‖ := by
        rw [← hSq, sq]
        calc (1 / 2 : ℝ) * (‖(ξ : ℂ) - w‖ * ‖(ξ : ℂ) - w‖)
            = ((1 / 2 : ℝ) * ‖(ξ : ℂ) - w‖) * ‖(ξ : ℂ) - w‖ := by ring
          _ ≤ ‖(x i : ℂ) - w‖ * ‖(ξ : ℂ) - w‖ := mul_le_mul_of_nonneg_right hLow (norm_nonneg _)
      calc ‖((ξ : ℂ) - w) - ((x i : ℂ) - w)‖ / (‖(x i : ℂ) - w‖ * ‖(ξ : ℂ) - w‖)
          ≤ h_max / ((1 / 2 : ℝ) * ((ξ - w.re) ^ 2 + w.im ^ 2)) :=
            div_le_div₀ hhMaxNN hNum (by positivity) hDen
        _ = 2 * h_max * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
            field_simp [(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hwPos)).ne']
    · dsimp only [h_max]; field_simp [hρs.ne', hη.ne', hNPos.ne']; ring
  -- Part 2: `k = 2` (`deriv (stieltjesTransform μ) w = ∫ ((ξ : ℂ) - w)⁻¹ ^ 2 ∂μ`): `C_cell = 20 * h_max / η`!
  have hK2 : ‖deriv (stieltjesTransform μ_N) w - deriv (stieltjesTransform μ₀) w‖ ≤
      120 * Real.pi / (η ^ 2 * N) := by
    haveI : IsFiniteMeasure μ₀ := by
      refine ⟨?_⟩
      dsimp only [μ₀]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hLe : ∀ ξ : ℝ, ENNReal.ofReal (ρ₀ ξ) ≤ (Icc a b).indicator (fun _ => ENNReal.ofReal (3 / 2 * ρs)) ξ := by
        intro ξ
        by_cases hIn : ξ ∈ Icc a b
        · rw [Set.indicator_of_mem hIn]; exact ENNReal.ofReal_le_ofReal (hBds ξ hIn).2
        · rw [Set.indicator_of_notMem hIn, hOut ξ hIn, ENNReal.ofReal_zero]
      refine (lintegral_mono hLe).trans_lt ?_
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hDerivEq (μ : Measure ℝ) [IsFiniteMeasure μ] :
        deriv (stieltjesTransform μ) w = ∫ ξ : ℝ, ((ξ : ℂ) - w)⁻¹ ^ 2 ∂μ := by
      have hD := hasDerivAt_stieltjesPowerIntegral μ 0 hwPos
      change HasDerivAt (stieltjesTransform μ) _ w at hD
      rw [hD.deriv]
      simp only [zero_add, Nat.cast_one, one_mul, stieltjesPowerIntegral, stieltjesPowerIntegrand]
    rw [hDerivEq μ_N, hDerivEq μ₀]
    refine (hBoundOfKernel 2 (by omega) (20 * h_max / η) (by positivity) fun i ξ hξ => ?_).trans_eq ?_
    · obtain ⟨hDist, hLow, hHigh⟩ := hCellNorm i ξ hξ
      have hNe1 : (x i : ℂ) - w ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hNe2 : (ξ : ℂ) - w ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hAlg : ((x i : ℂ) - w)⁻¹ ^ 2 - ((ξ : ℂ) - w)⁻¹ ^ 2 =
          (((ξ : ℂ) - (x i : ℂ)) * (((ξ : ℂ) - w) + ((x i : ℂ) - w))) /
            (((x i : ℂ) - w) ^ 2 * ((ξ : ℂ) - w) ^ 2) := by
        field_simp [hNe1, hNe2]; ring
      rw [hAlg, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
      have hNum1 : ‖(ξ : ℂ) - (x i : ℂ)‖ ≤ h_max := by
        rw [show (ξ : ℂ) - (x i : ℂ) = ((ξ - x i : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact hDist
      have hNum2 : ‖((ξ : ℂ) - w) + ((x i : ℂ) - w)‖ ≤ (5 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ := by
        calc _ ≤ ‖(ξ : ℂ) - w‖ + ‖(x i : ℂ) - w‖ := norm_add_le _ _
          _ ≤ ‖(ξ : ℂ) - w‖ + (3 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ := add_le_add_right hHigh _
          _ = (5 / 2 : ℝ) * ‖(ξ : ℂ) - w‖ := by ring
      have hSq : ‖(ξ : ℂ) - w‖ ^ 2 = (ξ - w.re) ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
        ring
      have hNξPos : 0 < ‖(ξ : ℂ) - w‖ := lt_of_lt_of_le (half_pos hη) (hNormLower ξ)
      have hDen : (1 / 4 : ℝ) * ‖(ξ : ℂ) - w‖ ^ 4 ≤ ‖(x i : ℂ) - w‖ ^ 2 * ‖(ξ : ℂ) - w‖ ^ 2 := by
        have hSqLow : ((1 / 2 : ℝ) * ‖(ξ : ℂ) - w‖) ^ 2 ≤ ‖(x i : ℂ) - w‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hLow 2
        calc (1 / 4 : ℝ) * ‖(ξ : ℂ) - w‖ ^ 4
            = ((1 / 2 : ℝ) * ‖(ξ : ℂ) - w‖) ^ 2 * ‖(ξ : ℂ) - w‖ ^ 2 := by ring
          _ ≤ ‖(x i : ℂ) - w‖ ^ 2 * ‖(ξ : ℂ) - w‖ ^ 2 := mul_le_mul_of_nonneg_right hSqLow (sq_nonneg _)
      calc ‖(ξ : ℂ) - (x i : ℂ)‖ * ‖((ξ : ℂ) - w) + ((x i : ℂ) - w)‖ /
            (‖(x i : ℂ) - w‖ ^ 2 * ‖(ξ : ℂ) - w‖ ^ 2)
          ≤ (h_max * ((5 / 2 : ℝ) * ‖(ξ : ℂ) - w‖)) / ((1 / 4 : ℝ) * ‖(ξ : ℂ) - w‖ ^ 4) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hNum1 hNum2 (norm_nonneg _) hhMaxNN) (by positivity) hDen
        _ = (10 * h_max / ‖(ξ : ℂ) - w‖) * (‖(ξ : ℂ) - w‖ ^ 2)⁻¹ := by
            field_simp [hNξPos.ne']; ring
        _ ≤ (10 * h_max / (η / 2)) * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
            rw [hSq]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (half_pos hη) (hNormLower ξ)) (by positivity)
        _ = 20 * h_max / η * ((ξ - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
            field_simp [hη.ne']; ring
    · dsimp only [h_max]; field_simp [hρs.ne', hη.ne', hNPos.ne']; ring
  exact ⟨hK1, hK2⟩

/-! ### Part 4: Main Discretization Theorem (`O(1 / N)` Quantile Comparison) -/

set_option maxHeartbeats 2400000 in
/-- **Main Export of `StieltjesQuantileDiscretization.lean`:**
For any parameters `B ≥ 2` and `(c₀, r_t, r_y, C_S)` from `exists_subordinated_inverseHeight_matching_cauchyJet`,
there exist universal constants `r_t_d, r_y_d, C_disc, C_N > 0` (depending ONLY on `B, c₀, r_t, r_y, C_S`)
such that for ANY `L ≥ B⁻¹`, basepoint `x_star`, density `ρ₀` on `[a_box, b_box]`, subordinated
inverse-height solution `S`, and particle count `N = m + 1 ≥ C_N * L`, the equal-mass cell-midpoint
configuration `x_dbm : closedChamber (m + 1)` satisfies:
1. `|x_dbm.val i - x_star| ≤ 2 * B` for all `i : Fin (m + 1)`.
2. Global `3 * B` density cap on `semicircleConvolutionDensity μ_N hμ_N hτ` for all `τ ≥ τs / 2`.
3. Exact discrete quantiles `Γ_N τ j` for all `τ ≥ τs / 2` and `j < m + 1` with uniform separation
   `1 / (3 * B * (m + 1))`.
4. Margin bounds `4 * r_y_d * L⁻¹ ≤ y_star_N` and `4 * r_y_d * L⁻¹ ≤ 1 - y_star_N`.
5. Uniform `O(1 / N)` quantile approximation:
   `|Γ_N τ j - S (τ, y_star + (((j : ℝ) + 1 / 2) / (m + 1 : ℝ) - y_star_N))| ≤ C_disc / (m + 1 : ℝ)`
   for all `τ ∈ Icc (τs - r_t_d * L⁻¹) (τs + r_t_d * L⁻¹)` and all `j < m + 1` with
   `|((j : ℝ) + 1 / 2) / (m + 1 : ℝ) - y_star_N| ≤ r_y_d * L⁻¹`. -/
theorem exists_discrete_dyson_approximating_subordinated_PDE
    {B c₀ r_t r_y C_S : ℝ} (hB : 2 ≤ B) (hc₀ : 0 < c₀) (hc₀Le : c₀ ≤ 1 / (8 * B))
    (hrt : 0 < r_t) (hrtLe : r_t ≤ c₀ / 2) (hry : 0 < r_y) (hCS : 0 < C_S) :
    ∃ (r_t_d r_y_d C_disc C_N : ℝ),
      0 < r_t_d ∧ r_t_d ≤ r_t / 4 ∧ 0 < r_y_d ∧ r_y_d ≤ r_y / 4 ∧ 0 < C_disc ∧ 0 < C_N ∧
      ∀ {L x_star ρs us : ℝ} (hL : B⁻¹ ≤ L) (hρLo : B⁻¹ ≤ ρs) (hρHi : ρs ≤ B) (hu : |us| ≤ B)
        {ρ₀ : ℝ → ℝ} {a_box b_box : ℝ} {S : ℝ × ℝ → ℝ}
        (haLt : a_box < x_star + (c₀ * L⁻¹) * us)
        (hLtB : x_star + (c₀ * L⁻¹) * us < b_box)
        (hBoxLen : b_box - a_box = ρs⁻¹)
        (hρCont : ContinuousOn ρ₀ (Icc a_box b_box))
        (hρMeas : Measurable ρ₀)
        (hρBds : ∀ ξ ∈ Icc a_box b_box, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs)
        (hρOut : ∀ ξ, ξ ∉ Icc a_box b_box → ρ₀ ξ = 0)
        (hρInt1 : ∫ ξ : ℝ, ρ₀ ξ = 1),
        let τs := c₀ * L⁻¹
        let η := Real.pi * τs * ρs
        let x_c := x_star + τs * us
        let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
        let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
        ∀ [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≠ 0) (hτsPos : 0 < τs),
          stieltjesTransform μ₀ ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I →
          (∀ w ∈ Metric.ball ws (η / 2), 0 < w.im ∧ τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4) →
          let y_star : ℝ := (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos).real (Ioi x_star)
          let Ω_S : Set (ℝ × ℝ) :=
            Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)
          S (τs, y_star) = x_star →
          ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S →
          (∀ p ∈ Ω_S, ∀ (hp1 : 0 < p.1),
            (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2) →
          (∀ (Δt Δy : ℝ), |Δt| ≤ (r_t / 4) * L⁻¹ → |Δy| ≤ (r_y / 4) * L⁻¹ →
            ∀ u ∈ Icc (0 : ℝ) 1,
              |iteratedDeriv 1 (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) u| ≤
                C_S * L⁻¹ * (L * max |Δt| |Δy|)) →
          ∀ (m : ℕ), C_N * L ≤ ((m + 1 : ℕ) : ℝ) →
            ∃ (x_dbm : closedChamber (m + 1)) (Γ_N : ℝ → ℕ → ℝ),
              (∀ i : Fin (m + 1), |x_dbm.val i - x_star| ≤ 2 * B) ∧
              (let μ_N : Measure ℝ := dysonEmpiricalLaw x_dbm.val
               let hμ_N := dysonEmpiricalLaw_ne_zero x_dbm.val
               let y_star_N : ℝ := (semicircleFreeConvolutionMeasure μ_N hμ_N hτsPos).real (Ioi x_star)
               (∀ {τ : ℝ}, τs / 2 ≤ τ → ∀ (hτ : 0 < τ) (ξ : ℝ),
                 semicircleConvolutionDensity μ_N hμ_N hτ ξ ≤ 3 * B) ∧
               (∀ {τ : ℝ}, τs / 2 ≤ τ → ∀ (hτ : 0 < τ),
                 (∀ j < m + 1, (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi (Γ_N τ j)) =
                   ((j : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ)) ∧
                 (∀ i j : ℕ, i < j → j < m + 1 →
                   Γ_N τ j + 1 / (3 * B * ((m + 1 : ℕ) : ℝ)) ≤ Γ_N τ i)) ∧
               4 * r_y_d * L⁻¹ ≤ y_star_N ∧
               4 * r_y_d * L⁻¹ ≤ 1 - y_star_N ∧
               (∀ {τ : ℝ}, τ ∈ Icc (τs - r_t_d * L⁻¹) (τs + r_t_d * L⁻¹) →
                 ∀ j < m + 1, |((j : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ) - y_star_N| ≤ r_y_d * L⁻¹ →
                   |Γ_N τ j - S (τ, y_star + (((j : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ) - y_star_N))| ≤
                     C_disc / ((m + 1 : ℕ) : ℝ))) := by
  have hBPos : 0 < B := by linarith
  -- Choose `L`-independent local radii and constants depending ONLY on `(B, c₀, r_t, r_y, C_S)`!
  let η_lo : ℝ := Real.pi * c₀ * B⁻¹
  have hηLoPos : 0 < η_lo := by dsimp only [η_lo]; positivity
  let r_x' : ℝ := min (η_lo / 16) (c₀ / (4 * B))
  have hrx'Pos : 0 < r_x' := lt_min (by positivity) (by positivity)
  let r_t' : ℝ := min (c₀ / 4) (η_lo / (32 * (1 + Real.pi) * B))
  have hrt'Pos : 0 < r_t' := lt_min (by positivity) (by positivity)
  let r_t_d : ℝ := min (r_t / 4) (min r_t' (r_x' / (2 * C_S)))
  have hrtdPos : 0 < r_t_d := lt_min (by positivity) (lt_min hrt'Pos (by positivity))
  let r_y_d : ℝ := min (r_y / 4) (min (r_x' / (2 * C_S)) (r_x' / (16 * B)))
  have hrydPos : 0 < r_y_d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let C_H : ℝ := 18 * B * r_x' / (Real.pi * c₀) + 216 * B ^ 2 * r_t' / c₀
  have hCHPos : 0 < C_H := by dsimp only [C_H]; positivity
  let C_disc : ℝ := 4 * B * C_H
  have hCdiscPos : 0 < C_disc := by dsimp only [C_disc]; positivity
  let C_N : ℝ := max (max (1000 * B ^ 2 / c₀) (200 * B ^ 2 / (Real.pi * c₀)))
    (max (8 * B * C_H / r_x') (400 * B / c₀))
  have hCNPos : 0 < C_N := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1000 * B ^ 2 / c₀)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨r_t_d, r_y_d, C_disc, C_N, hrtdPos, min_le_left _ _, hrydPos, min_le_left _ _,
    hCdiscPos, hCNPos, ?_⟩
  intro L x_star ρs us hL hρLo hρHi hu ρ₀ a_box b_box S haLt hLtB hBoxLen hρCont hρMeas hρBds hρOut hρInt1
  intro τs η x_c ws μ₀ hProb hμ₀ hτsPos hm0Ws hBall0 y_star Ω_S hS0 hSCD hSTail hSRay1 m hNGe
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hL
  have hρsPos : 0 < ρs := lt_of_lt_of_le (inv_pos.mpr hBPos) hρLo
  have hηPos : 0 < η := by dsimp only [η]; positivity
  have hηGe : η_lo * L⁻¹ ≤ η := by
    dsimp only [η, η_lo, τs]
    have : Real.pi * c₀ * B⁻¹ * L⁻¹ ≤ Real.pi * (c₀ * L⁻¹) * ρs := by
      have h1 : B⁻¹ ≤ ρs := hρLo
      nlinarith [mul_pos (mul_pos Real.pi_pos hc₀) (inv_pos.mpr hLPos)]
    exact this
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hNPos : 0 < N := by dsimp only [N]; positivity
  -- Key lower bounds on `N` from `C_N * L ≤ N`:
  have hN1 : 1000 * B ^ 2 * L / c₀ ≤ N := by
    have h1 : 1000 * B ^ 2 / c₀ ≤ C_N := (le_max_left _ _).trans (le_max_left _ _)
    calc 1000 * B ^ 2 * L / c₀ = (1000 * B ^ 2 / c₀) * L := by ring
      _ ≤ C_N * L := mul_le_mul_of_nonneg_right h1 hLPos.le
      _ ≤ N := hNGe
  have hN2 : 200 * B ^ 2 * L / (Real.pi * c₀) ≤ N := by
    have h1 : 200 * B ^ 2 / (Real.pi * c₀) ≤ C_N := (le_max_right _ _).trans (le_max_left _ _)
    calc 200 * B ^ 2 * L / (Real.pi * c₀) = (200 * B ^ 2 / (Real.pi * c₀)) * L := by ring
      _ ≤ C_N * L := mul_le_mul_of_nonneg_right h1 hLPos.le
      _ ≤ N := hNGe
  have hN3 : 8 * B * C_H * L / r_x' ≤ N := by
    have h1 : 8 * B * C_H / r_x' ≤ C_N := (le_max_left _ _).trans (le_max_right _ _)
    calc 8 * B * C_H * L / r_x' = (8 * B * C_H / r_x') * L := by ring
      _ ≤ C_N * L := mul_le_mul_of_nonneg_right h1 hLPos.le
      _ ≤ N := hNGe
  have hN5 : 400 * B * L / c₀ ≤ N := by
    have h1 : 400 * B / c₀ ≤ C_N := (le_max_right _ _).trans (le_max_right _ _)
    calc 400 * B * L / c₀ = (400 * B / c₀) * L := by ring
      _ ≤ C_N * L := mul_le_mul_of_nonneg_right h1 hLPos.le
      _ ≤ N := hNGe
  have hN4 : L / c₀ ≤ N := by
    have h1 : 1000 * B ^ 2 / c₀ ≥ 1 / c₀ := by
      refine div_le_div_of_nonneg_right ?_ hc₀.le; nlinarith [hB]
    have h2 : L / c₀ ≤ 1000 * B ^ 2 * L / c₀ := by
      rw [show 1000 * B ^ 2 * L / c₀ = (1000 * B ^ 2 / c₀) * L by ring,
          show L / c₀ = (1 / c₀) * L by ring]
      exact mul_le_mul_of_nonneg_right h1 hLPos.le
    exact h2.trans hN1
  -- Step 1: Equal-mass partition on `[a_box, b_box]`!
  have hab : a_box < b_box := haLt.trans hLtB
  have hIntBox : ∫ ξ in a_box..b_box, ρ₀ ξ = 1 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc, ← hρInt1]
    refine integral_congr_ae ?_
    have hAe : ∀ᵐ ξ : ℝ, ξ ≠ a_box := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton a_box
    filter_upwards [hAe] with ξ hξNe
    by_cases hIn : ξ ∈ Ioc a_box b_box
    · exact Set.indicator_of_mem hIn ρ₀
    · rw [Set.indicator_of_notMem hIn]
      symm
      refine hρOut ξ fun hIcc => hIn ?_
      rcases eq_or_lt_of_le hIcc.1 with rfl | hLt
      · exact (hξNe rfl).elim
      · exact ⟨hLt, hIcc.2⟩
  obtain ⟨z, x_dbm, hz0, hzN, hzMem, hzStepInt, hzWidth, _, hxCell, hxBox, hxStrict, hxGap⟩ :=
    exists_equalMass_partition hρsPos hab hρCont hρBds hIntBox m
  have hxNear : ∀ i : Fin (m + 1), |x_dbm.val i - x_star| ≤ 2 * B := fun i => by
    have hIn := hxBox i
    have hXc : |x_dbm.val i - x_c| ≤ ρs⁻¹ := by
      rw [abs_le]
      exact ⟨by linarith [hIn.1, hLtB, hBoxLen], by linarith [hIn.2, haLt, hBoxLen]⟩
    have hρInv : ρs⁻¹ ≤ B := by
      simpa only [inv_inv] using (inv_le_inv₀ hρsPos (inv_pos.mpr hBPos)).mpr hρLo
    have hτsLe : τs ≤ 1 / 8 := by
      dsimp only [τs]
      have hLInv : L⁻¹ ≤ B := by
        simpa only [inv_inv] using (inv_le_inv₀ hLPos (inv_pos.mpr hBPos)).mpr hL
      calc c₀ * L⁻¹ ≤ (1 / (8 * B)) * B := mul_le_mul hc₀Le hLInv (inv_nonneg.mpr hLPos.le) (by positivity)
        _ = 1 / 8 := by field_simp [hBPos.ne']
    have hShift : |x_c - x_star| ≤ B / 8 := by
      dsimp only [x_c]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hτsPos]
      nlinarith [hτsLe, hu]
    calc |x_dbm.val i - x_star| ≤ |x_dbm.val i - x_c| + |x_c - x_star| := abs_sub_le _ _ _
      _ ≤ B + B / 8 := add_le_add (hXc.trans hρInv) hShift
      _ ≤ 2 * B := by linarith
  -- Step 2: Global `3 * B` density cap and exact discrete quantiles `Γ_N`!
  let μ_N : Measure ℝ := dysonEmpiricalLaw x_dbm.val
  have hμ_N : μ_N ≠ 0 := dysonEmpiricalLaw_ne_zero x_dbm.val
  have hDensCap : ∀ {τ : ℝ}, τs / 2 ≤ τ → ∀ (hτ : 0 < τ) (ξ : ℝ),
      semicircleConvolutionDensity μ_N hμ_N hτ ξ ≤ 3 * B := fun hτLo _ ξ =>
    empirical_semicircleDensity_le hB hρsPos hρHi hc₀ hLPos hτLo hN4 hxStrict hxGap ξ
  have hSuppN : ∀ᵐ ξ : ℝ ∂μ_N, |ξ| ≤ max |a_box| |b_box| := by
    rw [ae_iff]
    have hSub : {ξ : ℝ | ¬ |ξ| ≤ max |a_box| |b_box|} ⊆ (Icc a_box b_box)ᶜ := fun ξ hξ hIn => by
      apply hξ; rw [abs_le]
      exact ⟨by linarith [hIn.1, neg_abs_le a_box, le_max_left |a_box| |b_box|],
             by linarith [hIn.2, le_abs_self b_box, le_max_right |a_box| |b_box|]⟩
    refine measure_mono_null hSub ?_
    have hReal0 : μ_N.real (Icc a_box b_box)ᶜ = 0 := by
      rw [dysonEmpiricalLaw_real x_dbm.val measurableSet_Icc.compl]
      have hCard : (Finset.univ.filter (fun i : Fin (m + 1) => x_dbm.val i ∈ (Icc a_box b_box)ᶜ)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hNot; exact hNot (hxBox i)
      convert_to ((0 : ℕ) : ℝ) / ((m : ℝ) + 1) = 0
      · congr 2
        convert hCard
      · simp
    exact (ENNReal.toReal_eq_zero_iff _).mp hReal0 |>.resolve_right (measure_ne_top _ _)
  have hSupp0 : ∀ᵐ ξ : ℝ ∂μ₀, |ξ| ≤ max |a_box| |b_box| := by
    rw [ae_iff]
    have hSub : {ξ : ℝ | ¬ |ξ| ≤ max |a_box| |b_box|} ⊆ (Icc a_box b_box)ᶜ := fun ξ hξ hIn => by
      apply hξ; rw [abs_le]
      exact ⟨by linarith [hIn.1, neg_abs_le a_box, le_max_left |a_box| |b_box|],
             by linarith [hIn.2, le_abs_self b_box, le_max_right |a_box| |b_box|]⟩
    refine measure_mono_null hSub ?_
    dsimp only [μ₀]
    rw [withDensity_apply _ measurableSet_Icc.compl,
      setLIntegral_eq_zero_iff measurableSet_Icc.compl hρMeas.ennreal_ofReal]
    exact ae_of_all _ fun ξ hξ => by rw [hρOut ξ hξ, ENNReal.ofReal_zero]
  have hQuantEx (τ : ℝ) (hτLo : τs / 2 ≤ τ) :
      ∃ Γ : ℕ → ℝ,
        (∀ j < m + 1, (semicircleFreeConvolutionMeasure μ_N hμ_N (lt_of_lt_of_le (by positivity) hτLo)).real
          (Ioi (Γ j)) = ((j : ℝ) + 1 / 2) / N) ∧
        (∀ i j : ℕ, i < j → j < m + 1 → Γ j + 1 / (3 * B * N) ≤ Γ i) :=
    exists_exact_quantiles_of_density_le μ_N hμ_N (lt_of_lt_of_le (by positivity) hτLo) hSuppN
      (by positivity) (hDensCap hτLo _) (m + 1) (Nat.succ_pos m)
  let Γ_N (τ : ℝ) (j : ℕ) : ℝ :=
    if hτLo : τs / 2 ≤ τ then (hQuantEx τ hτLo).choose j else 0
  have hΓSpec {τ : ℝ} (hτLo : τs / 2 ≤ τ) (hτ : 0 < τ) :
      (∀ j < m + 1, (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi (Γ_N τ j)) =
        ((j : ℝ) + 1 / 2) / N) ∧
      (∀ i j : ℕ, i < j → j < m + 1 → Γ_N τ j + 1 / (3 * B * N) ≤ Γ_N τ i) := by
    have h1 := (hQuantEx τ hτLo).choose_spec
    exact ⟨fun j hj => by simp only [Γ_N, dif_pos hτLo]; exact h1.1 j hj,
           fun i j hij hjN => by simp only [Γ_N, dif_pos hτLo]; exact h1.2 i j hij hjN⟩
  -- Step 3: Cell-integral Stieltjes error on `Metric.ball ws (η / 2)`!
  have hhSmall : 2 / (ρs * N) ≤ η / 4 := by
    have h1 : 8 * B ^ 2 * L / (Real.pi * c₀) ≤ N := by
      calc 8 * B ^ 2 * L / (Real.pi * c₀) ≤ 200 * B ^ 2 * L / (Real.pi * c₀) :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg B, hLPos]) (by positivity)
        _ ≤ N := hN2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 8 * L ≤ Real.pi * c₀ * ρs ^ 2 * N := by
      have hρSq : (B ^ 2)⁻¹ ≤ ρs ^ 2 := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hρLo 2
      have hMul := (div_le_iff₀ (by positivity)).mp h1
      calc 8 * L = (8 * B ^ 2 * L) * (B ^ 2)⁻¹ := by field_simp [hBPos.ne']
        _ ≤ (N * (Real.pi * c₀)) * ρs ^ 2 := mul_le_mul hMul hρSq (by positivity) (by positivity)
        _ = Real.pi * c₀ * ρs ^ 2 * N := by ring
    dsimp only [η, τs]
    have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hLPos.le)
    rw [show 8 * L * L⁻¹ = 8 by field_simp [hLPos.ne']] at h3
    linarith
  have hCellErr (w : ℂ) (hw : w ∈ Metric.ball ws (η / 2)) :
      ‖stieltjesTransform μ_N w - stieltjesTransform μ₀ w‖ ≤ 12 * Real.pi / (η * N) ∧
      ‖deriv (stieltjesTransform μ_N) w - deriv (stieltjesTransform μ₀) w‖ ≤ 120 * Real.pi / (η ^ 2 * N) := by
    have hwIm : η / 2 ≤ w.im := by
      have h1 := (Complex.abs_im_le_norm (w - ws)).trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hw)
      have hWsIm : ws.im = η := by simp [ws]
      rw [Complex.sub_im, hWsIm] at h1
      linarith [(abs_lt.mp h1).1]
    exact stieltjes_cell_error_bounds hρsPos hηPos hρCont hρMeas hρBds hρOut hz0 hzN hzMem hzStepInt
      (fun k hk => ⟨by linarith [(hzWidth k hk).1, show (0 : ℝ) < 2 / (3 * ρs * N) by positivity],
                    (hzWidth k hk).2⟩) hxCell hhSmall hwIm
  -- Step 4: Local subordination comparison `w_N ≈ w_0` and `m_N(w_N) ≈ m₀(w_0)` on `Ω_loc`!
  let Ω_loc : Set (ℝ × ℝ) := Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹) ×ˢ Icc (x_star - r_x' * L⁻¹) (x_star + r_x' * L⁻¹)
  have hτLocPos (τ : ℝ) (hτ : τ ∈ Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹)) :
      (3 / 4) * τs ≤ τ ∧ τ ≤ (5 / 4) * τs := by
    have hr1 : r_t' ≤ c₀ / 4 := min_le_left _ _
    have hStep : r_t' * L⁻¹ ≤ τs / 4 := by
      dsimp only [τs]; calc r_t' * L⁻¹ ≤ (c₀ / 4) * L⁻¹ := mul_le_mul_of_nonneg_right hr1 (inv_nonneg.mpr hLPos.le)
        _ = c₀ * L⁻¹ / 4 := by ring
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hSubComp (τ x : ℝ) (hp : (τ, x) ∈ Ω_loc) :
      let hτ : 0 < τ := lt_of_lt_of_le (by positivity) (hτLocPos τ hp.1).1
      let w0 := stieltjesSubordination μ₀ hμ₀ hτ (x : ℂ)
      let wN := stieltjesSubordination μ_N hμ_N hτ (x : ℂ)
      w0 ∈ Metric.ball ws (η / 2) ∧ wN ∈ Metric.ball ws (η / 2) ∧
      ‖wN - w0‖ ≤ 24 * B / N ∧
      ‖semicircleSubordinationTransform μ_N hμ_N hτ (x : ℂ) -
       semicircleSubordinationTransform μ₀ hμ₀ hτ (x : ℂ)‖ ≤ 18 * B * L / (c₀ * N) ∧
      ‖semicircleSubordinationTransform μ₀ hμ₀ hτ (x : ℂ)‖ ≤ 5 * B ∧
      7 / 8 * ρs ≤ semicircleConvolutionDensity μ₀ hμ₀ hτ x ∧
      (2 * B)⁻¹ ≤ semicircleConvolutionDensity μ_N hμ_N hτ x := by
    intro hτ w0 wN
    have ⟨hτLo', hτHi'⟩ := hτLocPos τ hp.1
    -- Both `Φ₀(w) = w - τ m₀(w)` and `Φ_N(w) = w - τ m_N(w)` satisfy `‖Φ' - 1‖ ≤ 3 / 8` on `Metric.ball ws (η / 2)`!
    let Φ0 (w : ℂ) : ℂ := w - (τ : ℂ) * stieltjesTransform μ₀ w
    let ΦN (w : ℂ) : ℂ := w - (τ : ℂ) * stieltjesTransform μ_N w
    have hΦ0D (w : ℂ) (hw : w ∈ Metric.ball ws (η / 2)) :
        HasDerivAt Φ0 (1 - (τ : ℂ) * deriv (stieltjesTransform μ₀) w) w := by
      have hD := hasDerivAt_stieltjesPowerIntegral μ₀ 0 (hBall0 w hw).1
      change HasDerivAt (stieltjesTransform μ₀) _ w at hD
      exact (hasDerivAt_id' w).sub (hD.differentiableAt.hasDerivAt.const_mul (τ : ℂ))
    have hΦND (w : ℂ) (hw : w ∈ Metric.ball ws (η / 2)) :
        HasDerivAt ΦN (1 - (τ : ℂ) * deriv (stieltjesTransform μ_N) w) w := by
      have hD := hasDerivAt_stieltjesPowerIntegral μ_N 0 (hBall0 w hw).1
      change HasDerivAt (stieltjesTransform μ_N) _ w at hD
      exact (hasDerivAt_id' w).sub (hD.differentiableAt.hasDerivAt.const_mul (τ : ℂ))
    have hΦ0Lip (w : ℂ) (hw : w ∈ Metric.ball ws (η / 2)) : ‖deriv Φ0 w - 1‖ ≤ 3 / 8 := by
      rw [(hΦ0D w hw).deriv, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      calc τ * ‖deriv (stieltjesTransform μ₀) w‖
          ≤ ((5 / 4) * τs) * ‖deriv (stieltjesTransform μ₀) w‖ := mul_le_mul_of_nonneg_right hτHi' (norm_nonneg _)
        _ = (5 / 4) * (τs * ‖deriv (stieltjesTransform μ₀) w‖) := by ring
        _ ≤ (5 / 4) * (1 / 4) := by linarith [(hBall0 w hw).2]
        _ ≤ 3 / 8 := by norm_num
    have hErrD : τ * (120 * Real.pi / (η ^ 2 * N)) ≤ 1 / 16 := by
      have h1 : τ * (120 * Real.pi / (η ^ 2 * N)) ≤ (5 / 4) * τs * (120 * Real.pi / (η ^ 2 * N)) :=
        mul_le_mul_of_nonneg_right hτHi' (by positivity)
      have hAlg : (5 / 4) * τs * (120 * Real.pi / (η ^ 2 * N)) = 150 * L / (Real.pi * c₀ * ρs ^ 2 * N) := by
        dsimp only [η, τs]; field_simp [Real.pi_ne_zero, hc₀.ne', hLPos.ne', hρsPos.ne', hNPos.ne']; ring
      rw [hAlg] at h1
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hρSq : (B ^ 2)⁻¹ ≤ ρs ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hρLo 2
      have hN1' : 1000 * B ^ 2 * L ≤ c₀ * N := by
        have := (div_le_iff₀ hc₀).mp hN1; linarith
      have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hProd : 1000 * L ≤ c₀ * ρs ^ 2 * N := by
        calc 1000 * L = (1000 * B ^ 2 * L) * (B ^ 2)⁻¹ := by field_simp [hBPos.ne']
          _ ≤ (c₀ * N) * ρs ^ 2 := mul_le_mul hN1' hρSq (by positivity) (by positivity)
          _ = c₀ * ρs ^ 2 * N := by ring
      nlinarith [hProd, hPi3, mul_pos hc₀ (mul_pos (sq_pos_of_pos hρsPos) hNPos)]
    have hΦNLip (w : ℂ) (hw : w ∈ Metric.ball ws (η / 2)) : ‖deriv ΦN w - 1‖ ≤ 3 / 8 := by
      rw [(hΦND w hw).deriv, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      have hTri : ‖deriv (stieltjesTransform μ_N) w‖ ≤
          ‖deriv (stieltjesTransform μ₀) w‖ + ‖deriv (stieltjesTransform μ_N) w - deriv (stieltjesTransform μ₀) w‖ :=
        norm_le_insert' _ _
      calc τ * ‖deriv (stieltjesTransform μ_N) w‖
          ≤ τ * (‖deriv (stieltjesTransform μ₀) w‖ + 120 * Real.pi / (η ^ 2 * N)) :=
            mul_le_mul_of_nonneg_left (hTri.trans (add_le_add_right (hCellErr w hw).2 _)) hτ.le
        _ = τ * ‖deriv (stieltjesTransform μ₀) w‖ + τ * (120 * Real.pi / (η ^ 2 * N)) := by ring
        _ ≤ 5 / 16 + 1 / 16 := by
            have hA : τ * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 5 / 16 := by
              calc _ ≤ (5 / 4) * (τs * ‖deriv (stieltjesTransform μ₀) w‖) := by
                    rw [show (5 / 4) * (τs * ‖deriv (stieltjesTransform μ₀) w‖) =
                      ((5 / 4) * τs) * ‖deriv (stieltjesTransform μ₀) w‖ by ring]
                    exact mul_le_mul_of_nonneg_right hτHi' (norm_nonneg _)
                _ ≤ (5 / 4) * (1 / 4) := by linarith [(hBall0 w hw).2]
                _ = 5 / 16 := by norm_num
            exact add_le_add hA hErrD
        _ = 3 / 8 := by norm_num
    -- Distance from `x` to `Φ0 ws` and `ΦN ws` is `< (η / 2) / 3 = η / 6`!
    have hΦ0Dist : ‖(x : ℂ) - Φ0 ws‖ ≤ η / 8 := by
      have hEq : (x : ℂ) - Φ0 ws = ((x - x_star : ℝ) : ℂ) +
          ((τ - τs : ℝ) : ℂ) * ((us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I) := by
        dsimp only [Φ0, ws, x_c, η]; rw [hm0Ws]; push_cast; ring
      rw [hEq]
      have hXBd : |x - x_star| ≤ η / 16 := by
        have h1 : |x - x_star| ≤ r_x' * L⁻¹ := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        calc |x - x_star| ≤ (η_lo / 16) * L⁻¹ :=
              h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hLPos.le))
          _ = (η_lo * L⁻¹) / 16 := by ring
          _ ≤ η / 16 := div_le_div_of_nonneg_right hηGe (by norm_num)
      have hTBd : |τ - τs| * ((1 + Real.pi) * B) ≤ η / 32 := by
        have h1 : |τ - τs| ≤ r_t' * L⁻¹ := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        have h2 : r_t' ≤ η_lo / (32 * (1 + Real.pi) * B) := min_le_right _ _
        calc |τ - τs| * ((1 + Real.pi) * B)
            ≤ (η_lo / (32 * (1 + Real.pi) * B) * L⁻¹) * ((1 + Real.pi) * B) :=
              mul_le_mul_of_nonneg_right
                (h1.trans (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hLPos.le))) (by positivity)
          _ = (η_lo * L⁻¹) / 32 := by field_simp [hBPos.ne', (show (0 : ℝ) < 1 + Real.pi by positivity).ne']
          _ ≤ η / 32 := div_le_div_of_nonneg_right hηGe (by norm_num)
      have hM0Bd : ‖(us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I‖ ≤ (1 + Real.pi) * B := by
        calc _ ≤ ‖(us : ℂ)‖ + ‖((Real.pi * ρs : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |us| + Real.pi * ρs := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          _ ≤ B + Real.pi * B := add_le_add hu (mul_le_mul_of_nonneg_left hρHi Real.pi_pos.le)
          _ = (1 + Real.pi) * B := by ring
      calc ‖((x - x_star : ℝ) : ℂ) + ((τ - τs : ℝ) : ℂ) * ((us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I)‖
          ≤ ‖((x - x_star : ℝ) : ℂ)‖ + ‖((τ - τs : ℝ) : ℂ)‖ * ‖(us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ η / 16 + |τ - τs| * ((1 + Real.pi) * B) := by
            rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add hXBd (mul_le_mul_of_nonneg_left hM0Bd (abs_nonneg _))
        _ ≤ η / 16 + η / 32 := add_le_add_right hTBd _
        _ ≤ η / 8 := by linarith
    have hΦNDist : ‖(x : ℂ) - ΦN ws‖ < (η / 2) / 3 := by
      have hDiff : Φ0 ws - ΦN ws = (τ : ℂ) * (stieltjesTransform μ_N ws - stieltjesTransform μ₀ ws) := by
        dsimp only [Φ0, ΦN]; ring
      have hDiffBd : ‖Φ0 ws - ΦN ws‖ ≤ η / 32 := by
        rw [hDiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
        have hErr0 := (hCellErr ws (Metric.mem_ball_self (half_pos hηPos))).1
        calc τ * ‖stieltjesTransform μ_N ws - stieltjesTransform μ₀ ws‖
            ≤ ((5 / 4) * τs) * (12 * Real.pi / (η * N)) := mul_le_mul hτHi' hErr0 (norm_nonneg _) (by positivity)
          _ = 15 / (ρs * N) := by dsimp only [η]; field_simp [Real.pi_ne_zero, hτsPos.ne', hρsPos.ne', hNPos.ne']; norm_num
          _ ≤ η / 32 := by
              rw [div_le_iff₀ (by positivity)]
              have h1 : 480 * L ≤ Real.pi * c₀ * ρs ^ 2 * N := by
                have hρSq : (B ^ 2)⁻¹ ≤ ρs ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hρLo 2
                have hN1' : 1000 * B ^ 2 * L ≤ c₀ * N := by have := (div_le_iff₀ hc₀).mp hN1; linarith
                have hProd : 1000 * L ≤ c₀ * ρs ^ 2 * N := by
                  calc 1000 * L = (1000 * B ^ 2 * L) * (B ^ 2)⁻¹ := by field_simp [hBPos.ne']
                    _ ≤ (c₀ * N) * ρs ^ 2 := mul_le_mul hN1' hρSq (by positivity) (by positivity)
                    _ = c₀ * ρs ^ 2 * N := by ring
                nlinarith [hProd, Real.pi_gt_three, mul_pos hc₀ (mul_pos (sq_pos_of_pos hρsPos) hNPos)]
              dsimp only [η, τs]
              have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hLPos.le)
              rw [show 480 * L * L⁻¹ = 480 by field_simp [hLPos.ne']] at h2
              linarith
      calc ‖(x : ℂ) - ΦN ws‖ = ‖((x : ℂ) - Φ0 ws) + (Φ0 ws - ΦN ws)‖ := by ring_nf
        _ ≤ ‖(x : ℂ) - Φ0 ws‖ + ‖Φ0 ws - ΦN ws‖ := norm_add_le _ _
        _ ≤ η / 8 + η / 32 := add_le_add hΦ0Dist hDiffBd
        _ < (η / 2) / 3 := by linarith
    -- Invert both `Φ0` and `ΦN` via `complex_ball_inverse` and identify with `w0, wN`!
    obtain ⟨hΦ0Exp, g0, _, _, hg0Spec⟩ := complex_ball_inverse (half_pos hηPos)
      (fun w hw => (hΦ0D w hw).differentiableAt.differentiableWithinAt) rfl hΦ0Lip
    obtain ⟨_, gN, _, _, hgNSpec⟩ := complex_ball_inverse (half_pos hηPos)
      (fun w hw => (hΦND w hw).differentiableAt.differentiableWithinAt) rfl hΦNLip
    have hxIn0 : (x : ℂ) ∈ Metric.ball (Φ0 ws) ((η / 2) / 3) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [hΦ0Dist]
    have hxInN : (x : ℂ) ∈ Metric.ball (ΦN ws) ((η / 2) / 3) := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hΦNDist
    have hw0In : g0 (x : ℂ) ∈ Metric.ball ws (η / 2) :=
      Metric.ball_subset_ball (by linarith) (hg0Spec _ hxIn0).1
    have hwNIn : gN (x : ℂ) ∈ Metric.ball ws (η / 2) :=
      Metric.ball_subset_ball (by linarith) (hgNSpec _ hxInN).1
    have hw0Eq : g0 (x : ℂ) = w0 :=
      stieltjesSubordination_eq_of_characteristic_eq μ₀ hμ₀ hτ (hBall0 _ hw0In).1 (hg0Spec _ hxIn0).2.1
    have hwNEq : gN (x : ℂ) = wN :=
      stieltjesSubordination_eq_of_characteristic_eq μ_N hμ_N hτ (hBall0 _ hwNIn).1 (hgNSpec _ hxInN).2.1
    rw [hw0Eq] at hw0In
    rw [hwNEq] at hwNIn
    -- Expand `Φ0 wN - Φ0 w0 = τ * (m_N wN - m₀ wN)` to get `‖wN - w0‖ ≤ 24 * B / N`!
    have hwDiff : ‖wN - w0‖ ≤ 24 * B / N := by
      have hExp := hΦ0Exp wN hwNIn w0 hw0In
      have hAlg : Φ0 wN - Φ0 w0 = (τ : ℂ) * (stieltjesTransform μ_N wN - stieltjesTransform μ₀ wN) := by
        have h1 : Φ0 w0 = (x : ℂ) := by rw [← hw0Eq]; exact (hg0Spec _ hxIn0).2.1
        have h2 : ΦN wN = (x : ℂ) := by rw [← hwNEq]; exact (hgNSpec _ hxInN).2.1
        dsimp only [Φ0, ΦN] at h1 h2 ⊢; linear_combination h2 - h1
      rw [hAlg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le] at hExp
      have h1 : τ * ‖stieltjesTransform μ_N wN - stieltjesTransform μ₀ wN‖ ≤ 15 * B / N := by
        calc _ ≤ ((5 / 4) * τs) * (12 * Real.pi / (η * N)) :=
              mul_le_mul hτHi' (hCellErr wN hwNIn).1 (norm_nonneg _) (by positivity)
          _ = 15 / (ρs * N) := by dsimp only [η]; field_simp [Real.pi_ne_zero, hτsPos.ne', hρsPos.ne', hNPos.ne']; norm_num
          _ ≤ 15 * B / N := by
              rw [div_le_div_iff₀ (by positivity) hNPos]
              have hρB : 1 ≤ B * ρs := by
                have := mul_le_mul_of_nonneg_left hρLo hBPos.le; rwa [mul_inv_cancel₀ hBPos.ne'] at this
              nlinarith only [hρB, hNPos]
      have hMul24 : (5 / 8 : ℝ) * (24 * B / N) = 15 * B / N := by ring
      linarith only [hExp, h1, hMul24]
    -- Lipschitz bound on `m₀` over `Metric.ball ws (η / 2)`:
    have hm0Lip : ∀ u ∈ Metric.ball ws (η / 2), ∀ v ∈ Metric.ball ws (η / 2),
        ‖stieltjesTransform μ₀ u - stieltjesTransform μ₀ v‖ ≤ (1 / (4 * τs)) * ‖u - v‖ := fun u hu v hv =>
      (convex_ball ws (η / 2)).norm_image_sub_le_of_norm_deriv_le
        (f := stieltjesTransform μ₀)
        (fun w hw => by
          have h := hasDerivAt_stieltjesPowerIntegral μ₀ 0 (hBall0 w hw).1
          change HasDerivAt (stieltjesTransform μ₀) _ w at h; exact h.differentiableAt)
        (fun w hw => by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * τs)]
          calc ‖deriv (stieltjesTransform μ₀) w‖ * (4 * τs) = 4 * (τs * ‖deriv (stieltjesTransform μ₀) w‖) := by ring
            _ ≤ 4 * (1 / 4) := by linarith only [(hBall0 w hw).2]
            _ = 1 := by norm_num) hv hu
    -- `‖m_N(wN) - m₀(w0)‖ ≤ 18 * B * L / (c₀ * N)`!
    have hmDiff : ‖stieltjesTransform μ_N wN - stieltjesTransform μ₀ w0‖ ≤ 18 * B * L / (c₀ * N) := by
      have hTri : ‖stieltjesTransform μ_N wN - stieltjesTransform μ₀ w0‖ ≤
          ‖stieltjesTransform μ_N wN - stieltjesTransform μ₀ wN‖ +
          ‖stieltjesTransform μ₀ wN - stieltjesTransform μ₀ w0‖ := by
        calc _ = ‖(stieltjesTransform μ_N wN - stieltjesTransform μ₀ wN) +
                 (stieltjesTransform μ₀ wN - stieltjesTransform μ₀ w0)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      have hT1 : ‖stieltjesTransform μ_N wN - stieltjesTransform μ₀ wN‖ ≤ 12 * B * L / (c₀ * N) := by
        calc _ ≤ 12 * Real.pi / (η * N) := (hCellErr wN hwNIn).1
          _ = 12 * L / (c₀ * ρs * N) := by
              dsimp only [η, τs]; field_simp [Real.pi_ne_zero, hc₀.ne', hLPos.ne', hρsPos.ne', hNPos.ne']
          _ ≤ 12 * B * L / (c₀ * N) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hρB : 1 ≤ B * ρs := by
                have := mul_le_mul_of_nonneg_left hρLo hBPos.le; rwa [mul_inv_cancel₀ hBPos.ne'] at this
              have hProdPos : 0 < L * (c₀ * N) := mul_pos hLPos (mul_pos hc₀ hNPos)
              nlinarith only [hρB, hProdPos]
      have hT2 : ‖stieltjesTransform μ₀ wN - stieltjesTransform μ₀ w0‖ ≤ 6 * B * L / (c₀ * N) := by
        calc _ ≤ (1 / (4 * τs)) * ‖wN - w0‖ := hm0Lip wN hwNIn w0 hw0In
          _ ≤ (1 / (4 * τs)) * (24 * B / N) := mul_le_mul_of_nonneg_left hwDiff (by positivity)
          _ = 6 * B * L / (c₀ * N) := by dsimp only [τs]; field_simp [hc₀.ne', hLPos.ne', hNPos.ne']; norm_num
      have hSum : 12 * B * L / (c₀ * N) + 6 * B * L / (c₀ * N) = 18 * B * L / (c₀ * N) := by ring
      linarith only [hTri, hT1, hT2, hSum]
    -- `‖m₀(w0)‖ ≤ 5 * B` and `ρ_0 ≥ (7 / 8) * ρs`, `ρ_N ≥ (2 * B)⁻¹`!
    have hm0Dist : ‖stieltjesTransform μ₀ w0 - stieltjesTransform μ₀ ws‖ ≤ Real.pi * ρs / 8 := by
      have hw0D : ‖w0 - ws‖ < η / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw0In
      calc _ ≤ (1 / (4 * τs)) * ‖w0 - ws‖ := hm0Lip w0 hw0In ws (Metric.mem_ball_self (half_pos hηPos))
        _ ≤ (1 / (4 * τs)) * (η / 2) := mul_le_mul_of_nonneg_left hw0D.le (by positivity)
        _ = Real.pi * ρs / 8 := by dsimp only [η]; field_simp [hτsPos.ne']; norm_num
    have hm0Norm : ‖stieltjesTransform μ₀ w0‖ ≤ 5 * B := by
      have hWsN : ‖stieltjesTransform μ₀ ws‖ ≤ (1 + Real.pi) * B := by
        rw [hm0Ws]
        calc _ ≤ ‖(us : ℂ)‖ + ‖((Real.pi * ρs : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |us| + Real.pi * ρs := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          _ ≤ B + Real.pi * B := add_le_add hu (mul_le_mul_of_nonneg_left hρHi Real.pi_pos.le)
          _ = (1 + Real.pi) * B := by ring
      have hTri : ‖stieltjesTransform μ₀ w0‖ ≤
          ‖stieltjesTransform μ₀ ws‖ + ‖stieltjesTransform μ₀ w0 - stieltjesTransform μ₀ ws‖ :=
        norm_le_insert' _ _
      have hPiLt : Real.pi < 3.15 := Real.pi_lt_d2
      have hPiRho : Real.pi * ρs ≤ 3.15 * B := by nlinarith only [hρHi, hPiLt, hBPos, hρsPos]
      nlinarith only [hTri, hWsN, hm0Dist, hPiRho, hPiLt, hBPos]
    have hρ0Lo : 7 / 8 * ρs ≤ semicircleConvolutionDensity μ₀ hμ₀ hτ x := by
      have hIm := (Complex.abs_im_le_norm _).trans hm0Dist
      rw [Complex.sub_im, hm0Ws] at hIm
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at hIm
      dsimp only [semicircleConvolutionDensity, semicircleSubordinationTransform, Function.comp_apply]
      rw [le_div_iff₀ Real.pi_pos]
      linarith only [(abs_le.mp hIm).1]
    have hρNLo : (2 * B)⁻¹ ≤ semicircleConvolutionDensity μ_N hμ_N hτ x := by
      have hImDiff : |semicircleConvolutionDensity μ_N hμ_N hτ x - semicircleConvolutionDensity μ₀ hμ₀ hτ x| ≤
          18 * B * L / (Real.pi * c₀ * N) := by
        dsimp only [semicircleConvolutionDensity, semicircleSubordinationTransform, Function.comp_apply]
        rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, ← Complex.sub_im]
        calc _ ≤ ‖stieltjesTransform μ_N wN - stieltjesTransform μ₀ w0‖ / Real.pi :=
              div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) Real.pi_pos.le
          _ ≤ (18 * B * L / (c₀ * N)) / Real.pi := div_le_div_of_nonneg_right hmDiff Real.pi_pos.le
          _ = 18 * B * L / (Real.pi * c₀ * N) := by ring
      have hErrSmall : 18 * B * L / (Real.pi * c₀ * N) ≤ ρs / 8 := by
        have h1 : 144 * B ^ 2 * L / (Real.pi * c₀) ≤ N :=
          (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg B, hLPos]) (by positivity)).trans hN2
        have h2 : 144 * B ^ 2 * L ≤ Real.pi * c₀ * N := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi * c₀)).mp h1; linarith only [this]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 144 * B * L ≤ Real.pi * c₀ * ρs * N := by
          calc 144 * B * L = (144 * B ^ 2 * L) * B⁻¹ := by field_simp [hBPos.ne']
            _ ≤ (Real.pi * c₀ * N) * ρs := mul_le_mul h2 hρLo (by positivity) (by positivity)
            _ = Real.pi * c₀ * ρs * N := by ring
        linarith only [h3]
      have hHalfB : (2 * B)⁻¹ ≤ 3 / 4 * ρs := by
        have h1 : (2 * B)⁻¹ = (1 / 2) * B⁻¹ := by field_simp [hBPos.ne']
        linarith only [h1, hρLo, inv_pos.mpr hBPos]
      linarith only [(abs_le.mp hImDiff).1, hErrSmall, hρ0Lo, hHalfB]
    exact ⟨hw0In, hwNIn, hwDiff, hmDiff, hm0Norm, hρ0Lo, hρNLo⟩
  -- Step 5: Tail difference `|(H_N(τ, x) - y_star_N) - (H_0(τ, x) - y_star)| ≤ C_H / N` on `Ω_loc`!
  let y_star_N : ℝ := (semicircleFreeConvolutionMeasure μ_N hμ_N hτsPos).real (Ioi x_star)
  have hTailComp (τ x : ℝ) (hp : (τ, x) ∈ Ω_loc) :
      let hτ : 0 < τ := lt_of_lt_of_le (by positivity) (hτLocPos τ hp.1).1
      |((semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi x) - y_star_N) -
       ((semicircleFreeConvolutionMeasure μ₀ hμ₀ hτ).real (Ioi x) - y_star)| ≤ C_H / N := by
    intro hτ
    -- Decompose `(H(τ, x) - H(τs, x_star)) = (H(τ, x) - H(τ, x_star)) + (H(τ, x_star) - H(τs, x_star))`!
    have hSpaceDec (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≠ 0)
        (hSupp : ∀ᵐ ξ : ℝ ∂μ, |ξ| ≤ max |a_box| |b_box|) :
        (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi x) -
          (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi x_star) =
          -(∫ ξ in x_star..x, semicircleConvolutionDensity μ hμ hτ ξ) := by
      let ν := semicircleFreeConvolutionMeasure μ hμ hτ
      haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hSupp
      have hTD (u v : ℝ) (huv : u ≤ v) :
          ν.real (Ioi u) - ν.real (Ioi v) = ∫ ξ in u..v, semicircleConvolutionDensity μ hμ hτ ξ := by
        have hUnion : Ioi u = Ioc u v ∪ Ioi v := (Set.Ioc_union_Ioi_eq_Ioi huv).symm
        have hDisj : Disjoint (Ioc u v) (Ioi v) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
        have hAdd : ν.real (Ioi u) = ν.real (Ioc u v) + ν.real (Ioi v) := by
          rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
        have hIoc : ν.real (Ioc u v) = ∫ ξ in u..v, semicircleConvolutionDensity μ hμ hτ ξ := by
          rw [intervalIntegral.integral_of_le huv]
          dsimp only [ν, semicircleFreeConvolutionMeasure]
          rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
            ← integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ hμ hτ ξ)
              (continuous_semicircleConvolutionDensity μ hμ hτ).aestronglyMeasurable]
        linarith
      rcases le_total x_star x with hle | hle
      · linarith [hTD x_star x hle]
      · rw [intervalIntegral.integral_symm]; linarith [hTD x x_star hle]
    have hTimeDec (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≠ 0)
        (hSupp : ∀ᵐ ξ : ℝ ∂μ, |ξ| ≤ max |a_box| |b_box|) :
        (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi x_star) -
          (semicircleFreeConvolutionMeasure μ hμ hτsPos).real (Ioi x_star) =
          ∫ s in τs..τ, if hs : 0 < s then
            -(semicircleSubordinationTransform μ hμ hs (x_star : ℂ)).re *
              semicircleConvolutionDensity μ hμ hs x_star
          else 0 := by
      rcases le_total τs τ with hle | hle
      · exact semicircleFreeConvolution_tail_sub_eq_integral μ hμ hSupp hτsPos hle x_star
      · rw [intervalIntegral.integral_symm]
        linarith [semicircleFreeConvolution_tail_sub_eq_integral μ hμ hSupp hτ hle x_star]
    -- Spatial integral error `≤ 18 * B * r_x' / (π * c₀ * N)`:
    have hSpErr : |(-(∫ ξ in x_star..x, semicircleConvolutionDensity μ_N hμ_N hτ ξ)) -
        (-(∫ ξ in x_star..x, semicircleConvolutionDensity μ₀ hμ₀ hτ ξ))| ≤
        18 * B * r_x' / (Real.pi * c₀ * N) := by
      rw [show -(∫ ξ in x_star..x, semicircleConvolutionDensity μ_N hμ_N hτ ξ) -
          (-(∫ ξ in x_star..x, semicircleConvolutionDensity μ₀ hμ₀ hτ ξ)) =
          -(∫ ξ in x_star..x, (semicircleConvolutionDensity μ_N hμ_N hτ ξ -
            semicircleConvolutionDensity μ₀ hμ₀ hτ ξ)) by
          rw [intervalIntegral.integral_sub
            ((continuous_semicircleConvolutionDensity μ_N hμ_N hτ).intervalIntegrable _ _)
            ((continuous_semicircleConvolutionDensity μ₀ hμ₀ hτ).intervalIntegrable _ _)]; ring,
        abs_neg]
      have hPt (ξ : ℝ) (hξ : ξ ∈ uIoc x_star x) :
          ‖semicircleConvolutionDensity μ_N hμ_N hτ ξ - semicircleConvolutionDensity μ₀ hμ₀ hτ ξ‖ ≤
            18 * B * L / (Real.pi * c₀ * N) := by
        have hξIcc : ξ ∈ Icc (x_star - r_x' * L⁻¹) (x_star + r_x' * L⁻¹) := by
          have h1 : ξ ∈ Set.uIcc x_star x := Set.uIoc_subset_uIcc hξ
          rcases le_total x_star x with hle | hle
          · rw [Set.uIcc_of_le hle] at h1
            exact ⟨by linarith [h1.1, mul_pos hrx'Pos (inv_pos.mpr hLPos)], by linarith [h1.2, hp.2.2]⟩
          · rw [Set.uIcc_of_ge hle] at h1
            exact ⟨by linarith [h1.1, hp.2.1], by linarith [h1.2, mul_pos hrx'Pos (inv_pos.mpr hLPos)]⟩
        have hmD := (hSubComp τ ξ ⟨hp.1, hξIcc⟩).2.2.2.1
        rw [Real.norm_eq_abs]
        dsimp only [semicircleConvolutionDensity]
        rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, ← Complex.sub_im]
        calc _ ≤ ‖semicircleSubordinationTransform μ_N hμ_N hτ (ξ : ℂ) -
                  semicircleSubordinationTransform μ₀ hμ₀ hτ (ξ : ℂ)‖ / Real.pi :=
              div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) Real.pi_pos.le
          _ ≤ (18 * B * L / (c₀ * N)) / Real.pi := div_le_div_of_nonneg_right hmD Real.pi_pos.le
          _ = 18 * B * L / (Real.pi * c₀ * N) := by ring
      have hBd := intervalIntegral.norm_integral_le_of_norm_le_const hPt
      rw [Real.norm_eq_abs] at hBd
      have hxBd : |x - x_star| ≤ r_x' * L⁻¹ := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      calc _ ≤ 18 * B * L / (Real.pi * c₀ * N) * |x - x_star| := hBd
        _ ≤ 18 * B * L / (Real.pi * c₀ * N) * (r_x' * L⁻¹) := mul_le_mul_of_nonneg_left hxBd (by positivity)
        _ = 18 * B * r_x' / (Real.pi * c₀ * N) := by field_simp [hLPos.ne', Real.pi_ne_zero, hc₀.ne', hNPos.ne']
    -- Time integral error `≤ 216 * B^2 * r_t' / (c₀ * N)`:
    have hTmErr : |(∫ s in τs..τ, if hs : 0 < s then
          -(semicircleSubordinationTransform μ_N hμ_N hs (x_star : ℂ)).re *
            semicircleConvolutionDensity μ_N hμ_N hs x_star else 0) -
        (∫ s in τs..τ, if hs : 0 < s then
          -(semicircleSubordinationTransform μ₀ hμ₀ hs (x_star : ℂ)).re *
            semicircleConvolutionDensity μ₀ hμ₀ hs x_star else 0)| ≤
        216 * B ^ 2 * r_t' / (c₀ * N) := by
      -- Both integrands are bounded measurable (hence interval integrable on `uIcc τs τ`)!
      have hSegT : ∀ s ∈ uIcc τs τ, s ∈ Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹) := fun s hs => by
        rcases le_total τs τ with hle | hle
        · rw [Set.uIcc_of_le hle] at hs
          exact ⟨by linarith [hs.1, mul_pos hrt'Pos (inv_pos.mpr hLPos)], by linarith [hs.2, hp.1.2]⟩
        · rw [Set.uIcc_of_ge hle] at hs
          exact ⟨by linarith [hs.1, hp.1.1], by linarith [hs.2, mul_pos hrt'Pos (inv_pos.mpr hLPos)]⟩
      let fN (s : ℝ) : ℝ := if hs : 0 < s then
        -(semicircleSubordinationTransform μ_N hμ_N hs (x_star : ℂ)).re *
          semicircleConvolutionDensity μ_N hμ_N hs x_star else 0
      let f0 (s : ℝ) : ℝ := if hs : 0 < s then
        -(semicircleSubordinationTransform μ₀ hμ₀ hs (x_star : ℂ)).re *
          semicircleConvolutionDensity μ₀ hμ₀ hs x_star else 0
      have hFluxInt (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≠ 0)
          (hInBall : ∀ s (hsI : s ∈ Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹)),
            let hs : 0 < s := lt_of_lt_of_le (by positivity) (hτLocPos s hsI).1
            stieltjesSubordination μ hμ hs (x_star : ℂ) ∈ Metric.ball ws (η / 2) ∧
            ‖semicircleSubordinationTransform μ hμ hs (x_star : ℂ)‖ ≤ 6 * B)
          (hDerBd : ∀ s ∈ Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹),
            ∀ w ∈ Metric.ball ws (η / 2), s * ‖deriv (stieltjesTransform μ) w‖ ≤ 3 / 8) :
          IntervalIntegrable (fun s : ℝ => if hs : 0 < s then
            -(semicircleSubordinationTransform μ hμ hs (x_star : ℂ)).re *
              semicircleConvolutionDensity μ hμ hs x_star else 0) volume τs τ := by
        let wFun (s : ℝ) : ℂ := if hs : 0 < s then stieltjesSubordination μ hμ hs (x_star : ℂ) else ws
        have hwCont : ContinuousOn wFun (uIcc τs τ) := by
          rw [Metric.continuousOn_iff]
          intro s₁ hs₁ ε hε
          have hs₁I : s₁ ∈ Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹) := hSegT s₁ hs₁
          have hs₁Pos : 0 < s₁ := lt_of_lt_of_le (by positivity) (hτLocPos s₁ hs₁I).1
          let Φ1 (w : ℂ) : ℂ := w - (s₁ : ℂ) * stieltjesTransform μ w
          have hΦ1D (w : ℂ) (hw : w ∈ Metric.ball ws (η / 2)) :
              HasDerivAt Φ1 (1 - (s₁ : ℂ) * deriv (stieltjesTransform μ) w) w := by
            have hD := hasDerivAt_stieltjesPowerIntegral μ 0 (hBall0 w hw).1
            change HasDerivAt (stieltjesTransform μ) _ w at hD
            exact (hasDerivAt_id' w).sub (hD.differentiableAt.hasDerivAt.const_mul (s₁ : ℂ))
          have hExp := (complex_ball_inverse (half_pos hηPos)
            (fun w hw => (hΦ1D w hw).differentiableAt.differentiableWithinAt) rfl
            (fun w hw => by
              rw [(hΦ1D w hw).deriv, sub_sub_cancel_left, norm_neg, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg hs₁Pos.le]
              exact hDerBd s₁ hs₁I w hw)).1
          refine ⟨ε / (10 * B), div_pos hε (by positivity), fun s₂ hs₂ hs12 => ?_⟩
          have hs₂I : s₂ ∈ Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹) := hSegT s₂ hs₂
          have hs₂Pos : 0 < s₂ := lt_of_lt_of_le (by positivity) (hτLocPos s₂ hs₂I).1
          have hw1 : wFun s₁ = stieltjesSubordination μ hμ hs₁Pos (x_star : ℂ) := dif_pos hs₁Pos
          have hw2 : wFun s₂ = stieltjesSubordination μ hμ hs₂Pos (x_star : ℂ) := dif_pos hs₂Pos
          rw [dist_eq_norm, hw1, hw2]
          have hE := hExp _ (hInBall s₂ hs₂I).1 _ (hInBall s₁ hs₁I).1
          have hC1 : stieltjesSubordination μ hμ hs₁Pos (x_star : ℂ) -
              (s₁ : ℂ) * stieltjesTransform μ (stieltjesSubordination μ hμ hs₁Pos (x_star : ℂ)) = (x_star : ℂ) :=
            stieltjesCharacteristic_subordination_eq μ hμ hs₁Pos (by simp)
          have hC2 : stieltjesSubordination μ hμ hs₂Pos (x_star : ℂ) -
              (s₂ : ℂ) * stieltjesTransform μ (stieltjesSubordination μ hμ hs₂Pos (x_star : ℂ)) = (x_star : ℂ) :=
            stieltjesCharacteristic_subordination_eq μ hμ hs₂Pos (by simp)
          have hAlg : Φ1 (stieltjesSubordination μ hμ hs₂Pos (x_star : ℂ)) -
              Φ1 (stieltjesSubordination μ hμ hs₁Pos (x_star : ℂ)) =
              ((s₂ - s₁ : ℝ) : ℂ) * semicircleSubordinationTransform μ hμ hs₂Pos (x_star : ℂ) := by
            dsimp only [Φ1, semicircleSubordinationTransform, Function.comp_apply]
            push_cast; linear_combination hC2 - hC1
          rw [hAlg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hE
          have hDist : |s₂ - s₁| < ε / (10 * B) := by simpa only [Real.dist_eq] using hs12
          have h6B : ‖semicircleSubordinationTransform μ hμ hs₂Pos (x_star : ℂ)‖ ≤ 6 * B := (hInBall s₂ hs₂I).2
          have hLip : (5 / 8 : ℝ) * ‖stieltjesSubordination μ hμ hs₂Pos (x_star : ℂ) -
              stieltjesSubordination μ hμ hs₁Pos (x_star : ℂ)‖ ≤ |s₂ - s₁| * (6 * B) :=
            hE.trans (mul_le_mul_of_nonneg_left h6B (abs_nonneg _))
          have hLt : |s₂ - s₁| * (6 * B) < (ε / (10 * B)) * (6 * B) :=
            mul_lt_mul_of_pos_right hDist (by positivity)
          have hSimp : (ε / (10 * B)) * (6 * B) = (3 / 5) * ε := by field_simp [hBPos.ne']; ring
          linarith
        have hmCont : ContinuousOn (fun s : ℝ => stieltjesTransform μ (wFun s)) (uIcc τs τ) := by
          have hmOpen : ContinuousOn (stieltjesTransform μ) {w : ℂ | 0 < w.im} := fun w hw => by
            have hD := hasDerivAt_stieltjesPowerIntegral μ 0 hw
            change HasDerivAt (stieltjesTransform μ) _ w at hD
            exact hD.continuousAt.continuousWithinAt
          refine hmOpen.comp hwCont fun s hs => ?_
          have hsI := hSegT s hs
          have hsPos : 0 < s := lt_of_lt_of_le (by positivity) (hτLocPos s hsI).1
          dsimp only [wFun]; rw [dif_pos hsPos]
          exact (hBall0 _ (hInBall s hsI).1).1
        have hContFlux : ContinuousOn (fun s : ℝ =>
            -(stieltjesTransform μ (wFun s)).re * ((stieltjesTransform μ (wFun s)).im / Real.pi)) (uIcc τs τ) :=
          ((Complex.continuous_re.comp_continuousOn hmCont).neg).mul
            ((Complex.continuous_im.comp_continuousOn hmCont).div_const Real.pi)
        refine (hContFlux.congr fun s hs => ?_).intervalIntegrable
        have hsPos : 0 < s := lt_of_lt_of_le (by positivity) (hτLocPos s (hSegT s hs)).1
        rw [dif_pos hsPos]
        dsimp only [wFun, semicircleConvolutionDensity, semicircleSubordinationTransform, Function.comp_apply]
        rw [dif_pos hsPos]
      have hxStarIn : x_star ∈ Icc (x_star - r_x' * L⁻¹) (x_star + r_x' * L⁻¹) :=
        ⟨by linarith [mul_pos hrx'Pos (inv_pos.mpr hLPos)], by linarith [mul_pos hrx'Pos (inv_pos.mpr hLPos)]⟩
      have hErrSmall1 : 18 * B * L / (c₀ * N) ≤ B := by
        have h1 : 400 * B * L ≤ c₀ * N := by have := (div_le_iff₀ hc₀).mp hN5; linarith
        rw [div_le_iff₀ (by positivity)]
        have h2 : 18 * B * L ≤ 400 * B * L := by nlinarith only [hB, hLPos]
        have h3 : 400 * B * L ≤ B * (400 * B * L) := le_mul_of_one_le_left (by positivity) (by linarith only [hB])
        have h4 : B * (400 * B * L) ≤ B * (c₀ * N) := mul_le_mul_of_nonneg_left h1 hBPos.le
        linarith only [h2, h3, h4]
      have hIntN : IntervalIntegrable fN volume τs τ := by
        refine hFluxInt μ_N hμ_N (fun s hs => ?_) (fun s hs w hw => ?_)
        · have hsPos : 0 < s := lt_of_lt_of_le (by positivity) (hτLocPos s hs).1
          have hC := hSubComp s x_star ⟨hs, hxStarIn⟩
          refine ⟨hC.2.1, ?_⟩
          have hTri : ‖semicircleSubordinationTransform μ_N hμ_N hsPos (x_star : ℂ)‖ ≤
              ‖semicircleSubordinationTransform μ₀ hμ₀ hsPos (x_star : ℂ)‖ +
              ‖semicircleSubordinationTransform μ_N hμ_N hsPos (x_star : ℂ) -
               semicircleSubordinationTransform μ₀ hμ₀ hsPos (x_star : ℂ)‖ := norm_le_insert' _ _
          linarith [hC.2.2.2.1, hC.2.2.2.2.1]
        · have hsHi := (hτLocPos s hs).2
          have hsPos : 0 < s := lt_of_lt_of_le (by positivity) (hτLocPos s hs).1
          have hTri : ‖deriv (stieltjesTransform μ_N) w‖ ≤
              ‖deriv (stieltjesTransform μ₀) w‖ + ‖deriv (stieltjesTransform μ_N) w - deriv (stieltjesTransform μ₀) w‖ :=
            norm_le_insert' _ _
          have hA : s * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 5 / 16 := by
            calc s * ‖deriv (stieltjesTransform μ₀) w‖
                ≤ ((5 / 4) * τs) * ‖deriv (stieltjesTransform μ₀) w‖ := mul_le_mul_of_nonneg_right hsHi (norm_nonneg _)
              _ = (5 / 4) * (τs * ‖deriv (stieltjesTransform μ₀) w‖) := by ring
              _ ≤ (5 / 4) * (1 / 4) := by linarith [(hBall0 w hw).2]
              _ = 5 / 16 := by norm_num
          have hB' : s * (120 * Real.pi / (η ^ 2 * N)) ≤ 1 / 16 := by
            have h1 : s * (120 * Real.pi / (η ^ 2 * N)) ≤ (5 / 4) * τs * (120 * Real.pi / (η ^ 2 * N)) :=
              mul_le_mul_of_nonneg_right hsHi (by positivity)
            have hAlg : (5 / 4) * τs * (120 * Real.pi / (η ^ 2 * N)) = 150 * L / (Real.pi * c₀ * ρs ^ 2 * N) := by
              dsimp only [η, τs]; field_simp [Real.pi_ne_zero, hc₀.ne', hLPos.ne', hρsPos.ne', hNPos.ne']; ring
            rw [hAlg] at h1
            refine h1.trans ?_
            rw [div_le_iff₀ (by positivity)]
            have hρSq : (B ^ 2)⁻¹ ≤ ρs ^ 2 := by rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hρLo 2
            have hN1' : 1000 * B ^ 2 * L ≤ c₀ * N := by have := (div_le_iff₀ hc₀).mp hN1; linarith
            have hProd : 1000 * L ≤ c₀ * ρs ^ 2 * N := by
              calc 1000 * L = (1000 * B ^ 2 * L) * (B ^ 2)⁻¹ := by field_simp [hBPos.ne']
                _ ≤ (c₀ * N) * ρs ^ 2 := mul_le_mul hN1' hρSq (by positivity) (by positivity)
                _ = c₀ * ρs ^ 2 * N := by ring
            nlinarith [hProd, Real.pi_gt_three, mul_pos hc₀ (mul_pos (sq_pos_of_pos hρsPos) hNPos)]
          calc s * ‖deriv (stieltjesTransform μ_N) w‖
              ≤ s * (‖deriv (stieltjesTransform μ₀) w‖ + 120 * Real.pi / (η ^ 2 * N)) :=
                mul_le_mul_of_nonneg_left (hTri.trans (add_le_add_right (hCellErr w hw).2 _)) hsPos.le
            _ = s * ‖deriv (stieltjesTransform μ₀) w‖ + s * (120 * Real.pi / (η ^ 2 * N)) := by ring
            _ ≤ 5 / 16 + 1 / 16 := add_le_add hA hB'
            _ = 3 / 8 := by norm_num
      have hInt0 : IntervalIntegrable f0 volume τs τ := by
        refine hFluxInt μ₀ hμ₀ (fun s hs => ?_) (fun s hs w hw => ?_)
        · have hC := hSubComp s x_star ⟨hs, hxStarIn⟩
          exact ⟨hC.1, hC.2.2.2.2.1.trans (by linarith)⟩
        · have hsHi := (hτLocPos s hs).2
          calc s * ‖deriv (stieltjesTransform μ₀) w‖
              ≤ ((5 / 4) * τs) * ‖deriv (stieltjesTransform μ₀) w‖ := mul_le_mul_of_nonneg_right hsHi (norm_nonneg _)
            _ = (5 / 4) * (τs * ‖deriv (stieltjesTransform μ₀) w‖) := by ring
            _ ≤ (5 / 4) * (1 / 4) := by linarith [(hBall0 w hw).2]
            _ ≤ 3 / 8 := by norm_num
      change |(∫ s in τs..τ, fN s) - (∫ s in τs..τ, f0 s)| ≤ 216 * B ^ 2 * r_t' / (c₀ * N)
      rw [← intervalIntegral.integral_sub hIntN hInt0]
      have hPt (s : ℝ) (hs : s ∈ uIoc τs τ) : ‖fN s - f0 s‖ ≤ 216 * B ^ 2 * L / (c₀ * N) := by
        have hsI := hSegT s (Set.Ioc_subset_Icc_self hs)
        have hsPos : 0 < s := lt_of_lt_of_le (by positivity) (hτLocPos s hsI).1
        have hC := hSubComp s x_star ⟨hsI, hxStarIn⟩
        let mN := semicircleSubordinationTransform μ_N hμ_N hsPos (x_star : ℂ)
        let m0 := semicircleSubordinationTransform μ₀ hμ₀ hsPos (x_star : ℂ)
        have hmNBd : ‖mN‖ ≤ 6 * B := by
          have hTri : ‖mN‖ ≤ ‖m0‖ + ‖mN - m0‖ := norm_le_insert' mN m0
          linarith [hC.2.2.2.1, hC.2.2.2.2.1]
        have hEq : fN s - f0 s = -(mN.re * mN.im - m0.re * m0.im) / Real.pi := by
          dsimp only [fN, f0, semicircleConvolutionDensity, mN, m0]
          rw [dif_pos hsPos, dif_pos hsPos]; ring
        rw [Real.norm_eq_abs, hEq, abs_div, abs_neg, abs_of_pos Real.pi_pos]
        have hSplit : mN.re * mN.im - m0.re * m0.im =
            (mN.re - m0.re) * mN.im + m0.re * (mN.im - m0.im) := by ring
        have hAbsRe : |mN.re - m0.re| ≤ ‖mN - m0‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have hAbsIm : |mN.im - m0.im| ≤ ‖mN - m0‖ := by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
        have hNum : |mN.re * mN.im - m0.re * m0.im| ≤ 11 * B * ‖mN - m0‖ := by
          rw [hSplit]
          calc |(mN.re - m0.re) * mN.im + m0.re * (mN.im - m0.im)|
              ≤ |(mN.re - m0.re) * mN.im| + |m0.re * (mN.im - m0.im)| := abs_add_le _ _
            _ = |mN.re - m0.re| * |mN.im| + |m0.re| * |mN.im - m0.im| := by rw [abs_mul, abs_mul]
            _ ≤ ‖mN - m0‖ * (6 * B) + (5 * B) * ‖mN - m0‖ :=
                add_le_add (mul_le_mul hAbsRe ((Complex.abs_im_le_norm mN).trans hmNBd) (abs_nonneg _) (norm_nonneg _))
                  (mul_le_mul ((Complex.abs_re_le_norm m0).trans hC.2.2.2.2.1) hAbsIm (abs_nonneg _) (by positivity))
            _ = 11 * B * ‖mN - m0‖ := by ring
        calc |mN.re * mN.im - m0.re * m0.im| / Real.pi
            ≤ (11 * B * (18 * B * L / (c₀ * N))) / Real.pi :=
              div_le_div_of_nonneg_right (hNum.trans (mul_le_mul_of_nonneg_left hC.2.2.2.1 (by positivity))) Real.pi_pos.le
          _ ≤ (11 * B * (18 * B * L / (c₀ * N))) / 3 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
          _ ≤ 216 * B ^ 2 * L / (c₀ * N) := by
              have hNN : 0 ≤ B ^ 2 * L / (c₀ * N) := by positivity
              have hEq1 : 11 * B * (18 * B * L / (c₀ * N)) / 3 = 66 * (B ^ 2 * L / (c₀ * N)) := by ring
              have hEq2 : 216 * B ^ 2 * L / (c₀ * N) = 216 * (B ^ 2 * L / (c₀ * N)) := by ring
              rw [hEq1, hEq2]; linarith
      have hBd := intervalIntegral.norm_integral_le_of_norm_le_const hPt
      rw [Real.norm_eq_abs] at hBd
      have hτBd : |τ - τs| ≤ r_t' * L⁻¹ := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      calc _ ≤ 216 * B ^ 2 * L / (c₀ * N) * |τ - τs| := hBd
        _ ≤ 216 * B ^ 2 * L / (c₀ * N) * (r_t' * L⁻¹) := mul_le_mul_of_nonneg_left hτBd (by positivity)
        _ = 216 * B ^ 2 * r_t' / (c₀ * N) := by field_simp [hLPos.ne', hc₀.ne', hNPos.ne']
    -- Combine spatial and time errors!
    have hEqN : (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi x) - y_star_N =
        (-(∫ ξ in x_star..x, semicircleConvolutionDensity μ_N hμ_N hτ ξ)) +
        (∫ s in τs..τ, if hs : 0 < s then
          -(semicircleSubordinationTransform μ_N hμ_N hs (x_star : ℂ)).re *
            semicircleConvolutionDensity μ_N hμ_N hs x_star else 0) := by
      dsimp only [y_star_N]; linarith [hSpaceDec μ_N hμ_N hSuppN, hTimeDec μ_N hμ_N hSuppN]
    have hEq0 : (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτ).real (Ioi x) - y_star =
        (-(∫ ξ in x_star..x, semicircleConvolutionDensity μ₀ hμ₀ hτ ξ)) +
        (∫ s in τs..τ, if hs : 0 < s then
          -(semicircleSubordinationTransform μ₀ hμ₀ hs (x_star : ℂ)).re *
            semicircleConvolutionDensity μ₀ hμ₀ hs x_star else 0) := by
      dsimp only [y_star]; linarith [hSpaceDec μ₀ hμ₀ hSupp0, hTimeDec μ₀ hμ₀ hSupp0]
    rw [hEqN, hEq0]
    calc |( -∫ ξ in x_star..x, semicircleConvolutionDensity μ_N hμ_N hτ ξ) +
            (∫ s in τs..τ, if hs : 0 < s then
              -(semicircleSubordinationTransform μ_N hμ_N hs (x_star : ℂ)).re *
                semicircleConvolutionDensity μ_N hμ_N hs x_star else 0) -
           ((-∫ ξ in x_star..x, semicircleConvolutionDensity μ₀ hμ₀ hτ ξ) +
            (∫ s in τs..τ, if hs : 0 < s then
              -(semicircleSubordinationTransform μ₀ hμ₀ hs (x_star : ℂ)).re *
                semicircleConvolutionDensity μ₀ hμ₀ hs x_star else 0))|
        ≤ |(-(∫ ξ in x_star..x, semicircleConvolutionDensity μ_N hμ_N hτ ξ)) -
            (-(∫ ξ in x_star..x, semicircleConvolutionDensity μ₀ hμ₀ hτ ξ))| +
          |(∫ s in τs..τ, if hs : 0 < s then
              -(semicircleSubordinationTransform μ_N hμ_N hs (x_star : ℂ)).re *
                semicircleConvolutionDensity μ_N hμ_N hs x_star else 0) -
           (∫ s in τs..τ, if hs : 0 < s then
              -(semicircleSubordinationTransform μ₀ hμ₀ hs (x_star : ℂ)).re *
                semicircleConvolutionDensity μ₀ hμ₀ hs x_star else 0)| := by
          rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring]
          exact abs_add_le _ _
      _ ≤ 18 * B * r_x' / (Real.pi * c₀ * N) + 216 * B ^ 2 * r_t' / (c₀ * N) := add_le_add hSpErr hTmErr
      _ = C_H / N := by dsimp only [C_H]; ring
  -- Step 6: Margin bounds for `y_star_N` and quantile inversion!
  have hMarginN : 4 * r_y_d * L⁻¹ ≤ y_star_N ∧ 4 * r_y_d * L⁻¹ ≤ 1 - y_star_N := by
    let ν_sN := semicircleFreeConvolutionMeasure μ_N hμ_N hτsPos
    haveI : IsFiniteMeasure ν_sN := isFiniteMeasure_semicircleFreeConvolutionMeasure μ_N hμ_N hτsPos hSuppN
    have hνUniv : ν_sN.real univ = 1 := by
      rw [measureReal_def, semicircleFreeConvolutionMeasure_univ μ_N hμ_N hτsPos hSuppN,
        measure_univ, ENNReal.toReal_one]
    have hStepMass (a b : ℝ) (hab' : a ≤ b)
        (hSub : Icc a b ⊆ Icc (x_star - r_x' * L⁻¹) (x_star + r_x' * L⁻¹)) :
        (2 * B)⁻¹ * (b - a) ≤ ν_sN.real (Ioi a) - ν_sN.real (Ioi b) := by
      have hUnion : Ioi a = Ioc a b ∪ Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab').symm
      have hDisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
      have hAdd : ν_sN.real (Ioi a) = ν_sN.real (Ioc a b) + ν_sN.real (Ioi b) := by
        rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
      have hIoc : ν_sN.real (Ioc a b) = ∫ ξ in a..b, semicircleConvolutionDensity μ_N hμ_N hτsPos ξ := by
        rw [intervalIntegral.integral_of_le hab']
        dsimp only [ν_sN, semicircleFreeConvolutionMeasure]
        rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
          ← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ_N hμ_N hτsPos ξ)
            (continuous_semicircleConvolutionDensity μ_N hμ_N hτsPos).aestronglyMeasurable]
      have hMono := intervalIntegral.integral_mono_on (μ := volume) hab'
        (continuous_const.intervalIntegrable a b)
        ((continuous_semicircleConvolutionDensity μ_N hμ_N hτsPos).intervalIntegrable a b)
        fun ξ hξ => (hSubComp τs ξ ⟨⟨by linarith [mul_pos hrt'Pos (inv_pos.mpr hLPos)],
          by linarith [mul_pos hrt'Pos (inv_pos.mpr hLPos)]⟩, hSub hξ⟩).2.2.2.2.2.2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hMono
      linarith
    have hLow : 4 * r_y_d * L⁻¹ ≤ (2 * B)⁻¹ * (r_x' * L⁻¹ / 2) := by
      have hry2 : r_y_d ≤ r_x' / (16 * B) := (min_le_right _ _).trans (min_le_right _ _)
      calc 4 * r_y_d * L⁻¹ ≤ 4 * (r_x' / (16 * B)) * L⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hry2 (by norm_num)) (inv_nonneg.mpr hLPos.le)
        _ = (2 * B)⁻¹ * (r_x' * L⁻¹ / 2) := by field_simp [hBPos.ne', hLPos.ne']; ring
    constructor
    · have h1 := hStepMass x_star (x_star + r_x' * L⁻¹ / 2) (by linarith [mul_pos hrx'Pos (inv_pos.mpr hLPos)])
        fun ξ hξ => ⟨by linarith [hξ.1, mul_pos hrx'Pos (inv_pos.mpr hLPos)],
                     by linarith [hξ.2, mul_pos hrx'Pos (inv_pos.mpr hLPos)]⟩
      have hNN : 0 ≤ ν_sN.real (Ioi (x_star + r_x' * L⁻¹ / 2)) := measureReal_nonneg
      dsimp only [y_star_N, ν_sN] at h1 hNN ⊢; linarith
    · have h1 := hStepMass (x_star - r_x' * L⁻¹ / 2) x_star (by linarith [mul_pos hrx'Pos (inv_pos.mpr hLPos)])
        fun ξ hξ => ⟨by linarith [hξ.1, mul_pos hrx'Pos (inv_pos.mpr hLPos)],
                     by linarith [hξ.2, mul_pos hrx'Pos (inv_pos.mpr hLPos)]⟩
      have hLe1 : ν_sN.real (Ioi (x_star - r_x' * L⁻¹ / 2)) ≤ 1 := by
        rw [← hνUniv]; exact measureReal_mono (subset_univ _)
      dsimp only [y_star_N, ν_sN] at h1 hLe1 ⊢; linarith
  -- Assemble all conclusions and prove the quantile comparison!
  refine ⟨x_dbm, Γ_N, hxNear, hDensCap, fun hτLo hτ => hΓSpec hτLo hτ, hMarginN.1, hMarginN.2, ?_⟩
  intro τ hτIn j hjN hjWin
  have hτLoc : τ ∈ Icc (τs - r_t' * L⁻¹) (τs + r_t' * L⁻¹) := by
    have hr1 : r_t_d ≤ r_t' := (min_le_right _ _).trans (min_le_left _ _)
    have hStep : r_t_d * L⁻¹ ≤ r_t' * L⁻¹ := mul_le_mul_of_nonneg_right hr1 (inv_nonneg.mpr hLPos.le)
    exact ⟨by linarith [hτIn.1], by linarith [hτIn.2]⟩
  have hτHalf : τs / 2 ≤ τ := by linarith [(hτLocPos τ hτLoc).1]
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hτHalf
  let Δt : ℝ := τ - τs
  let Δy : ℝ := ((j : ℝ) + 1 / 2) / N - y_star_N
  let y_j : ℝ := y_star + Δy
  let x_S : ℝ := S (τ, y_j)
  have hΔtBd : |Δt| ≤ r_t_d * L⁻¹ := abs_le.mpr ⟨by linarith [hτIn.1], by linarith [hτIn.2]⟩
  have hΔyBd : |Δy| ≤ r_y_d * L⁻¹ := hjWin
  have hΔt4 : |Δt| ≤ (r_t / 4) * L⁻¹ :=
    hΔtBd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hLPos.le))
  have hΔy4 : |Δy| ≤ (r_y / 4) * L⁻¹ :=
    hΔyBd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hLPos.le))
  -- Use `hSRay1` + MVT on `[0, 1]` to get `|x_S - x_star| ≤ r_x' * L⁻¹ / 2`!
  have hxSClose : |x_S - x_star| ≤ r_x' * L⁻¹ / 2 := by
    let φ (t : ℝ) : ℝ := S (τs + t * Δt, y_star + t * Δy)
    have hφDiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ t := fun t ht => by
      have hpIn : (τs + t * Δt, y_star + t * Δy) ∈ Ω_S := by
        have ht1 : |t * Δt| ≤ (r_t / 4) * L⁻¹ := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hΔt4
        have hy1 : |t * Δy| ≤ (r_y / 4) * L⁻¹ := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hΔy4
        exact ⟨⟨by linarith [(abs_le.mp ht1).1, mul_pos hrt (inv_pos.mpr hLPos)],
                by linarith [(abs_le.mp ht1).2, mul_pos hrt (inv_pos.mpr hLPos)]⟩,
               ⟨by linarith [(abs_le.mp hy1).1, mul_pos hry (inv_pos.mpr hLPos)],
                by linarith [(abs_le.mp hy1).2, mul_pos hry (inv_pos.mpr hLPos)]⟩⟩
      have hLine : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => (τs + s * Δt, y_star + s * Δy)) t :=
        (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).prodMk
          (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
      have hCD : ContDiffAt ℝ (⊤ : ℕ∞) (S ∘ fun s : ℝ => (τs + s * Δt, y_star + s * Δy)) t :=
        (hSCD.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpIn)).comp t hLine
      exact hCD.differentiableAt (by simp)
    have hMVT := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := φ) hφDiff
      (fun t ht => by
        rw [Real.norm_eq_abs]
        have h1 := hSRay1 Δt Δy hΔt4 hΔy4 t ht
        rwa [iteratedDeriv_one] at h1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hφ0 : φ 0 = x_star := by dsimp only [φ]; simp [hS0]
    have hφ1 : φ 1 = x_S := by dsimp only [φ, x_S, Δt, y_j]; congr 1; ext <;> ring
    rw [hφ0, hφ1, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hMVT
    have hMax : max |Δt| |Δy| ≤ (r_x' / (2 * C_S)) * L⁻¹ := by
      have h1 : r_t_d ≤ r_x' / (2 * C_S) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : r_y_d ≤ r_x' / (2 * C_S) := (min_le_right _ _).trans (min_le_left _ _)
      exact max_le (hΔtBd.trans (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hLPos.le)))
        (hΔyBd.trans (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hLPos.le)))
    calc |x_S - x_star| ≤ C_S * L⁻¹ * (L * max |Δt| |Δy|) := hMVT
      _ = C_S * max |Δt| |Δy| := by field_simp [hLPos.ne']
      _ ≤ C_S * ((r_x' / (2 * C_S)) * L⁻¹) := mul_le_mul_of_nonneg_left hMax hCS.le
      _ = r_x' * L⁻¹ / 2 := by field_simp [hCS.ne']
  -- Compare `H_N(τ, x_S)` with `H_N(τ, Γ_N τ j)` and invert using `ρ_N ≥ (2 * B)⁻¹`!
  have hpSIn : (τ, y_j) ∈ Ω_S := by
    exact ⟨⟨by linarith [(abs_le.mp hΔt4).1, mul_pos hrt (inv_pos.mpr hLPos)],
            by linarith [(abs_le.mp hΔt4).2, mul_pos hrt (inv_pos.mpr hLPos)]⟩,
           ⟨by linarith [(abs_le.mp hΔy4).1, mul_pos hry (inv_pos.mpr hLPos)],
            by linarith [(abs_le.mp hΔy4).2, mul_pos hry (inv_pos.mpr hLPos)]⟩⟩
  have hH0xS : (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτ).real (Ioi x_S) = y_j :=
    hSTail (τ, y_j) hpSIn hτ
  have hHNΓ : (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi (Γ_N τ j)) = ((j : ℝ) + 1 / 2) / N :=
    (hΓSpec hτHalf hτ).1 j hjN
  have hDiffTail : |(semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi x_S) -
      (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi (Γ_N τ j))| ≤ C_H / N := by
    have hxSInLoc : (τ, x_S) ∈ Ω_loc :=
      ⟨hτLoc, ⟨by linarith [(abs_le.mp hxSClose).1, mul_pos hrx'Pos (inv_pos.mpr hLPos)],
               by linarith [(abs_le.mp hxSClose).2, mul_pos hrx'Pos (inv_pos.mpr hLPos)]⟩⟩
    have hTC := hTailComp τ x_S hxSInLoc
    dsimp only at hTC
    rw [hH0xS] at hTC
    have hEq : ((semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi x_S) - y_star_N) - (y_j - y_star) =
        (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi x_S) -
        (semicircleFreeConvolutionMeasure μ_N hμ_N hτ).real (Ioi (Γ_N τ j)) := by
      rw [hHNΓ]; dsimp only [y_j, Δy]; ring
    rwa [hEq] at hTC
  let δ : ℝ := C_disc / N
  have hδPos : 0 < δ := div_pos hCdiscPos hNPos
  have hδLe : δ ≤ r_x' * L⁻¹ / 2 := by
    dsimp only [δ, C_disc]
    have h1 := (div_le_iff₀ hrx'Pos).mp hN3
    rw [div_le_div_iff₀ hNPos (by norm_num)]
    calc 4 * B * C_H * 2 = (8 * B * C_H * L) * L⁻¹ := by field_simp [hLPos.ne']; ring
      _ ≤ (N * r_x') * L⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hLPos.le)
      _ = r_x' * L⁻¹ * N := by ring
  let ν_N := semicircleFreeConvolutionMeasure μ_N hμ_N hτ
  haveI : IsFiniteMeasure ν_N := isFiniteMeasure_semicircleFreeConvolutionMeasure μ_N hμ_N hτ hSuppN
  have hDrop (u v : ℝ) (huv : u ≤ v)
      (hSub : Icc u v ⊆ Icc (x_star - r_x' * L⁻¹) (x_star + r_x' * L⁻¹)) :
      (2 * B)⁻¹ * (v - u) ≤ ν_N.real (Ioi u) - ν_N.real (Ioi v) := by
    have hUnion : Ioi u = Ioc u v ∪ Ioi v := (Set.Ioc_union_Ioi_eq_Ioi huv).symm
    have hDisj : Disjoint (Ioc u v) (Ioi v) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
    have hAdd : ν_N.real (Ioi u) = ν_N.real (Ioc u v) + ν_N.real (Ioi v) := by
      rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
    have hIoc : ν_N.real (Ioc u v) = ∫ ξ in u..v, semicircleConvolutionDensity μ_N hμ_N hτ ξ := by
      rw [intervalIntegral.integral_of_le huv]
      dsimp only [ν_N, semicircleFreeConvolutionMeasure]
      rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
        ← integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ_N hμ_N hτ ξ)
          (continuous_semicircleConvolutionDensity μ_N hμ_N hτ).aestronglyMeasurable]
    have hMono := intervalIntegral.integral_mono_on (μ := volume) huv
      (continuous_const.intervalIntegrable u v)
      ((continuous_semicircleConvolutionDensity μ_N hμ_N hτ).intervalIntegrable u v)
      fun ξ hξ => (hSubComp τ ξ ⟨hτLoc, hSub hξ⟩).2.2.2.2.2.2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hMono
    linarith
  have hDropEq : (2 * B)⁻¹ * δ = 2 * (C_H / N) := by
    dsimp only [δ, C_disc]; field_simp [hBPos.ne', hNPos.ne']; ring
  have hCHdivPos : 0 < C_H / N := div_pos hCHPos hNPos
  change |Γ_N τ j - x_S| ≤ δ
  rw [abs_le]
  constructor
  · by_contra hLt; push_neg at hLt
    have h1 := hDrop (x_S - δ) x_S (by linarith) fun ξ hξ =>
      ⟨by linarith [hξ.1, (abs_le.mp hxSClose).1, hδLe],
       by linarith [hξ.2, (abs_le.mp hxSClose).2, mul_pos hrx'Pos (inv_pos.mpr hLPos)]⟩
    have hMono : ν_N.real (Ioi (x_S - δ)) ≤ ν_N.real (Ioi (Γ_N τ j)) :=
      measureReal_mono (Set.Ioi_subset_Ioi (by linarith))
    have hSub : x_S - (x_S - δ) = δ := by ring
    rw [hSub, hDropEq] at h1
    dsimp only [ν_N] at h1 hMono
    linarith [(abs_le.mp hDiffTail).1]
  · by_contra hGt; push_neg at hGt
    have h1 := hDrop x_S (x_S + δ) (by linarith) fun ξ hξ =>
      ⟨by linarith [hξ.1, (abs_le.mp hxSClose).1, mul_pos hrx'Pos (inv_pos.mpr hLPos)],
       by linarith [hξ.2, (abs_le.mp hxSClose).2, hδLe]⟩
    have hMono : ν_N.real (Ioi (Γ_N τ j)) ≤ ν_N.real (Ioi (x_S + δ)) :=
      measureReal_mono (Set.Ioi_subset_Ioi (by linarith))
    have hSub : x_S + δ - x_S = δ := by ring
    rw [hSub, hDropEq] at h1
    dsimp only [ν_N] at h1 hMono
    linarith [(abs_le.mp hDiffTail).2]

end

end AggarwalHuang

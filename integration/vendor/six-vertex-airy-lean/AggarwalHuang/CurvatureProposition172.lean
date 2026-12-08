import AggarwalHuang.CurvatureIterationSteps
import AggarwalHuang.CurvatureFinalTolerance
import AggarwalHuang.CurvatureTerminalTrace
import AggarwalHuang.CurvatureDerivativeAccumulation
import AggarwalHuang.CurvatureIterationProbability
import AggarwalHuang.CurvatureLocalReduction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 17.2 (`HasNormalizedLocalBridgeCurvature`)

This module completes Pillar 3 and discharges the final remaining hypothesis
`HasNormalizedLocalBridgeCurvature` of `strongCharacterization_of_continuumAndLocalProfileEstimates`
in `AggarwalHuang.CharacterizationSmallSupportCompleted`:

1. **Part 1 (Deterministic Finite-Net Selector, Grid-to-Continuum Interpolation, & PDE Zooming):**
   - `exists_measurable_net_selector`: extracts a finite measurable partition `selectNet` of bounded
     spatial-profile neighborhoods using `exists_spatialProfile_finite_net`, enabling completely
     union-bound-free disintegration over finite history trees.
   - `grid_to_interval_diff_bound`: converts discrete rank-grid closeness at spacing `(w * n)⁻¹`
     into uniform `C⁰` closeness on `[-5/4, 5/4]`.
   - `zoom_pde_step_props`: transports `C^{40}` regularity, elliptic PDE, gradient/curvature drift,
     and exact `inverseHeightSecondT` scaling across `F_k → G_{k+1}(p) = r_k * F_k(p / r_k)`.
   - `exists_exp_forgetting_threshold`: proves `c_bar⁻¹ * exp(-c_bar * δ₀^{-1/80}) ≤ η` for
     `η ∈ (0, η₀)` and `δ₀ ≤ 2 √η` via `Real.pow_div_factorial_le_exp`.
2. **Part 2 (Recursive Disjoint-History Iteration & Proof of `HasNormalizedLocalBridgeCurvature`):**
   - Constructs the recursive PDE history tree `(F_k, F_k^+, F_k^-)` on scales `k = 0, ..., K`.
   - Applies `measure_compl_curvatureIteration_le`, `normalizedCurvatureProfile_fullBlock_concentration`,
     and `curvatureStep_oneBox_concentration` to obtain `V L (P' (K + 1))ᶜ ≤ n^{-15}`.
   - Extracts the terminal `C²` parabolic approximant via `curvatureLocalApproximation_of_terminalTrace`
     and `exists_curvatureFinal_tolerance_budget`, proving `hasNormalizedLocalBridgeCurvature`.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set TopologicalSpace
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### Part 1: Deterministic Net Selector, Grid Interpolation, Zoom Transfer, & Thresholds -/

/-- **Deterministic Measurable Finite-Net Selector:**
For any `m : ℕ`, `B, R : ℝ`, and `ε > 0`, there exists a finite index set `Fin M_net`, profiles
`gNet : Fin M_net → ℝ → ℝ` in `spatialProfileClass B`, and a deterministic selector
`sel : (Fin (m + 1) → ℝ) → Option (Fin M_net)` such that:
1. For each `r : Fin M_net`, `{v | sel v = some r}` is measurable.
2. Whenever `sel v = some r`, `|v i - gNet r ((i + 1) / (m + 1))| ≤ 2 * ε` for all `i`.
3. Whenever `∃ g, spatialProfileClass B g ∧ ∀ i, |v i - g ((i + 1) / (m + 1))| ≤ ε` and
   `∀ i, |v i| ≤ R - ε`, `sel v` is `some r` for some `r : Fin M_net`. -/
theorem exists_measurable_net_selector (m : ℕ) (B R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M_net : ℕ) (gNet : Fin M_net → ℝ → ℝ)
      (sel : (Fin (m + 1) → ℝ) → Option (Fin M_net)),
      (∀ r : Fin M_net, spatialProfileClass B (gNet r)) ∧
      (∀ r : Fin M_net, MeasurableSet {v : Fin (m + 1) → ℝ | sel v = some r}) ∧
      (∀ v r, sel v = some r → ∀ i : Fin (m + 1),
        |v i - gNet r (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))| ≤ 2 * ε) ∧
      (∀ v : Fin (m + 1) → ℝ,
        (∀ i : Fin (m + 1), |v i| ≤ R - ε) →
        (∃ g : ℝ → ℝ, spatialProfileClass B g ∧
          ∀ i : Fin (m + 1), |v i - g (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))| ≤ ε) →
        ∃ r : Fin M_net, sel v = some r) := by
  classical
  obtain ⟨Net, hNetMem, hNetCov⟩ := exists_spatialProfile_finite_net m B R hε
  let M_net : ℕ := Net.card
  let e : Fin M_net ≃ {u // u ∈ Net} := (Fintype.equivFinOfCardEq (Fintype.card_coe Net)).symm
  have hExG (r : Fin M_net) : ∃ g : ℝ → ℝ, spatialProfileClass B g ∧
      ∀ i : Fin (m + 1), (e r).val i = g (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) := by
    obtain ⟨g, hg, hEq⟩ := hNetMem (e r).val (e r).property
    exact ⟨g, hg, fun i => by simpa only [Nat.cast_add, Nat.cast_one] using hEq i⟩
  choose gNet hgNet hEqG using hExG
  let P (v : Fin (m + 1) → ℝ) (r : Fin M_net) : Prop :=
    ∀ i : Fin (m + 1), |v i - gNet r (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))| ≤ 2 * ε
  let sel (v : Fin (m + 1) → ℝ) : Option (Fin M_net) :=
    if h : ∃ r, P v r then some (Fin.find (P v) h) else none
  have hSelIff (v : Fin (m + 1) → ℝ) (r : Fin M_net) :
      sel v = some r ↔ P v r ∧ ∀ j < r, ¬ P v j := by
    by_cases h : ∃ j, P v j
    · simpa only [sel, dif_pos h, Option.some.injEq] using (Fin.find_eq_iff (i := r) h)
    · simp only [sel, dif_neg h, reduceCtorEq, false_iff]
      exact fun hr => h ⟨r, hr.1⟩
  have hPMeas (r : Fin M_net) : MeasurableSet {v : Fin (m + 1) → ℝ | P v r} := by
    have hEq : {v : Fin (m + 1) → ℝ | P v r} =
        ⋂ i : Fin (m + 1), {v : Fin (m + 1) → ℝ |
          |v i - gNet r (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))| ≤ 2 * ε} := by
      ext v; simp [P]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const).measurableSet
  refine ⟨M_net, gNet, sel, hgNet, fun r => ?_, fun v r hSel => ?_, fun v hvR ⟨g, hg, hvg⟩ => ?_⟩
  · have hEq : {v : Fin (m + 1) → ℝ | sel v = some r} =
        {v | P v r} ∩ ⋂ (r' : Fin M_net) (_ : r' < r), {v | P v r'}ᶜ := by
      ext v
      simpa only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff] using hSelIff v r
    rw [hEq]
    exact (hPMeas r).inter (MeasurableSet.iInter fun r' => MeasurableSet.iInter fun _ => (hPMeas r').compl)
  · exact ((hSelIff v r).mp hSel).1
  · let w : Fin (m + 1) → ℝ := fun i => g (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ))
    have hwMem : w ∈ spatialProfileVectors m B :=
      ⟨g, hg, fun i => by dsimp only [w]; simp only [Nat.cast_add, Nat.cast_one]⟩
    have hwR (i : Fin (m + 1)) : |w i| ≤ R := by
      have h1 := abs_sub_le (w i) (v i) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at h1
      linarith [h1, hvg i, hvR i]
    obtain ⟨u, huNet, hwu⟩ := hNetCov w hwMem hwR
    let r0 : Fin M_net := e.symm ⟨u, huNet⟩
    have hPr0 : P v r0 := fun i => by
      have huEq : gNet r0 (((i.val : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) = u i := by
        rw [← hEqG r0 i]; simp [r0]
      rw [huEq]
      have hTri := abs_sub_le (v i) (w i) (u i)
      linarith [hTri, hvg i, hwu i]
    have hExists : ∃ r, P v r := ⟨r0, hPr0⟩
    exact ⟨Fin.find (P v) hExists, dif_pos hExists⟩

/-- **Grid-to-Interval Lipschitz Interpolation:**
If `g` and `G` are `C¹` on open sets containing `[-5/4, 5/4]` with `|g'| ≤ M₁`, `|G'| ≤ M₂`,
`w > 0`, `x₀ = (j + 1) / n`, and `|g(y_i) - G(y_i)| ≤ E` at every integer grid point
`y_i = (i - j) / (w * n) ∈ [-5/4, 5/4]` (`i : Fin n`), provided `(j - ⌊(5/4) * w * n⌋₊ ≥ 1)` and
`j + ⌊(5/4) * w * n⌋₊ + 1 < n`, then `|g y - G y| ≤ E + (M₁ + M₂) / (w * n)` for ALL
`y ∈ [-5/4, 5/4]`. -/
lemma grid_to_interval_diff_bound {n : ℕ} {j : Fin n} {w M₁ M₂ E : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hjLo : (5 / 4 : ℝ) * w * (n : ℝ) + 2 ≤ (j.val : ℝ))
    (hjHi : (j.val : ℝ) + (5 / 4 : ℝ) * w * (n : ℝ) + 2 ≤ (n : ℝ))
    {g G : ℝ → ℝ}
    (hgD : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), HasDerivWithinAt g (deriv g y) (Icc (-(5 / 4 : ℝ)) (5 / 4)) y ∧ |deriv g y| ≤ M₁)
    (hGD : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), HasDerivWithinAt G (deriv G y) (Icc (-(5 / 4 : ℝ)) (5 / 4)) y ∧ |deriv G y| ≤ M₂)
    (hGrid : ∀ i : Fin n,
      let y_i : ℝ := (((i.val : ℝ) - (j.val : ℝ)) / (w * (n : ℝ)))
      y_i ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) → |g y_i - G y_i| ≤ E) :
    ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |g y - G y| ≤ E + (M₁ + M₂) / (w * (n : ℝ)) := by
  intro y hy
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hwnPos : 0 < w * (n : ℝ) := mul_pos hw hnPos
  -- Pick integer `k_int` closest to `j + y * (w * n)` staying inside `[-(5/4) * w * n, (5/4) * w * n]`!
  let z : ℝ := (j.val : ℝ) + y * (w * (n : ℝ))
  let k_nat : ℕ := if y ≤ 0 then ⌈z⌉₊ else ⌊z⌋₊
  have hzPos : 1 ≤ z := by
    have h1 : -(5 / 4 : ℝ) * (w * (n : ℝ)) ≤ y * (w * (n : ℝ)) := mul_le_mul_of_nonneg_right hy.1 hwnPos.le
    dsimp only [z]; linarith
  have hkLtN : k_nat < n := by
    have hzHi : z ≤ (n : ℝ) - 2 := by
      have h1 : y * (w * (n : ℝ)) ≤ (5 / 4 : ℝ) * (w * (n : ℝ)) := mul_le_mul_of_nonneg_right hy.2 hwnPos.le
      dsimp only [z]; linarith
    dsimp only [k_nat]
    split_ifs
    · have hC : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
      have hLt : (⌈z⌉₊ : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast hLt
    · have hF : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
      have hLt : (⌊z⌋₊ : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast hLt
  let i₀ : Fin n := ⟨k_nat, hkLtN⟩
  let y₀ : ℝ := ((i₀.val : ℝ) - (j.val : ℝ)) / (w * (n : ℝ))
  have hy0Dist : |y - y₀| ≤ 1 / (w * (n : ℝ)) := by
    have hDiff : y - y₀ = (z - (k_nat : ℝ)) / (w * (n : ℝ)) := by
      dsimp only [y₀, i₀, z]; field_simp [hwnPos.ne']; ring
    rw [hDiff, abs_div, abs_of_pos hwnPos]
    refine div_le_div_of_nonneg_right ?_ hwnPos.le
    dsimp only [k_nat]
    split_ifs
    · have h1 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
      have h2 : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
      have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy0In : y₀ ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) := by
    dsimp only [y₀, i₀, k_nat]
    split_ifs with hyNonpos
    · have h1 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
      have h2 : (⌈z⌉₊ : ℝ) ≤ (j.val : ℝ) := by
        have hzj : z ≤ (j.val : ℝ) := by
          have : y * (w * (n : ℝ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hyNonpos hwnPos.le
          dsimp only [z]; linarith
        exact_mod_cast Nat.ceil_le.mpr hzj
      constructor
      · rw [le_div_iff₀ hwnPos]
        have : -(5 / 4 : ℝ) * (w * (n : ℝ)) ≤ y * (w * (n : ℝ)) := mul_le_mul_of_nonneg_right hy.1 hwnPos.le
        dsimp only [z] at h1; linarith
      · rw [div_le_iff₀ hwnPos]; linarith [hwnPos]
    · push_neg at hyNonpos
      have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
      have h2 : (j.val : ℝ) ≤ (⌊z⌋₊ : ℝ) := by
        have hzj : (j.val : ℝ) ≤ z := by
          have : 0 ≤ y * (w * (n : ℝ)) := mul_nonneg hyNonpos.le hwnPos.le
          dsimp only [z]; linarith
        exact_mod_cast Nat.le_floor hzj
      constructor
      · rw [le_div_iff₀ hwnPos]; linarith [hwnPos]
      · rw [div_le_iff₀ hwnPos]
        have : y * (w * (n : ℝ)) ≤ (5 / 4 : ℝ) * (w * (n : ℝ)) := mul_le_mul_of_nonneg_right hy.2 hwnPos.le
        dsimp only [z] at h1; linarith
  have hDiffDeriv : ∀ x ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
      HasDerivWithinAt (fun t => g t - G t) (deriv g x - deriv G x) (Icc (-(5 / 4 : ℝ)) (5 / 4)) x :=
    fun x hx => (hgD x hx).1.sub (hGD x hx).1
  have hDiffNorm : ∀ x ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), ‖deriv g x - deriv G x‖ ≤ M₁ + M₂ := fun x hx => by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hgD x hx).2 (hGD x hx).2)
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDiffDeriv hDiffNorm
    (convex_Icc _ _) hy0In hy
  simp only [Real.norm_eq_abs] at hMVT
  have hStep : |(g y - G y) - (g y₀ - G y₀)| ≤ (M₁ + M₂) / (w * (n : ℝ)) := by
    calc |(g y - G y) - (g y₀ - G y₀)| ≤ (M₁ + M₂) * |y - y₀| := hMVT
      _ ≤ (M₁ + M₂) * (1 / (w * (n : ℝ))) := mul_le_mul_of_nonneg_left hy0Dist (by linarith)
      _ = (M₁ + M₂) / (w * (n : ℝ)) := by ring
  have hBase := hGrid i₀ hy0In
  have hTri := abs_add_le ((g y - G y) - (g y₀ - G y₀)) (g y₀ - G y₀)
  rw [sub_add_cancel] at hTri
  linarith

set_option maxHeartbeats 1600000 in
private lemma inverseHeight_rescale_derivs_cp172 {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {t₀ y₀ s : ℝ} (hs : 0 < s)
    (hMaps : MapsTo (fun q : ℝ × ℝ => (t₀ + s * q.1, y₀ + s * q.2)) V U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (q : ℝ × ℝ) (hq : q ∈ V) :
    let Φ (r : ℝ × ℝ) : ℝ × ℝ := (t₀ + s * r.1, y₀ + s * r.2)
    let H (r : ℝ × ℝ) : ℝ := s⁻¹ * F (Φ r)
    inverseHeightPartialY H q = inverseHeightPartialY F (Φ q) ∧
    inverseHeightSecondT H q = s * inverseHeightSecondT F (Φ q) ∧
    inverseHeightSecondY H q = s * inverseHeightSecondY F (Φ q) ∧
    fderiv ℝ H q (1, 0) = fderiv ℝ F (Φ q) (1, 0) := by
  intro Φ H
  have hΦCD : ContDiff ℝ 2 Φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hHCD : ContDiffOn ℝ 2 H V := contDiffOn_const.mul (hF.comp hΦCD.contDiffOn hMaps)
  have hHy : inverseHeightPartialY H q = inverseHeightPartialY F (Φ q) := by
    change deriv (fun y => s⁻¹ * F (t₀ + s * q.1, y₀ + s * y)) q.2 = _
    have hD1CD : ContDiffAt ℝ 2 (fun y : ℝ => F (t₀ + s * q.1, y)) (y₀ + s * q.2) :=
      (hF.contDiffAt (hU.mem_nhds (hMaps hq))).comp (y₀ + s * q.2) (contDiffAt_const.prodMk contDiffAt_id)
    have hD1 : HasDerivAt (fun y => F (t₀ + s * q.1, y)) (inverseHeightPartialY F (Φ q)) (y₀ + s * q.2) :=
      (hD1CD.differentiableAt (by norm_num)).hasDerivAt
    have hComp := (hD1.comp q.2 (((hasDerivAt_id' q.2).const_mul s).const_add y₀)).const_mul s⁻¹
    change HasDerivAt (fun y : ℝ => s⁻¹ * F (t₀ + s * q.1, y₀ + s * y)) _ q.2 at hComp
    rw [hComp.deriv]; field_simp [hs.ne']
  have hHyy : inverseHeightSecondY H q = s * inverseHeightSecondY F (Φ q) := by
    change deriv (deriv (fun y => H (q.1, y))) q.2 = _
    have hOpenY : IsOpen {y : ℝ | (q.1, y) ∈ V} := hV.preimage (continuous_const.prodMk continuous_id)
    have hEv : deriv (fun y => H (q.1, y)) =ᶠ[𝓝 q.2] fun y => inverseHeightPartialY F (t₀ + s * q.1, y₀ + s * y) := by
      filter_upwards [hOpenY.mem_nhds hq] with y hy
      have hD1CD : ContDiffAt ℝ 2 (fun z : ℝ => F (t₀ + s * q.1, z)) (y₀ + s * y) :=
        (hF.contDiffAt (hU.mem_nhds (hMaps hy))).comp (y₀ + s * y) (contDiffAt_const.prodMk contDiffAt_id)
      have hD1 : HasDerivAt (fun z => F (t₀ + s * q.1, z)) (inverseHeightPartialY F (t₀ + s * q.1, y₀ + s * y)) (y₀ + s * y) :=
        (hD1CD.differentiableAt (by norm_num)).hasDerivAt
      have hComp := (hD1.comp y (((hasDerivAt_id' y).const_mul s).const_add y₀)).const_mul s⁻¹
      change HasDerivAt (fun z : ℝ => H (q.1, z)) _ y at hComp
      rw [hComp.deriv]; field_simp [hs.ne']
    rw [hEv.deriv_eq]
    have hOpenFY : IsOpen {y : ℝ | (t₀ + s * q.1, y) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
    have hFSliceY : ContDiffOn ℝ 2 (fun y => F (t₀ + s * q.1, y)) {y : ℝ | (t₀ + s * q.1, y) ∈ U} :=
      hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => hy
    have hD2 : HasDerivAt (fun y => inverseHeightPartialY F (t₀ + s * q.1, y)) (inverseHeightSecondY F (Φ q)) (y₀ + s * q.2) :=
      (((hFSliceY.deriv_of_isOpen hOpenFY (by norm_num)).contDiffAt (hOpenFY.mem_nhds (hMaps hq))).differentiableAt one_ne_zero).hasDerivAt
    have hComp2 := hD2.comp q.2 (((hasDerivAt_id' q.2).const_mul s).const_add y₀)
    change HasDerivAt (fun y : ℝ => inverseHeightPartialY F (t₀ + s * q.1, y₀ + s * y)) _ q.2 at hComp2
    rw [hComp2.deriv]; ring
  have hHtt : inverseHeightSecondT H q = s * inverseHeightSecondT F (Φ q) := by
    change deriv (deriv (fun t => H (t, q.2))) q.1 = _
    have hOpenT : IsOpen {t : ℝ | (t, q.2) ∈ V} := hV.preimage (continuous_id.prodMk continuous_const)
    have hEv : deriv (fun t => H (t, q.2)) =ᶠ[𝓝 q.1] fun t => deriv (fun r => F (r, y₀ + s * q.2)) (t₀ + s * t) := by
      filter_upwards [hOpenT.mem_nhds hq] with t ht
      have hD1CD : ContDiffAt ℝ 2 (fun r : ℝ => F (r, y₀ + s * q.2)) (t₀ + s * t) :=
        (hF.contDiffAt (hU.mem_nhds (hMaps ht))).comp (t₀ + s * t) (contDiffAt_id.prodMk contDiffAt_const)
      have hD1 : HasDerivAt (fun r => F (r, y₀ + s * q.2))
          (deriv (fun r => F (r, y₀ + s * q.2)) (t₀ + s * t)) (t₀ + s * t) :=
        (hD1CD.differentiableAt (by norm_num)).hasDerivAt
      have hComp := (hD1.comp t (((hasDerivAt_id' t).const_mul s).const_add t₀)).const_mul s⁻¹
      change HasDerivAt (fun r : ℝ => H (r, q.2)) _ t at hComp
      rw [hComp.deriv]; field_simp [hs.ne']
    rw [hEv.deriv_eq]
    have hOpenFT : IsOpen {r : ℝ | (r, y₀ + s * q.2) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
    have hFSliceT : ContDiffOn ℝ 2 (fun r => F (r, y₀ + s * q.2)) {r : ℝ | (r, y₀ + s * q.2) ∈ U} :=
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hr => hr
    have hD2 : HasDerivAt (fun r => deriv (fun u => F (u, y₀ + s * q.2)) r) (inverseHeightSecondT F (Φ q)) (t₀ + s * q.1) :=
      (((hFSliceT.deriv_of_isOpen hOpenFT (by norm_num)).contDiffAt (hOpenFT.mem_nhds (hMaps hq))).differentiableAt one_ne_zero).hasDerivAt
    have hComp2 := hD2.comp q.1 (((hasDerivAt_id' q.1).const_mul s).const_add t₀)
    change HasDerivAt (fun t : ℝ => deriv (fun r => F (r, y₀ + s * q.2)) (t₀ + s * t)) _ q.1 at hComp2
    rw [hComp2.deriv]; ring
  have hHt : fderiv ℝ H q (1, 0) = fderiv ℝ F (Φ q) (1, 0) := by
    have hLineV : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hLineU : HasDerivAt (fun r : ℝ => (r, y₀ + s * q.2)) ((1 : ℝ), (0 : ℝ)) (t₀ + s * q.1) :=
      (hasDerivAt_id' (t₀ + s * q.1)).prodMk (hasDerivAt_const (t₀ + s * q.1) (y₀ + s * q.2))
    have hDH := ((hHCD.contDiffAt (hV.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 hLineV
    change HasDerivAt (fun t : ℝ => H (t, q.2)) (fderiv ℝ H q (1, 0)) q.1 at hDH
    have hDF := ((hF.contDiffAt (hU.mem_nhds (hMaps hq))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (t₀ + s * q.1) hLineU
    change HasDerivAt (fun r : ℝ => F (r, y₀ + s * q.2)) (fderiv ℝ F (Φ q) (1, 0)) (t₀ + s * q.1) at hDF
    have hLin : HasDerivAt (fun t : ℝ => t₀ + s * t) s q.1 := by
      simpa only [mul_one] using ((hasDerivAt_id' q.1).const_mul s).const_add t₀
    have hComp : HasDerivAt (fun t : ℝ => H (t, q.2))
        (s⁻¹ * (fderiv ℝ F (Φ q) (1, 0) * s)) q.1 := by
      simpa only [H, Φ, Function.comp_apply] using! (hDF.comp q.1 hLin).const_mul s⁻¹
    have hEq := hDH.unique hComp
    rw [hEq]; field_simp [hs.ne']
  exact ⟨hHy, hHtt, hHyy, hHt⟩

/-- **PDE Zoom Transfer Lemma:**
If `F` is `C^{40}` and solves `SatisfiesInverseHeightEquation F` on
`Ω_int = Ioo (-(1/(4*L_prev))) (1/(4*L_prev)) ×ˢ Ioo (-3/8) (3/8)` with `-F_y ∈ [c_lo, c_hi]`,
`|F_t| ≤ M_t`, `|F_yy| ≤ M_yy`, and `‖D^k F‖ ≤ M_G * L_prev^{k-1}` (`1 ≤ k ≤ 40`), and we zoom by
`r ∈ [7/2, 9/2]` to `G(p) := r * F(p.1 / r, p.2 / r)` with `L_prev ≤ L_next`, then `G` satisfies
ALL reference-solution hypotheses of `exists_curvatureStep_pde_triple` on
`Ω_zoom = (fun p => (p.1 / r, p.2 / r)) ⁻¹' Ω_int ⊇ [-1/(2*L_next), 1/(2*L_next)] × [-5/4, 5/4]`
with the **EXACT SAME** `(c_lo, c_hi, M_t, M_yy, M_G)` (at `L_next`) and exact
`inverseHeightSecondT G (t, 0) = r⁻¹ * inverseHeightSecondT F (t / r, 0)`! -/
theorem zoom_pde_step_props {L_prev L_next r c_lo c_hi M_t M_yy M_G : ℝ}
    (hLprev : 1 ≤ L_prev) (hLle : L_prev ≤ L_next) (hrLo : 7 / 2 ≤ r) (_hrHi : r ≤ 9 / 2)
    (hMG : 0 ≤ M_G)
    {F : ℝ × ℝ → ℝ}
    (hFCD : ContDiffOn ℝ 40 F (Ioo (-(1 / (4 * L_prev))) (1 / (4 * L_prev)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)))
    (hFPDE : ∀ p ∈ Ioo (-(1 / (4 * L_prev))) (1 / (4 * L_prev)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
      SatisfiesInverseHeightEquation F p)
    (hFSlope : ∀ p ∈ Ioo (-(1 / (4 * L_prev))) (1 / (4 * L_prev)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
      c_lo ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ c_hi)
    (hFt : ∀ p ∈ Ioo (-(1 / (4 * L_prev))) (1 / (4 * L_prev)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
      |fderiv ℝ F p (1, 0)| ≤ M_t)
    (hFyy : ∀ p ∈ Ioo (-(1 / (4 * L_prev))) (1 / (4 * L_prev)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
      |inverseHeightSecondY F p| ≤ M_yy)
    (hFDeriv : ∀ k : ℕ, 1 ≤ k → k ≤ 40 →
      ∀ p ∈ Ioo (-(1 / (4 * L_prev))) (1 / (4 * L_prev)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
        ‖iteratedFDeriv ℝ k F p‖ ≤ M_G * L_prev ^ (k - 1)) :
    let Ω_int : Set (ℝ × ℝ) := Ioo (-(1 / (4 * L_prev))) (1 / (4 * L_prev)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)
    let Ω_G : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (r⁻¹ * p.1, r⁻¹ * p.2)) ⁻¹' Ω_int
    let G (p : ℝ × ℝ) : ℝ := r * F (r⁻¹ * p.1, r⁻¹ * p.2)
    let R_54 : Set (ℝ × ℝ) := Icc (-(1 / (2 * L_next))) (1 / (2 * L_next)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)
    IsOpen Ω_G ∧ R_54 ⊆ Ω_G ∧ ContDiffOn ℝ 40 G Ω_G ∧
    (∀ p ∈ Ω_G, SatisfiesInverseHeightEquation G p) ∧
    (∀ p ∈ Ω_G, c_lo ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ c_hi) ∧
    (∀ p ∈ Ω_G, |fderiv ℝ G p (1, 0)| ≤ M_t) ∧
    (∀ p ∈ Ω_G, |inverseHeightSecondY G p| ≤ M_yy) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Ω_G, ‖iteratedFDeriv ℝ k G p‖ ≤ M_G * L_next ^ (k - 1)) ∧
    (∀ p ∈ Ω_G, inverseHeightPartialY G p = inverseHeightPartialY F (r⁻¹ * p.1, r⁻¹ * p.2) ∧
      fderiv ℝ G p (1, 0) = fderiv ℝ F (r⁻¹ * p.1, r⁻¹ * p.2) (1, 0) ∧
      inverseHeightSecondT G p = r⁻¹ * inverseHeightSecondT F (r⁻¹ * p.1, r⁻¹ * p.2) ∧
      inverseHeightSecondY G p = r⁻¹ * inverseHeightSecondY F (r⁻¹ * p.1, r⁻¹ * p.2)) := by
  intro Ω_int Ω_G G R_54
  have hrPos : 0 < r := by linarith
  have hLprevPos : 0 < L_prev := by linarith
  have hLnextPos : 0 < L_next := by linarith
  have hΩintOpen : IsOpen Ω_int := isOpen_Ioo.prod isOpen_Ioo
  let φ (p : ℝ × ℝ) : ℝ × ℝ := (r⁻¹ * p.1, r⁻¹ * p.2)
  have hφCont : Continuous φ := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hΩGOpen : IsOpen Ω_G := hΩintOpen.preimage hφCont
  have hR54Sub : R_54 ⊆ Ω_G := fun p hp => by
    show (r⁻¹ * p.1, r⁻¹ * p.2) ∈ Ω_int
    have hT : r⁻¹ * (1 / (2 * L_next)) < 1 / (4 * L_prev) := by
      rw [one_div, one_div, ← mul_inv, inv_lt_inv₀ (by positivity) (by positivity)]
      nlinarith [hLprev, hLle, hrLo]
    have hY : r⁻¹ * (5 / 4 : ℝ) < 3 / 8 := by
      rw [inv_mul_lt_iff₀ hrPos]; linarith
    exact ⟨⟨by nlinarith [hp.1.1, inv_pos.mpr hrPos, hT], by nlinarith [hp.1.2, inv_pos.mpr hrPos, hT]⟩,
           ⟨by nlinarith [hp.2.1, inv_pos.mpr hrPos, hY], by nlinarith [hp.2.2, inv_pos.mpr hrPos, hY]⟩⟩
  have hφCD : ContDiff ℝ 40 φ := (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hGCD : ContDiffOn ℝ 40 G Ω_G := contDiffOn_const.mul (hFCD.comp hφCD.contDiffOn fun _ hp => hp)
  have hResc (p : ℝ × ℝ) (hp : p ∈ Ω_G) :=
    inverseHeight_rescale_derivs_cp172 hΩintOpen hΩGOpen (t₀ := 0) (y₀ := 0) (s := r⁻¹) (inv_pos.mpr hrPos)
      (fun q hq => by
        change φ q ∈ Ω_int at hq
        simpa only [zero_add, φ] using hq) (hFCD.of_le (by norm_num)) p hp
  have hEqG : (fun q : ℝ × ℝ => (r⁻¹)⁻¹ * F (0 + r⁻¹ * q.1, 0 + r⁻¹ * q.2)) = G := by
    funext q; simp only [inv_inv, zero_add, G]
  have hDerivs (p : ℝ × ℝ) (hp : p ∈ Ω_G) :
      inverseHeightPartialY G p = inverseHeightPartialY F (φ p) ∧
      fderiv ℝ G p (1, 0) = fderiv ℝ F (φ p) (1, 0) ∧
      inverseHeightSecondT G p = r⁻¹ * inverseHeightSecondT F (φ p) ∧
      inverseHeightSecondY G p = r⁻¹ * inverseHeightSecondY F (φ p) := by
    have ⟨h1, h2, h3, h4⟩ := hResc p hp
    rw [hEqG] at h1 h2 h3 h4
    simp only [zero_add] at h1 h2 h3 h4
    exact ⟨h1, h4, h2, h3⟩
  refine ⟨hΩGOpen, hR54Sub, hGCD,
    fun p hp => ?_,
    fun p hp => by rw [(hDerivs p hp).1]; exact hFSlope (φ p) hp,
    fun p hp => by rw [(hDerivs p hp).2.1]; exact hFt (φ p) hp,
    fun p hp => ?_,
    fun k hk1 hk40 p hp => ?_,
    hDerivs⟩
  · have ⟨h1, _, h2, h3⟩ := hDerivs p hp
    unfold SatisfiesInverseHeightEquation at *
    rw [h1, h2, h3]
    linear_combination r⁻¹ * hFPDE (φ p) hp
  · rw [(hDerivs p hp).2.2.2, abs_mul, abs_of_pos (inv_pos.mpr hrPos)]
    have hInvLe1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (mul_le_of_le_one_left (abs_nonneg _) hInvLe1).trans (hFyy (φ p) hp)
  · let S_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hSlinEq (q : ℝ × ℝ) : S_lin q = φ q := by ext <;> simp [φ, S_lin]
    have hPreOpen : IsOpen (S_lin ⁻¹' Ω_int) := hΩintOpen.preimage S_lin.continuous
    have hInS : S_lin p ∈ Ω_int := by rw [hSlinEq p]; exact hp
    have hAt : ContDiffAt ℝ k F (S_lin p) := (hFCD.of_le (by exact_mod_cast hk40)).contDiffAt (hΩintOpen.mem_nhds hInS)
    have hCompW := S_lin.iteratedFDerivWithin_comp_right (hFCD.of_le (by exact_mod_cast hk40))
      hΩintOpen.uniqueDiffOn hPreOpen.uniqueDiffOn hInS le_rfl
    rw [iteratedFDerivWithin_of_isOpen k hPreOpen hInS,
        iteratedFDerivWithin_of_isOpen k hΩintOpen hInS] at hCompW
    have hEqG2 : G = r • (F ∘ S_lin) := by
      funext q; change r * F (φ q) = r * F (S_lin q); rw [hSlinEq q]
    rw [hEqG2, iteratedFDeriv_const_smul_apply (hAt.comp p S_lin.contDiff.contDiffAt), hCompW,
      norm_smul, Real.norm_eq_abs, abs_of_pos hrPos]
    have hOp : ‖(iteratedFDeriv ℝ k F (S_lin p)).compContinuousLinearMap (fun _ => S_lin)‖ ≤
        (r⁻¹) ^ k * ‖iteratedFDeriv ℝ k F (S_lin p)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have hN (j : Fin k) : ‖S_lin (v j)‖ = r⁻¹ * ‖v j‖ := by
        simp only [S_lin, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrPos)]
      simp_rw [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      linarith
    have hNormF : ‖iteratedFDeriv ℝ k F (S_lin p)‖ ≤ M_G * L_prev ^ (k - 1) := hFDeriv k hk1 hk40 (S_lin p) hInS
    have hPowR : r * (r⁻¹) ^ k ≤ 1 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hrPos.ne', one_mul]
      exact pow_le_one₀ (inv_nonneg.mpr hrPos.le) (inv_le_one_of_one_le₀ (by linarith))
    have hPowL : L_prev ^ (k - 1) ≤ L_next ^ (k - 1) := pow_le_pow_left₀ hLprevPos.le hLle _
    calc r * ‖(iteratedFDeriv ℝ k F (S_lin p)).compContinuousLinearMap (fun _ => S_lin)‖
        ≤ r * ((r⁻¹) ^ k * (M_G * L_prev ^ (k - 1))) :=
          mul_le_mul_of_nonneg_left (hOp.trans (mul_le_mul_of_nonneg_left hNormF (by positivity))) hrPos.le
      _ = (r * (r⁻¹) ^ k) * (M_G * L_prev ^ (k - 1)) := by ring
      _ ≤ 1 * (M_G * L_next ^ (k - 1)) :=
          mul_le_mul hPowR (mul_le_mul_of_nonneg_left hPowL hMG) (by positivity) zero_le_one
      _ = M_G * L_next ^ (k - 1) := one_mul _

set_option maxRecDepth 4096 in
/-- **Elementary Exponential-vs-Polynomial Forgetting Threshold:**
For any `c_bar > 0`, there exists `η₀ ∈ (0, 1)` such that for all `η ∈ (0, η₀)` and
`δ₀ ∈ [√η, 2 √η]`, `c_bar⁻¹ * exp(-c_bar * δ₀^{-1/80}) ≤ η`. -/
lemma exists_exp_forgetting_threshold {c_bar : ℝ} (hc : 0 < c_bar) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧
      ∀ {η δ₀ : ℝ}, η ∈ Ioo (0 : ℝ) η₀ → Real.sqrt η ≤ δ₀ → δ₀ ≤ 2 * Real.sqrt η →
        c_bar⁻¹ * Real.exp (-c_bar * δ₀ ^ (-(1 / 80 : ℝ))) ≤ η := by
  -- Use `x ^ 200 / 200! ≤ exp x` (`Real.pow_div_factorial_le_exp`), so `exp(-x) ≤ 200! / x ^ 200`!
  -- With `x = c_bar * δ₀^{-1/80} ≥ c_bar * (2 √η)^{-1/80}`, `x ^ 200 ≥ c_bar^200 * 2^{-5/2} * η^{-5/4}`!
  let K_fac : ℝ := ((200 : ℕ).factorial : ℝ) * 8 / c_bar ^ (201 : ℕ)
  have hKpos : 0 < K_fac := by
    dsimp only [K_fac]
    have hF : (0 : ℝ) < ((200 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 200
    positivity
  let η₀ : ℝ := min (1 / 2 : ℝ) ((K_fac ^ (4 : ℕ))⁻¹)
  have hη₀Pos : 0 < η₀ := lt_min (by norm_num) (inv_pos.mpr (pow_pos hKpos _))
  refine ⟨η₀, hη₀Pos, (min_le_left _ _).trans_lt (by norm_num), fun {η δ₀} hη hLo hHi => ?_⟩
  have hδPos : 0 < δ₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hη.1) hLo
  let x : ℝ := c_bar * δ₀ ^ (-(1 / 80 : ℝ))
  have hxPos : 0 < x := by dsimp only [x]; positivity
  have hExp : x ^ (200 : ℕ) / ((200 : ℕ).factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hxPos.le 200
  have hInvExp : Real.exp (-x) ≤ ((200 : ℕ).factorial : ℝ) / x ^ (200 : ℕ) := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (div_pos (pow_pos hxPos 200) (by exact_mod_cast Nat.factorial_pos 200)) hExp
    rwa [inv_div] at h1
  -- Lower bound `x ^ 200`:
  have hX200 : c_bar ^ (200 : ℕ) * ((2 : ℝ) ^ (-(5 / 2 : ℝ)) * η ^ (-(5 / 4 : ℝ))) ≤ x ^ (200 : ℕ) := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_mul_natCast hδPos.le,
      show -(1 / 80 : ℝ) * ((200 : ℕ) : ℝ) = -(5 / 2 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.le 200)
    have h1 : (2 * Real.sqrt η) ^ (-(5 / 2 : ℝ)) ≤ δ₀ ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδPos hHi (by norm_num)
    refine le_trans ?_ h1
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg η), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hη.1.le, show (1 / 2 : ℝ) * -(5 / 2 : ℝ) = -(5 / 4 : ℝ) by norm_num]
  have h2Pow : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-(3 : ℝ)) ≤ (2 : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
      rw [show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
    rwa [h2] at h1
  have hDenLo : (c_bar ^ (200 : ℕ) / 8) * η ^ (-(5 / 4 : ℝ)) ≤ x ^ (200 : ℕ) := by
    refine le_trans ?_ hX200
    have hMul := mul_le_mul_of_nonneg_right h2Pow (Real.rpow_nonneg hη.1.le (-(5 / 4 : ℝ)))
    have hMul2 := mul_le_mul_of_nonneg_left hMul (pow_nonneg hc.le 200)
    linarith
  have hRec : c_bar⁻¹ * Real.exp (-x) ≤ K_fac * η ^ (5 / 4 : ℝ) := by
    calc c_bar⁻¹ * Real.exp (-x)
        ≤ c_bar⁻¹ * (((200 : ℕ).factorial : ℝ) / x ^ (200 : ℕ)) :=
          mul_le_mul_of_nonneg_left hInvExp (inv_nonneg.mpr hc.le)
      _ ≤ c_bar⁻¹ * (((200 : ℕ).factorial : ℝ) / ((c_bar ^ (200 : ℕ) / 8) * η ^ (-(5 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by exact_mod_cast Nat.zero_le _)
              (mul_pos (div_pos (pow_pos hc 200) (by norm_num)) (Real.rpow_pos_of_pos hη.1 _)) hDenLo)
            (inv_nonneg.mpr hc.le)
      _ = K_fac * η ^ (5 / 4 : ℝ) := by
          dsimp only [K_fac]
          rw [Real.rpow_neg hη.1.le, pow_succ]
          have hPowNe : c_bar ^ (200 : ℕ) ≠ 0 := pow_ne_zero 200 hc.ne'
          have hEtaNe : η ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hη.1 _).ne'
          field_simp [hc.ne', hPowNe, hEtaNe]
  -- Finally `K_fac * η ^ (1/4) ≤ 1` since `η ≤ (K_fac ^ 4)⁻¹`:
  have hKeta : K_fac * η ^ (1 / 4 : ℝ) ≤ 1 := by
    have hηK : η ≤ (K_fac ^ (4 : ℕ))⁻¹ := hη.2.le.trans (min_le_right _ _)
    have hPow4 : (K_fac * η ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ 1 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hη.1.le, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one]
      calc K_fac ^ (4 : ℕ) * η ≤ K_fac ^ (4 : ℕ) * (K_fac ^ (4 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left hηK (pow_nonneg hKpos.le 4)
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 hKpos.ne')
    exact (pow_le_pow_iff_left₀ (mul_nonneg hKpos.le (Real.rpow_nonneg hη.1.le _)) zero_le_one (by decide : 4 ≠ 0)).mp
      (by simpa only [one_pow] using hPow4)
  have hSplit : η ^ (5 / 4 : ℝ) = η ^ (1 / 4 : ℝ) * η := by
    nth_rw 3 [← Real.rpow_one η]; rw [← Real.rpow_add hη.1]; norm_num
  calc c_bar⁻¹ * Real.exp (-c_bar * δ₀ ^ (-(1 / 80 : ℝ)))
      ≤ K_fac * η ^ (5 / 4 : ℝ) := by simpa only [x, neg_mul] using hRec
    _ = (K_fac * η ^ (1 / 4 : ℝ)) * η := by rw [hSplit]; ring
    _ ≤ 1 * η := mul_le_mul_of_nonneg_right hKeta hη.1.le
    _ = η := one_mul η

/-! ### Part 2: Deterministic PDE Step Record, Cut-Time Geometry, & Recursive History Tree -/

/-- Bundled deterministic PDE solution triple `(F, F_up, F_lo)` at one iteration scale `(w, L)`
together with all regularity, slope, drift, trace, and wall-barrier invariants. -/
structure CurvatureStepSolution (A M_G C_36_step c_bar w L θ D E_d2 : ℝ) where
  G : ℝ × ℝ → ℝ
  g_L : ℝ → ℝ
  g_R : ℝ → ℝ
  F : ℝ × ℝ → ℝ
  F_up : ℝ × ℝ → ℝ
  F_lo : ℝ × ℝ → ℝ
  G_slope : ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4),
    HasDerivWithinAt (fun y : ℝ => G (p.1, y)) (inverseHeightPartialY G p) (Icc (-(5 / 4 : ℝ)) (5 / 4)) p.2 ∧
    |inverseHeightPartialY G p| ≤ 4
  F_cont : ContinuousOn F (Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4))
  F_cd2 : ContDiffOn ℝ 2 F (Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4))
  F_pde : ∀ p ∈ Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4),
    SatisfiesInverseHeightEquation F p
  F_cd40 : ContDiffOn ℝ 40 F (Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8))
  F_norm40 : ∀ m : ℕ, 1 ≤ m → m ≤ 40 →
    ∀ p ∈ Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
      ‖iteratedFDeriv ℝ m F p‖ ≤ M_G * L ^ (m - 1)
  F_slope_int : ∀ p ∈ Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
    (1 / 2 : ℝ) - D ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 2 + D
  F_ft_int : ∀ p ∈ Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
    |fderiv ℝ F p (1, 0)| ≤ (2 * A + 1) + D
  F_yy_int : ∀ p ∈ Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8),
    |inverseHeightSecondY F p| ≤ 1 + D
  F_d2_trace : ∀ t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L)),
    |w⁻¹ * inverseHeightSecondT F (t, 0) + Real.sqrt 2| ≤ E_d2
  F_up_cd36 : ContDiffOn ℝ 36 F_up (Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16))
  F_up_pde : ∀ p ∈ Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
    SatisfiesInverseHeightEquation F_up p
  F_up_slope : ∀ p ∈ Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
    (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_up p ∧ -inverseHeightPartialY F_up p ≤ 8
  F_up_norm36 : ∀ m : ℕ, 1 ≤ m → m ≤ 36 →
    ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16),
      ‖iteratedFDerivWithin ℝ m F_up (Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) p‖ ≤
        C_36_step * L ^ (m - 1)
  F_up_end : ∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8),
    g_L y ≤ F_up (-(1 / (2 * L)), y) ∧ g_R y ≤ F_up (1 / (2 * L), y)
  F_up_wall : ∀ t ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)),
    G (t, -(7 / 8 : ℝ)) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, -(7 / 8 : ℝ)) ∧
    G (t, 7 / 8) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, 7 / 8)
  F_up_mid : ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
    |F_up p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))
  F_lo_cd36 : ContDiffOn ℝ 36 F_lo (Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16))
  F_lo_pde : ∀ p ∈ Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
    SatisfiesInverseHeightEquation F_lo p
  F_lo_slope : ∀ p ∈ Ioo (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
    (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_lo p ∧ -inverseHeightPartialY F_lo p ≤ 8
  F_lo_norm36 : ∀ m : ℕ, 1 ≤ m → m ≤ 36 →
    ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16),
      ‖iteratedFDerivWithin ℝ m F_lo (Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) p‖ ≤
        C_36_step * L ^ (m - 1)
  F_lo_end : ∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8),
    F_lo (-(1 / (2 * L)), y) ≤ g_L y ∧ F_lo (1 / (2 * L), y) ≤ g_R y
  F_lo_wall : ∀ t ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)),
    F_lo (t, -(7 / 8 : ℝ)) ≤ G (t, -(7 / 8 : ℝ)) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ∧
    F_lo (t, 7 / 8) ≤ G (t, 7 / 8) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))
  F_lo_mid : ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
    |F_lo p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))

/-- Single-step PDE wrapper turning a smooth reference solution `G` (with drift `D_prev ≤ 1/4` and
trace error `E_prev`) plus two zoomed `spatialProfileClass B` boundary profiles `(g_L, g_R)` within
`θ` of `G` into a `CurvatureStepSolution` with drift `D_prev + D_inc` and trace error `E_prev + E_inc`. -/
lemma exists_curvatureStepSolution_of_ref
    {A B M_G M_G_univ M_G_trip θ₀_step C_36_step C_grad_step C_d2_step c_bar : ℝ}
    (hB : 1 < B) (hMGunivLe : M_G_univ ≤ M_G)
    (hCgrad : 0 < C_grad_step) (_hCd2 : 0 < C_d2_step)
    (hIntC40 : ∀ {L : ℝ}, 1 ≤ L →
      let w_t : ℝ := 1 / (2 * L)
      let R_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4)
      let Ω_int : Set (ℝ × ℝ) := Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)
      ∀ {F : ℝ × ℝ → ℝ},
        ContDiffOn ℝ 2 F R_open →
        (∀ p ∈ R_open, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ R_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 8) →
        (∀ p ∈ R_open, |fderiv ℝ F p (1, 0)| ≤ (2 * A + 2) + 4) →
        ContDiffOn ℝ 40 F Ω_int ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Ω_int, ‖iteratedFDeriv ℝ k F p‖ ≤ M_G_univ * L ^ (k - 1)))
    (hTriple : ∀ {L θ : ℝ}, 12 ≤ L → 0 < θ → θ * L ^ (8 : ℕ) ≤ θ₀_step →
      let w_t : ℝ := 1 / (2 * L)
      let R_54 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)
      let R_54_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4)
      let S_1516 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)
      let Ω_int : Set (ℝ × ℝ) := Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)
      ∀ {Ω_G : Set (ℝ × ℝ)} {U_y : Set ℝ} {G : ℝ × ℝ → ℝ} {g_L g_R : ℝ → ℝ},
        IsOpen Ω_G → R_54 ⊆ Ω_G → IsOpen U_y → Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ U_y →
        ContDiffOn ℝ 40 G Ω_G →
        (∀ p ∈ Ω_G, SatisfiesInverseHeightEquation G p) →
        (∀ p ∈ Ω_G, (1 / 4 : ℝ) ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ 4) →
        (∀ p ∈ R_54, |fderiv ℝ G p (1, 0)| ≤ 2 * A + 2) →
        (∀ p ∈ R_54, |inverseHeightSecondY G p| ≤ 2) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ R_54, ‖iteratedFDeriv ℝ k G p‖ ≤ M_G * L ^ (k - 1)) →
        ContDiffOn ℝ 40 g_L U_y → ContDiffOn ℝ 40 g_R U_y →
        (∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |g_L y - G (-w_t, y)| ≤ θ ∧ |g_R y - G (w_t, y)| ≤ θ) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
          |iteratedDeriv k g_L y| ≤ B * L ^ (k - 1) ∧ |iteratedDeriv k g_R y| ≤ B * L ^ (k - 1)) →
        ∃ (F F_up F_lo : ℝ × ℝ → ℝ),
          ContinuousOn F R_54 ∧
          ContDiffOn ℝ 2 F R_54_open ∧
          (∀ p ∈ R_54_open, SatisfiesInverseHeightEquation F p) ∧
          (∀ p ∈ R_54, |F p - G p| ≤ θ) ∧
          (∀ p ∈ R_54_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 8 ∧
            |fderiv ℝ F p (1, 0)| ≤ (2 * A + 2) + 4) ∧
          ContDiffOn ℝ 40 F Ω_int ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Ω_int, ‖iteratedFDeriv ℝ k F p‖ ≤ M_G_trip * L ^ (k - 1)) ∧
          (∀ p ∈ Icc (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Icc (-(3 / 8 : ℝ)) (3 / 8),
            |fderiv ℝ F p (1, 0) - fderiv ℝ G p (1, 0)| ≤ C_grad_step * L * θ ∧
            |inverseHeightPartialY F p - inverseHeightPartialY G p| ≤ C_grad_step * L * θ ∧
            |inverseHeightSecondT F p - inverseHeightSecondT G p| ≤ C_d2_step * L ^ 2 * θ ∧
            |inverseHeightSecondY F p - inverseHeightSecondY G p| ≤ C_d2_step * L ^ 2 * θ) ∧
          (∀ t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L)),
            |inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)| ≤ C_d2_step * L ^ 2 * θ) ∧
          ContinuousOn F_up S_1516 ∧
          ContDiffOn ℝ 36 F_up S_1516 ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation F_up p) ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
            (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_up p ∧ -inverseHeightPartialY F_up p ≤ 8) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k F_up S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
          (∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), g_L y ≤ F_up (-w_t, y) ∧ g_R y ≤ F_up (w_t, y)) ∧
          (∀ t ∈ Icc (-w_t) w_t,
            G (t, -(7 / 8 : ℝ)) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, -(7 / 8 : ℝ)) ∧
            G (t, 7 / 8) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, 7 / 8)) ∧
          (∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
            |F_up p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) ∧
          ContinuousOn F_lo S_1516 ∧
          ContDiffOn ℝ 36 F_lo S_1516 ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation F_lo p) ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
            (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_lo p ∧ -inverseHeightPartialY F_lo p ≤ 8) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k F_lo S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
          (∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), F_lo (-w_t, y) ≤ g_L y ∧ F_lo (w_t, y) ≤ g_R y) ∧
          (∀ t ∈ Icc (-w_t) w_t,
            F_lo (t, -(7 / 8 : ℝ)) ≤ G (t, -(7 / 8 : ℝ)) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ∧
            F_lo (t, 7 / 8) ≤ G (t, 7 / 8) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) ∧
          (∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
            |F_lo p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))))
    {x₀ w L θ D_prev D_next E_prev E_next : ℝ}
    (hx₀ : x₀ ∈ Icc (1 / 3 : ℝ) (2 / 3)) (hwPos : 0 < w) (hwLe : w ≤ 1 / 4)
    (hL12 : 12 ≤ L) (hθPos : 0 < θ) (hθSmall : θ * L ^ (8 : ℕ) ≤ θ₀_step)
    (_hDprevNN : 0 ≤ D_prev) (hDprev : D_prev ≤ 1 / 4)
    (hDnext : D_prev + max C_grad_step C_d2_step * L ^ 2 * θ ≤ D_next)
    (hEnext : E_prev + w⁻¹ * C_d2_step * L ^ 2 * θ ≤ E_next)
    {Ω_G : Set (ℝ × ℝ)} {G : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hΩG : IsOpen Ω_G) (hR54Sub : Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ Ω_G)
    (hGCD : ContDiffOn ℝ 40 G Ω_G)
    (hGPDE : ∀ p ∈ Ω_G, SatisfiesInverseHeightEquation G p)
    (hGSlope : ∀ p ∈ Ω_G, (1 / 2 : ℝ) - D_prev ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ 2 + D_prev)
    (hGFt : ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4),
      |fderiv ℝ G p (1, 0)| ≤ (2 * A + 1) + D_prev)
    (hGyy : ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4),
      |inverseHeightSecondY G p| ≤ 1 + D_prev)
    (hGDeriv : ∀ k : ℕ, 1 ≤ k → k ≤ 40 →
      ∀ p ∈ Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4),
        ‖iteratedFDeriv ℝ k G p‖ ≤ M_G * L ^ (k - 1))
    (hGTrace : ∀ t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L)),
      |w⁻¹ * inverseHeightSecondT G (t, 0) + Real.sqrt 2| ≤ E_prev)
    (hg₁ : spatialProfileClass B g₁) (hg₂ : spatialProfileClass B g₂)
    (hgClose : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
      |w⁻¹ * g₁ (x₀ + w * y) - G (-(1 / (2 * L)), y)| ≤ θ ∧
      |w⁻¹ * g₂ (x₀ + w * y) - G (1 / (2 * L), y)| ≤ θ) :
    ∃ sol : CurvatureStepSolution A M_G C_36_step c_bar w L θ D_next E_next,
      sol.G = G ∧
      sol.g_L = (fun y => w⁻¹ * g₁ (x₀ + w * y)) ∧
      sol.g_R = (fun y => w⁻¹ * g₂ (x₀ + w * y)) := by
  have hL1 : 1 ≤ L := by linarith
  have hBNN : 0 ≤ B := by linarith
  have ⟨hUyOpen, hUySub, hg1CD, hg1D⟩ := spatialProfileClass_zoom_contDiffOn hBNN hx₀ hwPos hwLe hg₁
  have ⟨_, _, hg2CD, hg2D⟩ := spatialProfileClass_zoom_contDiffOn hBNN hx₀ hwPos hwLe hg₂
  have hGSlopeWide (p : ℝ × ℝ) (hp : p ∈ Ω_G) :
      (1 / 4 : ℝ) ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ 4 := by
    have ⟨h1, h2⟩ := hGSlope p hp; exact ⟨by linarith, by linarith⟩
  obtain ⟨F, F_up, F_lo, hFCont, hFCD2, hFPDE, _, hFGrad, _, _, hFIntDiff, hFTraceDiff,
      _, hFupCD, hFupPDE, hFupSlope, hFupNorm, hFupEnd, hFupWall, hFupMid,
      _, hFloCD, hFloPDE, hFloSlope, hFloNorm, hFloEnd, hFloWall, hFloMid⟩ :=
    hTriple hL12 hθPos hθSmall hΩG hR54Sub hUyOpen hUySub hGCD hGPDE hGSlopeWide
      (fun p hp => (hGFt p hp).trans (by linarith))
      (fun p hp => (hGyy p hp).trans (by linarith))
      hGDeriv hg1CD hg2CD hgClose
      (fun k hk1 hk40 y hy =>
        ⟨(hg1D k hk1 hk40 y hy).trans (le_mul_of_one_le_right hBNN (one_le_pow₀ hL1)),
         (hg2D k hk1 hk40 y hy).trans (le_mul_of_one_le_right hBNN (one_le_pow₀ hL1))⟩)
  have ⟨hFCD40, hFNormUniv⟩ := hIntC40 hL1 hFCD2 hFPDE
    (fun p hp => ⟨(hFGrad p hp).1, (hFGrad p hp).2.1⟩) (fun p hp => (hFGrad p hp).2.2)
  have hΩIntSubR54 : Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8) ⊆
      Icc (-(1 / (2 * L))) (1 / (2 * L)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4) := by
    intro p hp
    have h4L : 1 / (4 * L) ≤ 1 / (2 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact ⟨⟨by linarith [hp.1.1, h4L], by linarith [hp.1.2, h4L]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hGradLeInc : D_prev + C_grad_step * L * θ ≤ D_next := by
    have hLleL2 : L ≤ L ^ 2 := by nlinarith
    have ha : C_grad_step * L ≤ max C_grad_step C_d2_step * L ^ 2 :=
      mul_le_mul (le_max_left _ _) hLleL2 (by positivity) (by positivity)
    have h1 : C_grad_step * L * θ ≤ max C_grad_step C_d2_step * L ^ 2 * θ :=
      mul_le_mul_of_nonneg_right ha hθPos.le
    linarith
  have hD2LeInc : D_prev + C_d2_step * L ^ 2 * θ ≤ D_next := by
    have h1 : C_d2_step * L ^ 2 * θ ≤ max C_grad_step C_d2_step * L ^ 2 * θ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L)) hθPos.le
    linarith
  refine ⟨{
    G := G
    g_L := fun y => w⁻¹ * g₁ (x₀ + w * y)
    g_R := fun y => w⁻¹ * g₂ (x₀ + w * y)
    F := F
    F_up := F_up
    F_lo := F_lo
    G_slope := fun p hp => by
      have hCD1 : ContDiffAt ℝ 1 (fun y : ℝ => G (p.1, y)) p.2 :=
        ((hGCD.of_le (m := 1) (by norm_num)).contDiffAt (hΩG.mem_nhds (hR54Sub hp))).comp p.2
          (contDiffAt_const.prodMk contDiffAt_id)
      have ⟨h1, h2⟩ := hGSlopeWide p (hR54Sub hp)
      refine ⟨(hCD1.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt, ?_⟩
      rw [← abs_neg, abs_of_pos (by linarith)]; exact h2
    F_cont := hFCont
    F_cd2 := hFCD2
    F_pde := hFPDE
    F_cd40 := hFCD40
    F_norm40 := fun m hm1 hm40 p hp =>
      (hFNormUniv m hm1 hm40 p hp).trans (mul_le_mul_of_nonneg_right hMGunivLe (by positivity))
    F_slope_int := fun p hp => by
      have hD := (hFIntDiff p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).2.1
      have hG := hGSlope p (hR54Sub (hΩIntSubR54 hp))
      have ⟨hL1, hL2⟩ := abs_le.mp hD
      exact ⟨by linarith [hG.1, hL2, hGradLeInc], by linarith [hG.2, hL1, hGradLeInc]⟩
    F_ft_int := fun p hp => by
      have hD := (hFIntDiff p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).1
      have hG := hGFt p (hΩIntSubR54 hp)
      have hTri := abs_add_le (fderiv ℝ F p (1, 0) - fderiv ℝ G p (1, 0)) (fderiv ℝ G p (1, 0))
      rw [sub_add_cancel] at hTri
      linarith
    F_yy_int := fun p hp => by
      have hD := (hFIntDiff p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).2.2.2
      have hG := hGyy p (hΩIntSubR54 hp)
      have hTri := abs_add_le (inverseHeightSecondY F p - inverseHeightSecondY G p) (inverseHeightSecondY G p)
      rw [sub_add_cancel] at hTri
      linarith
    F_d2_trace := fun t ht => by
      have hD := hFTraceDiff t ht
      have hG := hGTrace t ht
      have hEq : w⁻¹ * inverseHeightSecondT F (t, 0) + Real.sqrt 2 =
          w⁻¹ * (inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)) +
          (w⁻¹ * inverseHeightSecondT G (t, 0) + Real.sqrt 2) := by ring
      rw [hEq]
      have hTri := abs_add_le (w⁻¹ * (inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)))
        (w⁻¹ * inverseHeightSecondT G (t, 0) + Real.sqrt 2)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hwPos)] at hTri
      have hMul := mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hwPos.le)
      linarith
    F_up_cd36 := hFupCD
    F_up_pde := hFupPDE
    F_up_slope := hFupSlope
    F_up_norm36 := hFupNorm
    F_up_end := hFupEnd
    F_up_wall := hFupWall
    F_up_mid := hFupMid
    F_lo_cd36 := hFloCD
    F_lo_pde := hFloPDE
    F_lo_slope := hFloSlope
    F_lo_norm36 := hFloNorm
    F_lo_end := hFloEnd
    F_lo_wall := hFloWall
    F_lo_mid := hFloMid
  }, rfl, rfl, rfl⟩

/-- Elementary exterior-evaluation identities for nested cut intervals `[a_l, b_l] ⊇ [a_k, b_k]`
(`0 < a_l ≤ a_k < b_k ≤ b_l < 1`). -/
lemma bridgeFamilyExterior_eval_le_left {n : ℕ} {a_k b_k a_l : UnitTime}
    (haPos : 0 < (a_k : ℝ)) (hle : (a_l : ℝ) ≤ (a_k : ℝ)) (Z : BridgeFamily n) (i : Fin n) :
    let u_L : UnitTime := ⟨(a_l : ℝ) / (a_k : ℝ),
      ⟨div_nonneg a_l.property.1 haPos.le, (div_le_one haPos).mpr hle⟩⟩
    (bridgeFamilyExterior a_k b_k Z i).1 u_L = Z i a_l := by
  intro u_L
  simp only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply]
  congr 1; apply Subtype.ext
  change (unitTimeZero : ℝ) + ((a_k : ℝ) - (unitTimeZero : ℝ)) * ((a_l : ℝ) / (a_k : ℝ)) = (a_l : ℝ)
  have h0 : (unitTimeZero : ℝ) = 0 := rfl
  rw [h0, zero_add, sub_zero, mul_div_cancel₀ _ haPos.ne']

lemma bridgeFamilyExterior_eval_ge_right {n : ℕ} {a_k b_k b_l : UnitTime}
    (hbLt : (b_k : ℝ) < 1) (hle : (b_k : ℝ) ≤ (b_l : ℝ)) (Z : BridgeFamily n) (i : Fin n) :
    let u_R : UnitTime := ⟨((b_l : ℝ) - (b_k : ℝ)) / (1 - (b_k : ℝ)),
      ⟨div_nonneg (sub_nonneg.mpr hle) (by linarith), (div_le_one (by linarith)).mpr (by linarith [b_l.property.2])⟩⟩
    (bridgeFamilyExterior a_k b_k Z i).2 u_R = Z i b_l := by
  intro u_R
  simp only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply]
  congr 1; apply Subtype.ext
  change (b_k : ℝ) + ((unitTimeOne : ℝ) - (b_k : ℝ)) * (((b_l : ℝ) - (b_k : ℝ)) / (1 - (b_k : ℝ))) = (b_l : ℝ)
  have h1 : (unitTimeOne : ℝ) = 1 := rfl
  rw [h1, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - (b_k : ℝ) ≠ 0)]; ring

set_option maxHeartbeats 800000 in
/-- **Recursive Deterministic PDE History Tree (`exists_curvatureStep_tree`):**
Constructs by `Nat.rec` on `k` the deterministic partial assignment `stepTree k` mapping every
finite net history `h : Fin (k + 1) → Fin M_net × Fin M_net` to `some sol` (a bundled
`CurvatureStepSolution`) iff every step `0 ≤ l ≤ k` has boundary profiles within `θ_step l` of the
zoomed previous solution `G_l`. -/
theorem exists_curvatureStep_tree
    {A B M_G M_G_univ M_G_trip θ₀_step C_36_step C_grad_step C_d2_step c_bar : ℝ}
    (hB : 1 < B) (hMGNN : 0 ≤ M_G) (hMGunivLe : M_G_univ ≤ M_G)
    (hCgrad : 0 < C_grad_step) (hCd2 : 0 < C_d2_step)
    (hIntC40 : ∀ {L : ℝ}, 1 ≤ L →
      let w_t : ℝ := 1 / (2 * L)
      let R_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4)
      let Ω_int : Set (ℝ × ℝ) := Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)
      ∀ {F : ℝ × ℝ → ℝ},
        ContDiffOn ℝ 2 F R_open →
        (∀ p ∈ R_open, SatisfiesInverseHeightEquation F p) →
        (∀ p ∈ R_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 8) →
        (∀ p ∈ R_open, |fderiv ℝ F p (1, 0)| ≤ (2 * A + 2) + 4) →
        ContDiffOn ℝ 40 F Ω_int ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Ω_int, ‖iteratedFDeriv ℝ k F p‖ ≤ M_G_univ * L ^ (k - 1)))
    (hTriple : ∀ {L θ : ℝ}, 12 ≤ L → 0 < θ → θ * L ^ (8 : ℕ) ≤ θ₀_step →
      let w_t : ℝ := 1 / (2 * L)
      let R_54 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)
      let R_54_open : Set (ℝ × ℝ) := Ioo (-w_t) w_t ×ˢ Ioo (-(5 / 4 : ℝ)) (5 / 4)
      let S_1516 : Set (ℝ × ℝ) := Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)
      let Ω_int : Set (ℝ × ℝ) := Ioo (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)
      ∀ {Ω_G : Set (ℝ × ℝ)} {U_y : Set ℝ} {G : ℝ × ℝ → ℝ} {g_L g_R : ℝ → ℝ},
        IsOpen Ω_G → R_54 ⊆ Ω_G → IsOpen U_y → Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ U_y →
        ContDiffOn ℝ 40 G Ω_G →
        (∀ p ∈ Ω_G, SatisfiesInverseHeightEquation G p) →
        (∀ p ∈ Ω_G, (1 / 4 : ℝ) ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ 4) →
        (∀ p ∈ R_54, |fderiv ℝ G p (1, 0)| ≤ 2 * A + 2) →
        (∀ p ∈ R_54, |inverseHeightSecondY G p| ≤ 2) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ R_54, ‖iteratedFDeriv ℝ k G p‖ ≤ M_G * L ^ (k - 1)) →
        ContDiffOn ℝ 40 g_L U_y → ContDiffOn ℝ 40 g_R U_y →
        (∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4), |g_L y - G (-w_t, y)| ≤ θ ∧ |g_R y - G (w_t, y)| ≤ θ) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
          |iteratedDeriv k g_L y| ≤ B * L ^ (k - 1) ∧ |iteratedDeriv k g_R y| ≤ B * L ^ (k - 1)) →
        ∃ (F F_up F_lo : ℝ × ℝ → ℝ),
          ContinuousOn F R_54 ∧
          ContDiffOn ℝ 2 F R_54_open ∧
          (∀ p ∈ R_54_open, SatisfiesInverseHeightEquation F p) ∧
          (∀ p ∈ R_54, |F p - G p| ≤ θ) ∧
          (∀ p ∈ R_54_open, (1 / 8 : ℝ) ≤ -inverseHeightPartialY F p ∧ -inverseHeightPartialY F p ≤ 8 ∧
            |fderiv ℝ F p (1, 0)| ≤ (2 * A + 2) + 4) ∧
          ContDiffOn ℝ 40 F Ω_int ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ p ∈ Ω_int, ‖iteratedFDeriv ℝ k F p‖ ≤ M_G_trip * L ^ (k - 1)) ∧
          (∀ p ∈ Icc (-(1 / (4 * L))) (1 / (4 * L)) ×ˢ Icc (-(3 / 8 : ℝ)) (3 / 8),
            |fderiv ℝ F p (1, 0) - fderiv ℝ G p (1, 0)| ≤ C_grad_step * L * θ ∧
            |inverseHeightPartialY F p - inverseHeightPartialY G p| ≤ C_grad_step * L * θ ∧
            |inverseHeightSecondT F p - inverseHeightSecondT G p| ≤ C_d2_step * L ^ 2 * θ ∧
            |inverseHeightSecondY F p - inverseHeightSecondY G p| ≤ C_d2_step * L ^ 2 * θ) ∧
          (∀ t ∈ Icc (-(1 / (3 * L))) (1 / (3 * L)),
            |inverseHeightSecondT F (t, 0) - inverseHeightSecondT G (t, 0)| ≤ C_d2_step * L ^ 2 * θ) ∧
          ContinuousOn F_up S_1516 ∧
          ContDiffOn ℝ 36 F_up S_1516 ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation F_up p) ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
            (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_up p ∧ -inverseHeightPartialY F_up p ≤ 8) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k F_up S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
          (∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), g_L y ≤ F_up (-w_t, y) ∧ g_R y ≤ F_up (w_t, y)) ∧
          (∀ t ∈ Icc (-w_t) w_t,
            G (t, -(7 / 8 : ℝ)) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, -(7 / 8 : ℝ)) ∧
            G (t, 7 / 8) + 12 * θ - c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ≤ F_up (t, 7 / 8)) ∧
          (∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
            |F_up p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) ∧
          ContinuousOn F_lo S_1516 ∧
          ContDiffOn ℝ 36 F_lo S_1516 ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation F_lo p) ∧
          (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
            (1 / 8 : ℝ) ≤ -inverseHeightPartialY F_lo p ∧ -inverseHeightPartialY F_lo p ≤ 8) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ∀ p ∈ S_1516, ‖iteratedFDerivWithin ℝ k F_lo S_1516 p‖ ≤ C_36_step * L ^ (k - 1)) ∧
          (∀ y ∈ Icc (-(7 / 8 : ℝ)) (7 / 8), F_lo (-w_t, y) ≤ g_L y ∧ F_lo (w_t, y) ≤ g_R y) ∧
          (∀ t ∈ Icc (-w_t) w_t,
            F_lo (t, -(7 / 8 : ℝ)) ≤ G (t, -(7 / 8 : ℝ)) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8)) ∧
            F_lo (t, 7 / 8) ≤ G (t, 7 / 8) - 12 * θ + c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))) ∧
          (∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2),
            |F_lo p - F p| ≤ c_bar⁻¹ * Real.exp (-c_bar * L ^ ((1 : ℝ) / 8))))
    {M_net K : ℕ} {gNet : Fin M_net → ℝ → ℝ} (hgNet : ∀ r : Fin M_net, spatialProfileClass B (gNet r))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 3 : ℝ) (2 / 3))
    {w_tilde L_step θ_step D_drift E_d2 : ℕ → ℝ}
    {Ω₀ : Set (ℝ × ℝ)} {G₀ : ℝ × ℝ → ℝ}
    (hΩ₀Open : IsOpen Ω₀) (hΩ₀Sub : Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆ Ω₀)
    (hG₀CD : ContDiffOn ℝ 40 G₀ Ω₀)
    (hG₀PDE : ∀ p ∈ Ω₀, SatisfiesInverseHeightEquation G₀ p)
    (hG₀Slope : ∀ p ∈ Ω₀, (1 / 2 : ℝ) ≤ -inverseHeightPartialY G₀ p ∧ -inverseHeightPartialY G₀ p ≤ 2)
    (hG₀Ft : ∀ p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4), |fderiv ℝ G₀ p (1, 0)| ≤ 2 * A + 1)
    (hG₀yy : ∀ p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4), |inverseHeightSecondY G₀ p| ≤ 1)
    (hG₀Deriv : ∀ m : ℕ, 1 ≤ m → m ≤ 40 →
      ∀ p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4), ‖iteratedFDeriv ℝ m G₀ p‖ ≤ M_G)
    (hG₀Trace : ∀ t : ℝ, (w_tilde 0)⁻¹ * inverseHeightSecondT G₀ (t, 0) = -Real.sqrt 2)
    (hScales : ∀ k ≤ K,
      0 < w_tilde k ∧ w_tilde k ≤ 1 / 4 ∧ 12 ≤ L_step k ∧ 0 < θ_step k ∧
      θ_step k * L_step k ^ (8 : ℕ) ≤ θ₀_step ∧ 0 ≤ D_drift k ∧ D_drift k ≤ 1 / 4)
    (hStep0 : max C_grad_step C_d2_step * L_step 0 ^ 2 * θ_step 0 ≤ D_drift 0 ∧
      (w_tilde 0)⁻¹ * C_d2_step * L_step 0 ^ 2 * θ_step 0 ≤ E_d2 0)
    (hStepSucc : ∀ k : ℕ, k + 1 ≤ K →
      L_step k ≤ L_step (k + 1) ∧
      7 / 2 ≤ w_tilde k / w_tilde (k + 1) ∧ w_tilde k / w_tilde (k + 1) ≤ 9 / 2 ∧
      D_drift k + max C_grad_step C_d2_step * L_step (k + 1) ^ 2 * θ_step (k + 1) ≤ D_drift (k + 1) ∧
      E_d2 k + (w_tilde (k + 1))⁻¹ * C_d2_step * L_step (k + 1) ^ 2 * θ_step (k + 1) ≤ E_d2 (k + 1)) :
    ∃ (stepTree : ∀ k : ℕ, (Fin (k + 1) → Fin M_net × Fin M_net) →
        Option (CurvatureStepSolution A M_G C_36_step c_bar (w_tilde k) (L_step k) (θ_step k) (D_drift k) (E_d2 k))),
      (∀ h : Fin 1 → Fin M_net × Fin M_net,
        ((stepTree 0 h).isSome ↔
          ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
            |(w_tilde 0)⁻¹ * gNet (h 0).1 (x₀ + w_tilde 0 * y) - G₀ (-(1 / (2 * L_step 0)), y)| ≤ θ_step 0 ∧
            |(w_tilde 0)⁻¹ * gNet (h 0).2 (x₀ + w_tilde 0 * y) - G₀ (1 / (2 * L_step 0), y)| ≤ θ_step 0) ∧
        ∀ sol, stepTree 0 h = some sol →
          sol.G = G₀ ∧
          sol.g_L = (fun y => (w_tilde 0)⁻¹ * gNet (h 0).1 (x₀ + w_tilde 0 * y)) ∧
          sol.g_R = (fun y => (w_tilde 0)⁻¹ * gNet (h 0).2 (x₀ + w_tilde 0 * y))) ∧
      (∀ k : ℕ, k + 1 ≤ K → ∀ h : Fin (k + 2) → Fin M_net × Fin M_net,
        let r_k : ℝ := w_tilde k / w_tilde (k + 1)
        ((stepTree (k + 1) h).isSome ↔
          ∃ prev : CurvatureStepSolution A M_G C_36_step c_bar (w_tilde k) (L_step k) (θ_step k) (D_drift k) (E_d2 k),
            stepTree k (fun l : Fin (k + 1) => h l.castSucc) = some prev ∧
            ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
              |(w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).1 (x₀ + w_tilde (k + 1) * y) -
                r_k * prev.F (r_k⁻¹ * (-(1 / (2 * L_step (k + 1)))), r_k⁻¹ * y)| ≤ θ_step (k + 1) ∧
              |(w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).2 (x₀ + w_tilde (k + 1) * y) -
                r_k * prev.F (r_k⁻¹ * (1 / (2 * L_step (k + 1))), r_k⁻¹ * y)| ≤ θ_step (k + 1)) ∧
        ∀ sol, stepTree (k + 1) h = some sol →
          ∃ prev : CurvatureStepSolution A M_G C_36_step c_bar (w_tilde k) (L_step k) (θ_step k) (D_drift k) (E_d2 k),
            stepTree k (fun l : Fin (k + 1) => h l.castSucc) = some prev ∧
            sol.G = (fun p : ℝ × ℝ => r_k * prev.F (r_k⁻¹ * p.1, r_k⁻¹ * p.2)) ∧
            sol.g_L = (fun y => (w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).1 (x₀ + w_tilde (k + 1) * y)) ∧
            sol.g_R = (fun y => (w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).2 (x₀ + w_tilde (k + 1) * y))) := by
  classical
  -- Step 0 constructor:
  have hEx0 (h : Fin 1 → Fin M_net × Fin M_net)
      (hc : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
        |(w_tilde 0)⁻¹ * gNet (h 0).1 (x₀ + w_tilde 0 * y) - G₀ (-(1 / (2 * L_step 0)), y)| ≤ θ_step 0 ∧
        |(w_tilde 0)⁻¹ * gNet (h 0).2 (x₀ + w_tilde 0 * y) - G₀ (1 / (2 * L_step 0), y)| ≤ θ_step 0) :
      ∃ sol : CurvatureStepSolution A M_G C_36_step c_bar (w_tilde 0) (L_step 0) (θ_step 0) (D_drift 0) (E_d2 0),
        sol.G = G₀ ∧
        sol.g_L = (fun y => (w_tilde 0)⁻¹ * gNet (h 0).1 (x₀ + w_tilde 0 * y)) ∧
        sol.g_R = (fun y => (w_tilde 0)⁻¹ * gNet (h 0).2 (x₀ + w_tilde 0 * y)) := by
    have ⟨hw0Pos, hw0Le, hL012, hθ0Pos, hθ0Small, _, _⟩ := hScales 0 (Nat.zero_le K)
    have hL01 : 1 ≤ L_step 0 := by linarith
    have hR0Sub : Icc (-(1 / (2 * L_step 0))) (1 / (2 * L_step 0)) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4) ⊆
        Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4) := by
      intro p hp
      have h1 : 1 / (2 * L_step 0) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    exact exists_curvatureStepSolution_of_ref (D_prev := 0) (E_prev := 0) hB hMGunivLe hCgrad hCd2 hIntC40 hTriple
      hx₀ hw0Pos hw0Le hL012 hθ0Pos hθ0Small le_rfl (by norm_num)
      (by simpa only [zero_add] using hStep0.1) (by simpa only [zero_add] using hStep0.2)
      hΩ₀Open (hR0Sub.trans hΩ₀Sub) hG₀CD hG₀PDE
      (fun p hp => by simpa only [sub_zero, add_zero] using hG₀Slope p hp)
      (fun p hp => by simpa only [add_zero] using hG₀Ft p (hR0Sub hp))
      (fun p hp => by simpa only [add_zero] using hG₀yy p (hR0Sub hp))
      (fun m hm1 hm40 p hp => (hG₀Deriv m hm1 hm40 p (hR0Sub hp)).trans
        (le_mul_of_one_le_right hMGNN (one_le_pow₀ hL01)))
      (fun t _ => by rw [hG₀Trace t, neg_add_cancel, abs_zero])
      (hgNet (h 0).1) (hgNet (h 0).2) hc
  -- Step `k + 1` constructor given `prev`:
  have hExSucc (k : ℕ) (hkK : k + 1 ≤ K) (h : Fin (k + 2) → Fin M_net × Fin M_net)
      (prev : CurvatureStepSolution A M_G C_36_step c_bar (w_tilde k) (L_step k) (θ_step k) (D_drift k) (E_d2 k))
      (hc : let r_k : ℝ := w_tilde k / w_tilde (k + 1)
        ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
          |(w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).1 (x₀ + w_tilde (k + 1) * y) -
            r_k * prev.F (r_k⁻¹ * (-(1 / (2 * L_step (k + 1)))), r_k⁻¹ * y)| ≤ θ_step (k + 1) ∧
          |(w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).2 (x₀ + w_tilde (k + 1) * y) -
            r_k * prev.F (r_k⁻¹ * (1 / (2 * L_step (k + 1))), r_k⁻¹ * y)| ≤ θ_step (k + 1)) :
      let r_k : ℝ := w_tilde k / w_tilde (k + 1)
      ∃ sol : CurvatureStepSolution A M_G C_36_step c_bar (w_tilde (k + 1)) (L_step (k + 1))
          (θ_step (k + 1)) (D_drift (k + 1)) (E_d2 (k + 1)),
        sol.G = (fun p : ℝ × ℝ => r_k * prev.F (r_k⁻¹ * p.1, r_k⁻¹ * p.2)) ∧
        sol.g_L = (fun y => (w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).1 (x₀ + w_tilde (k + 1) * y)) ∧
        sol.g_R = (fun y => (w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).2 (x₀ + w_tilde (k + 1) * y)) := by
    intro r_k
    have ⟨hwkPos, _, hLk12, _, _, hDkNN, hDkLe⟩ := hScales k (by omega)
    have ⟨hw1Pos, hw1Le, hL112, hθ1Pos, hθ1Small, _, _⟩ := hScales (k + 1) hkK
    have ⟨hLle, hrLo, hrHi, hDnext, hEnext⟩ := hStepSucc k hkK
    have hrPos : 0 < r_k := div_pos hwkPos hw1Pos
    have ⟨hΩGOpen, hR54Sub, hGCD, hGPDE, hGSlope, hGFt, hGyy, hGDeriv, hGDerivs⟩ :=
      zoom_pde_step_props (L_prev := L_step k) (L_next := L_step (k + 1)) (r := r_k)
        (c_lo := (1 / 2 : ℝ) - D_drift k) (c_hi := 2 + D_drift k)
        (M_t := (2 * A + 1) + D_drift k) (M_yy := 1 + D_drift k) (M_G := M_G)
        (by linarith) hLle hrLo hrHi hMGNN prev.F_cd40
        (fun p hp => prev.F_pde p (by
          have h1 : 1 / (4 * L_step k) < 1 / (2 * L_step k) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
          exact ⟨⟨by linarith [hp.1.1, h1], by linarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩))
        prev.F_slope_int prev.F_ft_int prev.F_yy_int prev.F_norm40
    have hGTrace (t : ℝ) (ht : t ∈ Icc (-(1 / (3 * L_step (k + 1)))) (1 / (3 * L_step (k + 1)))) :
        |(w_tilde (k + 1))⁻¹ * inverseHeightSecondT (fun p => r_k * prev.F (r_k⁻¹ * p.1, r_k⁻¹ * p.2)) (t, 0) +
          Real.sqrt 2| ≤ E_d2 k := by
      have hpIn : (t, (0 : ℝ)) ∈ (fun p : ℝ × ℝ => (r_k⁻¹ * p.1, r_k⁻¹ * p.2)) ⁻¹'
          (Ioo (-(1 / (4 * L_step k))) (1 / (4 * L_step k)) ×ˢ Ioo (-(3 / 8 : ℝ)) (3 / 8)) := by
        apply hR54Sub
        have h1 : 1 / (3 * L_step (k + 1)) ≤ 1 / (2 * L_step (k + 1)) := by
          rw [div_le_div_iff₀ (by linarith only [hL112]) (by linarith only [hL112])]; linarith only [hL112]
        exact ⟨⟨by linarith only [ht.1, h1], by linarith only [ht.2, h1]⟩, by norm_num⟩
      have hTT := (hGDerivs (t, 0) hpIn).2.2.1
      rw [hTT, mul_zero, ← mul_assoc,
        show (w_tilde (k + 1))⁻¹ * r_k⁻¹ = (w_tilde k)⁻¹ by dsimp only [r_k]; field_simp [hwkPos.ne', hw1Pos.ne']]
      have htPrev : r_k⁻¹ * t ∈ Icc (-(1 / (3 * L_step k))) (1 / (3 * L_step k)) := by
        have hBd : r_k⁻¹ * (1 / (3 * L_step (k + 1))) ≤ 1 / (3 * L_step k) := by
          rw [inv_mul_le_iff₀ hrPos]
          have h1 : 1 / (3 * L_step (k + 1)) ≤ 1 / (3 * L_step k) := by
            rw [div_le_div_iff₀ (by linarith only [hL112]) (by linarith only [hLk12])]; linarith only [hLle]
          have h2 : 0 < 1 / (3 * L_step k) := div_pos zero_lt_one (by linarith only [hLk12])
          nlinarith only [h1, hrLo, h2]
        have hrInvP : 0 < r_k⁻¹ := inv_pos.mpr hrPos
        exact ⟨by nlinarith only [ht.1, hrInvP, hBd], by nlinarith only [ht.2, hrInvP, hBd]⟩
      exact prev.F_d2_trace (r_k⁻¹ * t) htPrev
    exact exists_curvatureStepSolution_of_ref hB hMGunivLe hCgrad hCd2 hIntC40 hTriple
      hx₀ hw1Pos hw1Le hL112 hθ1Pos hθ1Small hDkNN hDkLe hDnext hEnext
      hΩGOpen hR54Sub hGCD hGPDE hGSlope
      (fun p hp => hGFt p (hR54Sub hp))
      (fun p hp => hGyy p (hR54Sub hp))
      (fun m hm1 hm40 p hp => hGDeriv m hm1 hm40 p (hR54Sub hp))
      hGTrace (hgNet (h (Fin.last (k + 1))).1) (hgNet (h (Fin.last (k + 1))).2) hc
  -- Define `stepTree` by recursion on `k`!
  let stepTree : ∀ k : ℕ, (Fin (k + 1) → Fin M_net × Fin M_net) →
      Option (CurvatureStepSolution A M_G C_36_step c_bar (w_tilde k) (L_step k) (θ_step k) (D_drift k) (E_d2 k)) :=
    Nat.rec
      (fun h =>
        if hc : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
            |(w_tilde 0)⁻¹ * gNet (h 0).1 (x₀ + w_tilde 0 * y) - G₀ (-(1 / (2 * L_step 0)), y)| ≤ θ_step 0 ∧
            |(w_tilde 0)⁻¹ * gNet (h 0).2 (x₀ + w_tilde 0 * y) - G₀ (1 / (2 * L_step 0), y)| ≤ θ_step 0
        then some (Classical.choose (hEx0 h hc))
        else none)
      (fun k prevTree h =>
        if hkK : k + 1 ≤ K then
          match prevTree (fun l : Fin (k + 1) => h l.castSucc) with
          | none => none
          | some prev =>
            let r_k : ℝ := w_tilde k / w_tilde (k + 1)
            if hc : ∀ y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4),
                |(w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).1 (x₀ + w_tilde (k + 1) * y) -
                  r_k * prev.F (r_k⁻¹ * (-(1 / (2 * L_step (k + 1)))), r_k⁻¹ * y)| ≤ θ_step (k + 1) ∧
                |(w_tilde (k + 1))⁻¹ * gNet (h (Fin.last (k + 1))).2 (x₀ + w_tilde (k + 1) * y) -
                  r_k * prev.F (r_k⁻¹ * (1 / (2 * L_step (k + 1))), r_k⁻¹ * y)| ≤ θ_step (k + 1)
            then some (Classical.choose (hExSucc k hkK h prev hc))
            else none
        else none)
  refine ⟨stepTree, fun h => ?_, fun k hkK h => ?_⟩
  · constructor
    · change (if hc : _ then some (Classical.choose (hEx0 h hc)) else none).isSome ↔ _
      split_ifs with hc
      · simp only [Option.isSome_some, true_iff]; exact hc
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hc
    · intro sol hEq
      change (if hc : _ then some (Classical.choose (hEx0 h hc)) else none) = some sol at hEq
      split_ifs at hEq with hc
      cases hEq; exact Classical.choose_spec (hEx0 h hc)
  · dsimp only
    constructor
    · change (if hkK' : k + 1 ≤ K then
        match stepTree k (fun l : Fin (k + 1) => h l.castSucc) with
        | none => none
        | some prev =>
          if hc : _ then some (Classical.choose (hExSucc k hkK' h prev hc)) else none
        else none).isSome ↔ _
      rw [dif_pos hkK]
      cases hPrev : stepTree k (fun l : Fin (k + 1) => h l.castSucc) with
      | none => simp
      | some prev =>
        dsimp only
        split_ifs with hc
        · simp only [Option.isSome_some, true_iff]
          exact ⟨prev, rfl, hc⟩
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨prev', hEq', hc'⟩
          cases hEq'; exact hc hc'
    · intro sol hEq
      change (if hkK' : k + 1 ≤ K then
        match stepTree k (fun l : Fin (k + 1) => h l.castSucc) with
        | none => none
        | some prev =>
          if hc : _ then some (Classical.choose (hExSucc k hkK' h prev hc)) else none
        else none) = some sol at hEq
      rw [dif_pos hkK] at hEq
      cases hPrev : stepTree k (fun l : Fin (k + 1) => h l.castSucc) with
      | none => rw [hPrev] at hEq; cases hEq
      | some prev =>
        rw [hPrev] at hEq; dsimp only at hEq
        split_ifs at hEq with hc
        cases hEq
        have ⟨h1, h2, h3⟩ := Classical.choose_spec (hExSucc k hkK h prev hc)
        exact ⟨prev, rfl, h1, h2, h3⟩

/-! ### Part 3: Proof of Proposition 17.2 (`hasNormalizedLocalBridgeCurvature`) -/

set_option maxHeartbeats 8000000 in
/-- **Proposition 17.2 (`HasNormalizedLocalBridgeCurvature`):**
Combines full-block concentration (`normalizedCurvatureProfile_fullBlock_concentration`),
the deterministic recursive PDE history tree (`exists_curvatureStep_tree`),
union-bound-free single-step box concentration (`curvatureStep_oneBox_concentration`),
the Lemma 17.5 scale bounds (`curvature_iteration_lemma175`), and terminal parabolic trace
extraction (`curvatureLocalApproximation_of_terminalTrace`, `exists_curvatureFinal_tolerance_budget`)
to discharge the final hypothesis of `strongCharacterization_of_continuumAndLocalProfileEstimates`. -/
theorem hasNormalizedLocalBridgeCurvature : HasNormalizedLocalBridgeCurvature := by
  classical
  intro A B hA hB
  have hAPos : 0 < A := by linarith
  have hBPos : 0 < B := by linarith
  -- Step 1: Universal PDE, barrier, concentration, and iteration constants depending ONLY on `(A, B)`:
  obtain ⟨M_Airy, hMAiry1, hAiryZoom⟩ := normalizedCurvatureProfile_zoom_props hA.le
  obtain ⟨M_G_univ, hMGuniv1, hIntC40⟩ :=
    inverseHeight_interior_C40_uniform (c_lo := 1 / 8) (c_hi := 8) (M_t := (2 * A + 2) + 4)
      (by norm_num) (by norm_num) (by linarith)
  let M_G : ℝ := max M_Airy M_G_univ
  have hMG1 : 1 ≤ M_G := hMAiry1.trans (le_max_left _ _)
  have hMGNN : 0 ≤ M_G := by linarith
  obtain ⟨θ₀_step, C_36_step, C_grad_step, C_d2_step, M_G_trip, c_bar,
      hθ₀Pos, hθ₀Le1, hC36Pos, hCgradPos, hCd2Pos, _, hcbarPos, hTriple⟩ :=
    exists_curvatureStep_pde_triple (M_t := 2 * A + 2) (M_G := M_G) (B_g := B) (M_yy := 2)
      (by linarith) hMG1 hB.le (by norm_num)
  let C_36_box : ℝ := max 8 C_36_step
  obtain ⟨N₀_box, hN₀Box2, hOneBox⟩ := curvatureStep_oneBox_concentration (C_36 := C_36_box) (le_max_left _ _)
  let c₀ : ℝ := 2 * c_bar
  let C₀ : ℝ := c_bar⁻¹
  let C_dr : ℝ := max C_grad_step C_d2_step
  have hc₀Pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hC₀Pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hCdrPos : 0 < C_dr := lt_of_lt_of_le hCgradPos (le_max_left _ _)
  obtain ⟨c_175, hc175Pos, _, h175⟩ := curvature_iteration_lemma175 hc₀Pos hC₀Pos
  obtain ⟨c_tol, hctolPos, _, hTol⟩ := exists_curvatureFinal_tolerance_budget hCd2Pos.le
  obtain ⟨η_exp, hηExpPos, _, hExpForg⟩ := exists_exp_forgetting_threshold hcbarPos
  let δ_max : ℝ := min (1 / 100 : ℝ) (min ((12 : ℝ) ^ (-10 : ℤ)) (min (θ₀_step / 20) ((1 / (2 * C_dr)) ^ 2)))
  have hδMaxPos : 0 < δ_max :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let η₀ : ℝ := min (1 / 100 : ℝ) (min ((δ_max / 2) ^ 2) (min c_175 (min c_tol η_exp)))
  have hη₀Pos : 0 < η₀ :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min hc175Pos (lt_min hctolPos hηExpPos)))
  refine ⟨η₀, hη₀Pos, fun η hη => ?_⟩
  have hηPos : 0 < η := hη.1
  have hη100 : η ≤ 1 / 100 := hη.2.le.trans (min_le_left _ _)
  have hηδMax : 2 * Real.sqrt η ≤ δ_max := by
    have h1 : η ≤ (δ_max / 2) ^ 2 := hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.sqrt η ≤ δ_max / 2 := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity : 0 ≤ δ_max / 2)] at this
    linarith
  have hη175 : η ∈ Ioo (0 : ℝ) c_175 :=
    ⟨hηPos, hη.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hηTol : η ∈ Ioo (0 : ℝ) c_tol :=
    ⟨hηPos, hη.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hηExp : η ∈ Ioo (0 : ℝ) η_exp :=
    ⟨hηPos, hη.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
  -- Step 2: Gather all asymptotic `m → ∞` thresholds (`n = m + 1`):
  have hN1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hLogN : Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN1
  have hInvLog : Tendsto (fun m : ℕ => (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLogN
  have hPowSub : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 - 1 / 25000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 25000)).comp hN1
  have hPowBoxAsp : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 / 25000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 25000)).comp hN1
  have hPowErr1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hN1
  have hPowErr2 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 / 50 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp hN1
  have hInvN : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN1
  have hPow1920 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(19 / 20 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp hN1
  filter_upwards [
    normalizedCurvatureProfile_fullBlock_concentration hA hηPos,
    (tendsto_add_atTop_nat 1).eventually h175,
    (tendsto_add_atTop_nat 1).eventually hTol,
    (tendsto_add_atTop_nat 1).eventually (eventually_exp_sqrt_log_le_rpow (p := 1 / 5000) (by norm_num)),
    (tendsto_add_atTop_nat 1).eventually
      (tendsto_curvatureMeshScale.eventually_lt_const (lt_min (by positivity) (by norm_num) : (0 : ℝ) < min (A / 4) (1 / 100))),
    hInvLog.eventually_lt_const (Real.sqrt_pos.mpr hηPos),
    hLogN.eventually_ge_atTop 4,
    hPowSub.eventually_ge_atTop (max 1000 (N₀_box : ℝ)),
    hPowBoxAsp.eventually_ge_atTop (7 / 4 : ℝ),
    hPowErr1.eventually_ge_atTop (200 * (B + 10)),
    hPowErr2.eventually_ge_atTop (100 * (B + 10)),
    hInvN.eventually_lt_const (by positivity : (0 : ℝ) < η / (100 * (B + 10))),
    hPow1920.eventually_lt_const (by positivity : (0 : ℝ) < η / 100),
    eventually_ge_atTop (10000 : ℕ)
  ] with m hFullConc h175m hTolm hExpAsp hMeshSmall hInvLogSm hLog4 hSubGe hBoxAspGe hErr1Ge hErr2Ge hInvNSm hPow19Sm hmLarge
  intro n T V L hL _ _ _ _ hProb hSmooth j hj1 hj2 s₀ hs₀
  -- Basic positivity & scale facts for `n = m + 1`, `δ₀`, `K`:
  have hnPos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by dsimp only [n]; exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hn1000 : (10000 : ℝ) ≤ (n : ℝ) := by dsimp only [n]; exact_mod_cast (show 10000 ≤ m + 1 by omega)
  have hrPos : 0 < onScaleTime n := onScaleTime_pos (Nat.succ_pos m)
  have hTPos : 0 < T := mul_pos hAPos hrPos
  have hLogPos : 0 < Real.log (n : ℝ) := by change 4 ≤ Real.log (n : ℝ) at hLog4; linarith
  have hOnScaleInv : (onScaleTime n ^ 2)⁻¹ = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [onScaleTime_sq, Real.rpow_neg hnPos.le]
  let δ₀ : ℝ := curvatureInitialTolerance η n
  have hδ₀Lo : Real.sqrt η ≤ δ₀ := le_add_of_nonneg_right (inv_nonneg.mpr hLogPos.le)
  have hδ₀Hi : δ₀ ≤ 2 * Real.sqrt η := by
    dsimp only [δ₀, curvatureInitialTolerance]; linarith [hInvLogSm]
  have hδ₀Pos : 0 < δ₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hηPos) hδ₀Lo
  have hδ₀Max : δ₀ ≤ δ_max := hδ₀Hi.trans hηδMax
  have hδ₀100 : δ₀ ≤ 1 / 100 := hδ₀Max.trans (min_le_left _ _)
  have hδ₀1 : δ₀ ≤ 1 := hδ₀100.trans (by norm_num)
  have hδ₀12 : δ₀ ≤ (12 : ℝ) ^ (-10 : ℤ) := hδ₀Max.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₀θ₀ : 20 * δ₀ ≤ θ₀_step := by
    have h1 : δ₀ ≤ θ₀_step / 20 :=
      hδ₀Max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hδ₀Cdr : C_dr * Real.sqrt δ₀ ≤ 1 / 2 := by
    have h1 : δ₀ ≤ (1 / (2 * C_dr)) ^ 2 :=
      hδ₀Max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : Real.sqrt δ₀ ≤ 1 / (2 * C_dr) := by
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * C_dr))] at this
    calc C_dr * Real.sqrt δ₀ ≤ C_dr * (1 / (2 * C_dr)) := mul_le_mul_of_nonneg_left h2 hCdrPos.le
      _ = 1 / 2 := by field_simp [hCdrPos.ne']
  have hExpStep0 : c_bar⁻¹ * Real.exp (-c_bar * δ₀ ^ (-(1 / 80 : ℝ))) ≤ η :=
    hExpForg hηExp hδ₀Lo hδ₀Hi
  have hB175 := h175m η hη175
  have hTolη := hTolm η hηTol
  let K : ℕ := curvatureIterationLast δ₀ n
  have hKPos : 1 ≤ K := hB175.scale_bounds.last_pos
  have hKLeSqrt : (K : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := hB175.scale_bounds.index_upper
  have hKLe34 : ((K - 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 4) := by
    have h1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have hLog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by change 4 ≤ Real.log (n : ℝ) at hLog4; linarith
    have h2 : Real.sqrt (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hLog1 (by norm_num)
    exact (h1.trans hKLeSqrt).trans h2
  have hTotK := hB175.total_bounds (K - 1) hKLe34
  have hStartWidth : 3 * curvatureMeshScale n ≤ curvatureIterationWidth δ₀ 0 := by
    have h1 : 3 * curvatureMeshScale n ≤ 3 * (1 / 100 : ℝ) := by
      have := (lt_min_iff.mp hMeshSmall).2; linarith
    have hW0 : curvatureIterationWidth δ₀ 0 = (1 / 4 : ℝ) * δ₀ := by
      unfold curvatureIterationWidth curvatureIterationHeight curvatureIterationAspect
      norm_num [Real.rpow_neg_one, div_inv_eq_mul]
    -- Actually `curvatureIterationLast_width` works if `3 * curvatureMeshScale n ≤ curvatureIterationWidth δ₀ 0`,
    -- and wait: `curvatureMeshScale n = exp(-√(log n))`, whereas `δ₀ ≥ (log n)⁻¹`, so check via `hB175`!
    have hL0 : curvatureIterationAspect δ₀ 0 ≤ curvatureIterationAspect δ₀ K :=
      monotone_curvatureIterationAspect hδ₀Pos hδ₀1 (Nat.zero_le K)
    have hL0Hi : curvatureIterationAspect δ₀ 0 ≤ Real.exp (Real.sqrt (Real.log (n : ℝ))) :=
      hL0.trans hB175.scale_bounds.aspect_upper
    have hW0Lo : (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 5000 : ℝ)) ≤ curvatureIterationWidth δ₀ 0 := by
      unfold curvatureIterationWidth curvatureIterationHeight
      rw [show (4 : ℝ) ^ (0 + 1) = 4 by norm_num, one_div, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hInv := inv_anti₀ (Real.rpow_pos_of_pos hδ₀Pos _) (hL0Hi.trans hExpAsp)
      rwa [← Real.rpow_neg hnPos.le] at hInv
    -- Use `3 * exp(-√(log n))` vs `(1/4) * δ₀`: wait `hInvLogSm` isn't needed, `K ≥ 1` means `sSup {k | 3 η_mesh ≤ W_k} ≥ 1`,
    -- which DIRECTLY implies `{k | 3 η_mesh ≤ W_k}` is nonempty!
    by_contra hNot
    have hEmpty : {k : ℕ | 3 * curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k} = ∅ := by
      ext k; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact (antitone_curvatureIterationWidth hδ₀Pos hδ₀1 (Nat.zero_le k)).trans_lt (lt_of_not_ge hNot)
    have hK0 : K = 0 := by dsimp only [K, curvatureIterationLast]; rw [hEmpty]; simp
    omega
  have hWidthK : 3 * curvatureMeshScale n ≤ curvatureIterationWidth δ₀ K :=
    curvatureIterationLast_width hδ₀Pos hδ₀1 hStartWidth
  -- Height lower bound for ALL `k ≤ K`: `n^{-(1/25000)} ≤ curvatureIterationHeight k`:
  have hHeightLo (k : ℕ) (hk : k ≤ K) : (n : ℝ) ^ (-(1 / 25000 : ℝ)) ≤ curvatureIterationHeight k := by
    have h1 : curvatureIterationHeight K ≤ curvatureIterationHeight k := by
      unfold curvatureIterationHeight
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hRankK := hB175.scale_bounds.rank_lower
    have hFl : (curvatureIterationRank n K : ℝ) / (n : ℝ) ≤ curvatureIterationHeight K := by
      unfold curvatureIterationRank
      rw [div_le_iff₀ hnPos]
      exact Nat.floor_le (mul_nonneg (curvatureIterationHeight_pos K).le hnPos.le)
    exact (hRankK.trans hFl).trans h1
  -- Step 3: Define the discrete sub-block half-widths `h_sub k`, exact heights `w_tilde k`, aspects `L_step k`,
  -- tolerances `θ_step k`, drift `D_drift k`, trace error `E_d2 k`, and cut times `(a_cut k, b_cut k)`!
  let x₀ : ℝ := ((j.val : ℝ) + 1) / (n : ℝ)
  have hx₀ : x₀ ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    dsimp only [x₀]
    exact ⟨(le_div_iff₀ hnPos).mpr (by linarith), (div_le_iff₀ hnPos).mpr (by linarith)⟩
  let h_sub (k : ℕ) : ℕ :=
    if k = 0 then ⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ - 1
    else ⌈(7 / 8 : ℝ) * curvatureIterationHeight k * (n : ℝ)⌉₊
  let N_sub (k : ℕ) : ℕ := 2 * h_sub k + 1
  let w_tilde (k : ℕ) : ℝ := (4 / 7 : ℝ) * ((N_sub k : ℝ) / (n : ℝ))
  let L_step (k : ℕ) : ℝ := if k = 0 then δ₀ ^ (-(1 / 10 : ℝ)) else curvatureIterationAspect δ₀ k
  let θ_step (k : ℕ) : ℝ :=
    match k with
    | 0 => 20 * η
    | k' + 1 => curvatureIterationError c₀ C₀ δ₀ n k'
  let D_drift : ℕ → ℝ :=
    Nat.rec (C_dr * L_step 0 ^ 2 * θ_step 0)
      (fun k prev => prev + C_dr * (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4))
  let E_d2 : ℕ → ℝ :=
    Nat.rec (4 * C_d2_step * δ₀ ^ ((3 : ℝ) / 4))
      (fun k prev => prev + 4 * C_d2_step * (curvatureIterationHeight k)⁻¹ *
        (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4))
  let ε_side (k : ℕ) : ℝ := 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) / w_tilde k
  -- Verify key scale bounds for `w_tilde k`, `N_sub k`, `h_sub k`, `L_step k`, `θ_step k`, `D_drift k`, `E_d2 k`:
  have hSubFloorN (k : ℕ) (hk : k ≤ K) : (1000 : ℝ) ≤ curvatureIterationHeight k * (n : ℝ) := by
    have h1 := hHeightLo k hk
    have h2 : (n : ℝ) ^ (1 - 1 / 25000 : ℝ) ≤ curvatureIterationHeight k * (n : ℝ) := by
      have hMul := mul_le_mul_of_nonneg_right h1 hnPos.le
      refine le_trans ?_ hMul
      rw [show (n : ℝ) ^ (1 - 1 / 25000 : ℝ) = (n : ℝ) ^ (-(1 / 25000 : ℝ)) * (n : ℝ) by
        rw [← Real.rpow_add_one hnPos.ne']; ring_nf]
    exact ((le_max_left _ _).trans hSubGe).trans h2
  have hw0Bds : (1 / 4 : ℝ) - 12 / (7 * (n : ℝ)) ≤ w_tilde 0 ∧ w_tilde 0 ≤ 1 / 4 := by
    have hFlGe : (7 / 32 : ℝ) * (n : ℝ) - 1 < (⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)); linarith
    have hFlLe : (⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (7 / 32 : ℝ) * (n : ℝ) := by
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)); linarith
    have hFlPos : 1 ≤ ⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ := by
      have h1 : (1 : ℝ) ≤ (⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) := by linarith [hn1000]
      exact_mod_cast h1
    have hh0 : (h_sub 0 : ℝ) = (⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) - 1 := by
      dsimp only [h_sub]; rw [if_pos rfl, Nat.cast_sub hFlPos, Nat.cast_one]
    have hNw : w_tilde 0 = (4 / 7 : ℝ) * ((2 * (h_sub 0 : ℝ) + 1) / (n : ℝ)) := by
      dsimp only [w_tilde, N_sub]; push_cast; rfl
    rw [hNw, hh0]
    constructor
    · rw [sub_le_iff_le_add]
      have hL : (1 / 4 : ℝ) * (n : ℝ) ≤ (4 / 7 : ℝ) * (2 * ((⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) - 1) + 1) + 12 / 7 := by
        linarith
      have hDiv := div_le_div_of_nonneg_right hL hnPos.le
      have hEq1 : (1 / 4 : ℝ) * (n : ℝ) / (n : ℝ) = 1 / 4 := by field_simp [hnPos.ne']
      have hEq2 : ((4 / 7 : ℝ) * (2 * ((⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) - 1) + 1) + 12 / 7) / (n : ℝ) =
          (4 / 7 : ℝ) * ((2 * ((⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) - 1) + 1) / (n : ℝ)) + 12 / (7 * (n : ℝ)) := by
        field_simp [hnPos.ne']
      linarith
    · have hU : (4 / 7 : ℝ) * (2 * ((⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) - 1) + 1) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
        linarith
      have hDiv := div_le_div_of_nonneg_right hU hnPos.le
      have hEq1 : (1 / 4 : ℝ) * (n : ℝ) / (n : ℝ) = 1 / 4 := by field_simp [hnPos.ne']
      have hEq2 : (4 / 7 : ℝ) * (2 * ((⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) - 1) + 1) / (n : ℝ) =
          (4 / 7 : ℝ) * ((2 * ((⌊(7 / 8 : ℝ) * (1 / 4 : ℝ) * (n : ℝ)⌋₊ : ℝ) - 1) + 1) / (n : ℝ)) := by ring
      linarith
  have hw0In : w_tilde 0 ∈ Icc (1 / 5 : ℝ) (1 / 4) := by
    refine ⟨?_, hw0Bds.2⟩
    have h1 : 12 / (7 * (n : ℝ)) ≤ 1 / 20 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [hw0Bds.1]
  have hwPosBds (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
      curvatureIterationHeight k ≤ w_tilde k ∧
      w_tilde k ≤ curvatureIterationHeight k + 12 / (7 * (n : ℝ)) ∧
      w_tilde k ≤ 1 / 4 := by
    have hhEq : (h_sub k : ℝ) = (⌈(7 / 8 : ℝ) * curvatureIterationHeight k * (n : ℝ)⌉₊ : ℝ) := by
      dsimp only [h_sub]; rw [if_neg (by omega)]
    have hCeilLo : (7 / 8 : ℝ) * curvatureIterationHeight k * (n : ℝ) ≤ (h_sub k : ℝ) := by
      rw [hhEq]; exact Nat.le_ceil _
    have hCeilHi : (h_sub k : ℝ) < (7 / 8 : ℝ) * curvatureIterationHeight k * (n : ℝ) + 1 := by
      rw [hhEq]; exact Nat.ceil_lt_add_one (by have := curvatureIterationHeight_pos k; positivity)
    have hNw : w_tilde k = (4 / 7 : ℝ) * ((2 * (h_sub k : ℝ) + 1) / (n : ℝ)) := by
      dsimp only [w_tilde, N_sub]; push_cast; rfl
    have hLo : curvatureIterationHeight k ≤ w_tilde k := by
      rw [hNw]
      have h1 : curvatureIterationHeight k * (n : ℝ) ≤ (4 / 7 : ℝ) * (2 * (h_sub k : ℝ) + 1) := by linarith
      have hDiv := div_le_div_of_nonneg_right h1 hnPos.le
      rw [mul_div_cancel_right₀ _ hnPos.ne'] at hDiv
      exact hDiv.trans_eq (by ring)
    have hHi : w_tilde k ≤ curvatureIterationHeight k + 12 / (7 * (n : ℝ)) := by
      rw [hNw]
      have h1 : (4 / 7 : ℝ) * (2 * (h_sub k : ℝ) + 1) ≤ curvatureIterationHeight k * (n : ℝ) + 12 / 7 := by linarith
      have hDiv := div_le_div_of_nonneg_right h1 hnPos.le
      have hEq1 : (curvatureIterationHeight k * (n : ℝ) + 12 / 7) / (n : ℝ) =
          curvatureIterationHeight k + 12 / (7 * (n : ℝ)) := by field_simp [hnPos.ne']
      have hEq2 : (4 / 7 : ℝ) * (2 * (h_sub k : ℝ) + 1) / (n : ℝ) =
          (4 / 7 : ℝ) * ((2 * (h_sub k : ℝ) + 1) / (n : ℝ)) := by ring
      linarith
    have hLeQ : w_tilde k ≤ 1 / 4 := by
      have hH16 : curvatureIterationHeight k ≤ 1 / 16 := by
        unfold curvatureIterationHeight
        have hPow : (16 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
          have : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 16) hPow
      have h1 : 12 / (7 * (n : ℝ)) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    exact ⟨hLo, hHi, hLeQ⟩
  have hwAllBds (k : ℕ) (hk : k ≤ K) :
      (99 / 100 : ℝ) * curvatureIterationHeight k ≤ w_tilde k ∧
      w_tilde k ≤ (101 / 100 : ℝ) * curvatureIterationHeight k ∧
      0 < w_tilde k ∧ w_tilde k ≤ 1 / 4 := by
    have h12Sm : 12 / (7 * (n : ℝ)) ≤ (1 / 100 : ℝ) * curvatureIterationHeight k := by
      have h1 := hSubFloorN k hk
      rw [div_le_iff₀ (by positivity)]
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hkPos
    · have hH0 : curvatureIterationHeight 0 = 1 / 4 := by unfold curvatureIterationHeight; norm_num
      rw [hH0] at h12Sm ⊢
      exact ⟨by linarith [hw0Bds.1, h12Sm], by linarith [hw0Bds.2], by linarith [hw0In.1], hw0Bds.2⟩
    · have ⟨h1, h2, h3⟩ := hwPosBds k hkPos hk
      have hHP := curvatureIterationHeight_pos k
      exact ⟨by linarith, by linarith, lt_of_lt_of_le hHP h1, h3⟩
  have hRatioBds (k : ℕ) (hk : k + 1 ≤ K) :
      7 / 2 ≤ w_tilde k / w_tilde (k + 1) ∧ w_tilde k / w_tilde (k + 1) ≤ 9 / 2 := by
    have ⟨hLo0, hHi0, _, _⟩ := hwAllBds k (by omega)
    have ⟨hLo1, hHi1, hw1Pos, _⟩ := hwAllBds (k + 1) hk
    have hRec := curvatureIterationHeight_succ k
    have hHPos := curvatureIterationHeight_pos k
    constructor
    · rw [le_div_iff₀ hw1Pos]; linarith
    · rw [div_le_iff₀ hw1Pos]; linarith
  have hNsubLo (k : ℕ) (hk : k ≤ K) : (n : ℝ) ^ (1 - 1 / 25000 : ℝ) ≤ (N_sub k : ℝ) := by
    have ⟨hLo, _, _, _⟩ := hwAllBds k hk
    have hNw : (N_sub k : ℝ) = (7 / 4 : ℝ) * w_tilde k * (n : ℝ) := by
      dsimp only [w_tilde]; field_simp [hnPos.ne']
    rw [hNw]
    have h1 : (n : ℝ) ^ (1 - 1 / 25000 : ℝ) ≤ curvatureIterationHeight k * (n : ℝ) := by
      have hMul := mul_le_mul_of_nonneg_right (hHeightLo k hk) hnPos.le
      refine le_trans ?_ hMul
      rw [show (n : ℝ) ^ (1 - 1 / 25000 : ℝ) = (n : ℝ) ^ (-(1 / 25000 : ℝ)) * (n : ℝ) by
        rw [← Real.rpow_add_one hnPos.ne']; ring_nf]
    have h2 : curvatureIterationHeight k * (n : ℝ) ≤ (7 / 4 : ℝ) * w_tilde k * (n : ℝ) := by
      have h3 : curvatureIterationHeight k ≤ (7 / 4 : ℝ) * w_tilde k := by
        have := curvatureIterationHeight_pos k; linarith
      exact mul_le_mul_of_nonneg_right h3 hnPos.le
    exact h1.trans h2
  have hNsubBox (k : ℕ) (hk : k ≤ K) : N₀_box ≤ N_sub k := by
    have h1 : (N₀_box : ℝ) ≤ (N_sub k : ℝ) := ((le_max_right _ _).trans hSubGe).trans (hNsubLo k hk)
    exact_mod_cast h1
  have hSubStrict (k : ℕ) (hk : k + 1 ≤ K) : h_sub (k + 1) + 1 ≤ h_sub k := by
    have hN0 : (2 * (h_sub k : ℝ) + 1) = (7 / 4 : ℝ) * w_tilde k * (n : ℝ) := by
      dsimp only [w_tilde, N_sub]; push_cast; field_simp [hnPos.ne']
    have hN1 : (2 * (h_sub (k + 1) : ℝ) + 1) = (7 / 4 : ℝ) * w_tilde (k + 1) * (n : ℝ) := by
      dsimp only [w_tilde, N_sub]; push_cast; field_simp [hnPos.ne']
    have hRat := (hRatioBds k hk).1
    have hw1Pos := (hwAllBds (k + 1) hk).2.2.1
    have hwLe : (7 / 2 : ℝ) * w_tilde (k + 1) ≤ w_tilde k := (le_div_iff₀ hw1Pos).mp hRat
    have hN1Ge : (1000 : ℝ) ≤ (N_sub (k + 1) : ℝ) := ((le_max_left _ _).trans hSubGe).trans (hNsubLo (k + 1) hk)
    have hH1Ge : (100 : ℝ) ≤ (h_sub (k + 1) : ℝ) := by
      dsimp only [N_sub] at hN1Ge; push_cast at hN1Ge; linarith
    have hDiff : (h_sub (k + 1) : ℝ) + 1 ≤ (h_sub k : ℝ) := by
      have hMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwLe (by norm_num : (0 : ℝ) ≤ 7 / 4)) hnPos.le
      nlinarith only [hMul, hN0, hN1, hH1Ge]
    exact_mod_cast hDiff
  -- Verify `j` margin for `grid_to_interval_diff_bound` and `curvatureStep_oneBox_concentration`:
  have hjMargin (k : ℕ) (hk : k ≤ K) :
      (5 / 4 : ℝ) * w_tilde k * (n : ℝ) + 2 ≤ (j.val : ℝ) ∧
      (j.val : ℝ) + (5 / 4 : ℝ) * w_tilde k * (n : ℝ) + 2 ≤ (n : ℝ) ∧
      h_sub k < j.val ∧ j.val + h_sub k + 1 < n := by
    have hwLe := (hwAllBds k hk).2.2.2
    have h54 : (5 / 4 : ℝ) * w_tilde k * (n : ℝ) ≤ (5 / 16 : ℝ) * (n : ℝ) := by nlinarith only [hwLe, hnPos]
    have hLo : (5 / 4 : ℝ) * w_tilde k * (n : ℝ) + 2 ≤ (j.val : ℝ) := by linarith only [h54, hj1, hn1000]
    have hHi : (j.val : ℝ) + (5 / 4 : ℝ) * w_tilde k * (n : ℝ) + 2 ≤ (n : ℝ) := by linarith only [h54, hj2, hn1000]
    have hhLe : (h_sub k : ℝ) ≤ (7 / 8 : ℝ) * w_tilde k * (n : ℝ) := by
      have hNw : (2 * (h_sub k : ℝ) + 1) = (7 / 4 : ℝ) * w_tilde k * (n : ℝ) := by
        dsimp only [w_tilde, N_sub]; push_cast; field_simp [hnPos.ne']
      linarith only [hNw]
    have hwPos := (hwAllBds k hk).2.2.1
    have hhLtJ : h_sub k < j.val := by
      have h1 : (h_sub k : ℝ) < (j.val : ℝ) := by nlinarith only [hhLe, hLo, hwPos, hnPos]
      exact_mod_cast h1
    have hjhLtN : j.val + h_sub k + 1 < n := by
      have h1 : (j.val : ℝ) + (h_sub k : ℝ) + 1 < (n : ℝ) := by nlinarith only [hhLe, hHi, hwPos, hnPos]
      exact_mod_cast h1
    exact ⟨hLo, hHi, hhLtJ, hjhLtN⟩
  have hSubIdxLt (k : ℕ) (hk : k ≤ K) (i : Fin (N_sub k)) : (j.val - h_sub k) + i.val < n := by
    have h1 := (hjMargin k hk).2.2.1
    have h2 := (hjMargin k hk).2.2.2
    have hi : i.val < 2 * h_sub k + 1 := i.isLt
    omega
  -- Verify `L_step k`, `θ_step k`, `D_drift k`, `E_d2 k` bounds for all `k ≤ K`:
  have hL0Ge12 : 12 ≤ L_step 0 := by
    dsimp only [L_step]; rw [if_pos rfl]
    have h1 : ((12 : ℝ) ^ (-10 : ℤ)) ^ (-(1 / 10 : ℝ)) ≤ δ₀ ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδ₀Pos hδ₀12 (by norm_num)
    refine le_trans ?_ h1
    rw [show (12 : ℝ) ^ (-10 : ℤ) = (12 : ℝ) ^ (-(10 : ℝ)) by norm_cast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hLstepMono (k : ℕ) : L_step k ≤ L_step (k + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkPos
    · dsimp only [L_step, curvatureIterationAspect]
      rw [if_pos rfl, if_neg (by omega)]
      apply Real.rpow_le_rpow_of_exponent_ge hδ₀Pos hδ₀1
      simp only [Nat.zero_add, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + 1) := Real.sqrt_le_sqrt (by norm_num)
      exact neg_le_neg ((by norm_num : (1 / 10 : ℝ) ≤ 1).trans h1)
    · dsimp only [L_step]
      rw [if_neg (by omega), if_neg (by omega)]
      exact monotone_curvatureIterationAspect hδ₀Pos hδ₀1 (Nat.le_succ k)
  have hLstep12 (k : ℕ) : 12 ≤ L_step k := by
    induction k with
    | zero => exact hL0Ge12
    | succ k ih => exact ih.trans (hLstepMono k)
  have hLstepHi (k : ℕ) (hk : k ≤ K) : (7 / 4 : ℝ) * L_step k ≤ (N_sub k : ℝ) ^ ((1 : ℝ) / 4000) := by
    have hLleK : L_step k ≤ curvatureIterationAspect δ₀ K := by
      rcases Nat.eq_zero_or_pos k with rfl | hkPos
      · exact (hLstepMono 0).trans (by
          dsimp only [L_step]; rw [if_neg (by omega)]
          exact monotone_curvatureIterationAspect hδ₀Pos hδ₀1 hKPos)
      · dsimp only [L_step]; rw [if_neg (by omega)]
        exact monotone_curvatureIterationAspect hδ₀Pos hδ₀1 hk
    have hNpow : (n : ℝ) ^ ((1 : ℝ) / 5000 + (1 : ℝ) / 25000) ≤ (N_sub k : ℝ) ^ ((1 : ℝ) / 4000) := by
      have h1 : ((n : ℝ) ^ (1 - 1 / 25000 : ℝ)) ^ ((1 : ℝ) / 4000) ≤ (N_sub k : ℝ) ^ ((1 : ℝ) / 4000) :=
        Real.rpow_le_rpow (by positivity) (hNsubLo k hk) (by norm_num)
      refine le_trans ?_ h1
      rw [← Real.rpow_mul hnPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hExpLe : L_step k ≤ (n : ℝ) ^ ((1 : ℝ) / 5000) :=
      (hLleK.trans hB175.scale_bounds.aspect_upper).trans hExpAsp
    calc (7 / 4 : ℝ) * L_step k
        ≤ (n : ℝ) ^ ((1 : ℝ) / 25000) * (n : ℝ) ^ ((1 : ℝ) / 5000) :=
          mul_le_mul hBoxAspGe hExpLe (by linarith [hLstep12 k]) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 5000 + (1 : ℝ) / 25000) := by rw [← Real.rpow_add hnPos]; ring_nf
      _ ≤ (N_sub k : ℝ) ^ ((1 : ℝ) / 4000) := hNpow
  -- Step-0 and Step-(k+1) `θ_step * L_step^8 ≤ θ₀_step` bounds:
  have hθ0Small : θ_step 0 * L_step 0 ^ (8 : ℕ) ≤ θ₀_step := by
    dsimp only [θ_step, L_step]; rw [if_pos rfl]
    have hηLe : η ≤ δ₀ ^ 2 := by
      have h1 := Real.sq_sqrt hηPos.le
      nlinarith only [h1, hδ₀Lo, Real.sqrt_nonneg η]
    have hPow8 : (δ₀ ^ (-(1 / 10 : ℝ))) ^ (8 : ℕ) = δ₀ ^ (-(4 / 5 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hδ₀Pos.le]; norm_num
    rw [hPow8]
    calc 20 * η * δ₀ ^ (-(4 / 5 : ℝ))
        ≤ 20 * δ₀ ^ 2 * δ₀ ^ (-(4 / 5 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hηLe (by norm_num : (0 : ℝ) ≤ 20)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hδ₀Pos.le _)
      _ = 20 * δ₀ ^ ((6 : ℝ) / 5) := by
          rw [mul_assoc, ← Real.rpow_natCast δ₀ 2, ← Real.rpow_add hδ₀Pos]; norm_num
      _ ≤ 20 * δ₀ := by
          have h1 : δ₀ ^ ((6 : ℝ) / 5) ≤ δ₀ := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ₀Pos hδ₀1 (by norm_num : (1 : ℝ) ≤ 6 / 5)
          linarith only [h1]
      _ ≤ θ₀_step := hδ₀θ₀
  have hθSuccSmall (k : ℕ) (hk : k + 1 ≤ K) :
      0 < θ_step (k + 1) ∧ θ_step (k + 1) * L_step (k + 1) ^ (8 : ℕ) ≤ θ₀_step := by
    dsimp only [θ_step, L_step]; rw [if_neg (by omega)]
    have hθPos : 0 < curvatureIterationError c₀ C₀ δ₀ n k := by
      unfold curvatureIterationError curvatureIterationBoundaryError; positivity
    refine ⟨hθPos, ?_⟩
    have hPar := (hB175.parameter_bounds (k + 1) (by omega) hk).2
    rw [Nat.add_sub_cancel] at hPar
    have hLPos : 0 < curvatureIterationAspect δ₀ (k + 1) := by unfold curvatureIterationAspect; positivity
    have hLle : curvatureIterationAspect δ₀ (k + 1) ≤ (curvatureIterationError c₀ C₀ δ₀ n k) ^ (-(1 / 5000 : ℝ)) := by
      linarith only [hPar, hLPos]
    have hPow5000 : (curvatureIterationAspect δ₀ (k + 1)) ^ (5000 : ℕ) ≤ (curvatureIterationError c₀ C₀ δ₀ n k)⁻¹ := by
      have h1 := pow_le_pow_left₀ hLPos.le hLle 5000
      rw [← Real.rpow_mul_natCast hθPos.le, show -(1 / 5000 : ℝ) * ((5000 : ℕ) : ℝ) = -1 by norm_num,
        Real.rpow_neg_one] at h1
      exact h1
    have hProd1 : curvatureIterationError c₀ C₀ δ₀ n k * (curvatureIterationAspect δ₀ (k + 1)) ^ (5000 : ℕ) ≤ 1 := by
      calc curvatureIterationError c₀ C₀ δ₀ n k * (curvatureIterationAspect δ₀ (k + 1)) ^ (5000 : ℕ)
          ≤ curvatureIterationError c₀ C₀ δ₀ n k * (curvatureIterationError c₀ C₀ δ₀ n k)⁻¹ :=
            mul_le_mul_of_nonneg_left hPow5000 hθPos.le
        _ = 1 := mul_inv_cancel₀ hθPos.ne'
    have hLGeInv : δ₀⁻¹ ≤ curvatureIterationAspect δ₀ (k + 1) := by
      unfold curvatureIterationAspect
      rw [← Real.rpow_neg_one δ₀]
      apply Real.rpow_le_rpow_of_exponent_ge hδ₀Pos hδ₀1
      have h1 : (1 : ℝ) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) (k + 1)])
      exact neg_le_neg h1
    have hL1 : 1 ≤ curvatureIterationAspect δ₀ (k + 1) := curvatureIterationAspect_one_le hδ₀Pos hδ₀1 (k + 1)
    have hSplit : (curvatureIterationAspect δ₀ (k + 1)) ^ (8 : ℕ) * δ₀⁻¹ ≤
        (curvatureIterationAspect δ₀ (k + 1)) ^ (5000 : ℕ) := by
      have h9 : (curvatureIterationAspect δ₀ (k + 1)) ^ (9 : ℕ) ≤ (curvatureIterationAspect δ₀ (k + 1)) ^ (5000 : ℕ) :=
        pow_le_pow_right₀ hL1 (by omega)
      calc (curvatureIterationAspect δ₀ (k + 1)) ^ (8 : ℕ) * δ₀⁻¹
          ≤ (curvatureIterationAspect δ₀ (k + 1)) ^ (8 : ℕ) * curvatureIterationAspect δ₀ (k + 1) :=
            mul_le_mul_of_nonneg_left hLGeInv (by positivity)
        _ = (curvatureIterationAspect δ₀ (k + 1)) ^ (9 : ℕ) := by ring
        _ ≤ (curvatureIterationAspect δ₀ (k + 1)) ^ (5000 : ℕ) := h9
    have hMulδ : curvatureIterationError c₀ C₀ δ₀ n k * (curvatureIterationAspect δ₀ (k + 1)) ^ (8 : ℕ) * δ₀⁻¹ ≤ 1 := by
      calc _ = curvatureIterationError c₀ C₀ δ₀ n k * ((curvatureIterationAspect δ₀ (k + 1)) ^ (8 : ℕ) * δ₀⁻¹) := by ring
        _ ≤ curvatureIterationError c₀ C₀ δ₀ n k * (curvatureIterationAspect δ₀ (k + 1)) ^ (5000 : ℕ) :=
            mul_le_mul_of_nonneg_left hSplit hθPos.le
        _ ≤ 1 := hProd1
    have hLeδ : curvatureIterationError c₀ C₀ δ₀ n k * (curvatureIterationAspect δ₀ (k + 1)) ^ (8 : ℕ) ≤ δ₀ := by
      have := mul_le_mul_of_nonneg_right hMulδ hδ₀Pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hδ₀Pos.ne', mul_one, one_mul] at this
    linarith only [hLeδ, hδ₀θ₀, hδ₀Pos]
  -- Exact closed forms and bounds for `D_drift k` and `E_d2 k`:
  have hStep0Alg : (L_step 0) ^ 2 * θ_step 0 ≤ (1 / 5 : ℝ) * δ₀ ^ ((3 : ℝ) / 4) := by
    dsimp only [L_step, θ_step]; rw [if_pos rfl]
    have hηLe : η ≤ δ₀ ^ 2 := by nlinarith only [hδ₀Lo, Real.sq_sqrt hηPos.le, Real.sqrt_nonneg η]
    have hPow2 : (δ₀ ^ (-(1 / 10 : ℝ))) ^ (2 : ℕ) = δ₀ ^ (-(1 / 5 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hδ₀Pos.le]; norm_num
    rw [hPow2]
    have hDiffPow : δ₀ ^ ((21 : ℝ) / 20) ≤ 1 / 100 := by
      have h1 : δ₀ ^ ((21 : ℝ) / 20) ≤ δ₀ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ₀Pos hδ₀1 (by norm_num : (1 : ℝ) ≤ 21 / 20)
      exact h1.trans hδ₀100
    calc δ₀ ^ (-(1 / 5 : ℝ)) * (20 * η)
        ≤ δ₀ ^ (-(1 / 5 : ℝ)) * (20 * δ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hδ₀Pos.le _)
      _ = 20 * (δ₀ ^ ((21 : ℝ) / 20) * δ₀ ^ ((3 : ℝ) / 4)) := by
          rw [← Real.rpow_add hδ₀Pos, ← Real.rpow_natCast δ₀ 2]
          have h1 : δ₀ ^ (-(1 / 5 : ℝ)) * (20 * δ₀ ^ ((2 : ℕ) : ℝ)) = 20 * (δ₀ ^ (-(1 / 5 : ℝ)) * δ₀ ^ ((2 : ℕ) : ℝ)) := by ring
          rw [h1, ← Real.rpow_add hδ₀Pos]; norm_num
      _ ≤ 20 * ((1 / 100 : ℝ) * δ₀ ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDiffPow (Real.rpow_nonneg hδ₀Pos.le _)) (by norm_num)
      _ = (1 / 5 : ℝ) * δ₀ ^ ((3 : ℝ) / 4) := by ring
  have hDdriftForm (k : ℕ) :
      D_drift k = C_dr * L_step 0 ^ 2 * θ_step 0 +
        C_dr * ∑ i ∈ Finset.range k, (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4) := by
    induction k with
    | zero => simp [D_drift]
    | succ k ih =>
      change D_drift k + C_dr * (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4) = _
      rw [ih, Finset.sum_range_succ]; ring
  have hEd2Form (k : ℕ) :
      E_d2 k = 4 * C_d2_step * (δ₀ ^ ((3 : ℝ) / 4) +
        ∑ i ∈ Finset.range k, (curvatureIterationHeight i)⁻¹ *
          (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4)) := by
    induction k with
    | zero => simp [E_d2]
    | succ k ih =>
      change E_d2 k + 4 * C_d2_step * (curvatureIterationHeight k)⁻¹ *
        (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4) = _
      rw [ih, Finset.sum_range_succ]; ring
  have hDdriftBds (k : ℕ) (hk : k ≤ K) : 0 ≤ D_drift k ∧ D_drift k ≤ 1 / 4 := by
    rw [hDdriftForm k]
    have hTermNN (i : ℕ) : 0 ≤ (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4) :=
      Real.rpow_nonneg (by unfold curvatureIterationError curvatureIterationBoundaryError; positivity) _
    constructor
    · have hS : 0 ≤ ∑ i ∈ Finset.range k, (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4) :=
        Finset.sum_nonneg fun i _ => hTermNN i
      have h0 : 0 ≤ C_dr * L_step 0 ^ 2 * θ_step 0 := by dsimp only [θ_step]; positivity
      nlinarith only [hCdrPos, hS, h0]
    · have hSumLe : ∑ i ∈ Finset.range k, (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4) ≤
          ∑ i ∈ Finset.range K, (curvatureIterationHeight i)⁻¹ *
            (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4) := by
        have hSub : Finset.range k ⊆ Finset.range K := Finset.range_mono hk
        refine (Finset.sum_le_sum_of_subset_of_nonneg hSub fun i _ _ => hTermNN i).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        have hInv1 : (1 : ℝ) ≤ (curvatureIterationHeight i)⁻¹ := by
          have := curvatureIterationHeight_le_quarter i
          have := curvatureIterationHeight_pos i
          exact one_le_inv₀ this |>.mpr (by linarith)
        exact le_mul_of_one_le_left (hTermNN i) hInv1
      have hTotEq : δ₀ ^ ((3 : ℝ) / 4) +
          ∑ i ∈ Finset.range K, (curvatureIterationHeight i)⁻¹ *
            (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4) =
          curvatureIterationTotalError c₀ C₀ δ₀ n (K - 1) := by
        unfold curvatureIterationTotalError; rw [Nat.sub_add_cancel hKPos]
      have hFirst : L_step 0 ^ 2 * θ_step 0 ≤ δ₀ ^ ((3 : ℝ) / 4) :=
        hStep0Alg.trans (by linarith [Real.rpow_nonneg hδ₀Pos.le ((3 : ℝ) / 4)])
      calc C_dr * L_step 0 ^ 2 * θ_step 0 +
            C_dr * ∑ i ∈ Finset.range k, (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4)
          = C_dr * (L_step 0 ^ 2 * θ_step 0 +
            ∑ i ∈ Finset.range k, (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4)) := by ring
        _ ≤ C_dr * curvatureIterationTotalError c₀ C₀ δ₀ n (K - 1) := by
            rw [← hTotEq]; exact mul_le_mul_of_nonneg_left (add_le_add hFirst hSumLe) hCdrPos.le
        _ ≤ C_dr * (Real.sqrt δ₀ / 2) := mul_le_mul_of_nonneg_left hTotK.2 hCdrPos.le
        _ = (C_dr * Real.sqrt δ₀) / 2 := by ring
        _ ≤ 1 / 4 := by linarith [hδ₀Cdr]
  have hEd2Final : E_d2 K ≤ η ^ (1 / 6 : ℝ) + (Real.log (n : ℝ)) ^ (-(1 / 3 : ℝ)) := by
    rw [hEd2Form K]
    have hTotEq : δ₀ ^ ((3 : ℝ) / 4) +
        ∑ i ∈ Finset.range K, (curvatureIterationHeight i)⁻¹ *
          (curvatureIterationError c₀ C₀ δ₀ n i) ^ ((3 : ℝ) / 4) =
        curvatureIterationTotalError c₀ C₀ δ₀ n (K - 1) := by
      unfold curvatureIterationTotalError; rw [Nat.sub_add_cancel hKPos]
    rw [hTotEq]
    have h1 : 4 * C_d2_step * curvatureIterationTotalError c₀ C₀ δ₀ n (K - 1) ≤
        2 * C_d2_step * Real.sqrt δ₀ := by
      have := mul_le_mul_of_nonneg_left hTotK.2 (by positivity : (0 : ℝ) ≤ 4 * C_d2_step)
      linarith
    have h2 : 2 * C_d2_step * Real.sqrt δ₀ ≤
        8 * C_d2_step * Real.sqrt δ₀ + (n : ℝ) ^ (-(1 / 2 : ℝ)) + η := by
      have hRnn := Real.rpow_nonneg hnPos.le (-(1 / 2 : ℝ))
      have hSnn := Real.sqrt_nonneg δ₀
      nlinarith only [hRnn, hSnn, hCd2Pos, hηPos]
    exact (h1.trans h2).trans hTolη
  -- Step 4: Build the finite measurable net selector & deterministic PDE history tree!
  let ε_net : ℝ := (n : ℝ) ^ (-(19 / 20 : ℝ))
  have hεNetPos : 0 < ε_net := by dsimp only [ε_net]; positivity
  obtain ⟨M_net, gNet, sel, hgNet, hselMeas, hselClose, hselCov⟩ :=
    exists_measurable_net_selector m B (A ^ 2 + 10) hεNetPos
  -- Reference Airy profile `G₀` at `w_tilde 0`:
  have ⟨hΩ₀Open, hΩ₀Sub, hG₀CD, hG₀PDE, hG₀Slope, hG₀Ft, hG₀yy, hG₀Deriv, hG₀Trace⟩ :=
    hAiryZoom hs₀ hx₀ hw0In
  let G₀ (p : ℝ × ℝ) : ℝ := (w_tilde 0)⁻¹ * normalizedCurvatureProfile (s₀ + w_tilde 0 * p.1) (x₀ + w_tilde 0 * p.2)
  have hTreeScales (k : ℕ) (hk : k ≤ K) :
      0 < w_tilde k ∧ w_tilde k ≤ 1 / 4 ∧ 12 ≤ L_step k ∧ 0 < θ_step k ∧
      θ_step k * L_step k ^ (8 : ℕ) ≤ θ₀_step ∧ 0 ≤ D_drift k ∧ D_drift k ≤ 1 / 4 := by
    have ⟨_, _, hwPos, hwLe⟩ := hwAllBds k hk
    have ⟨hDnn, hDle⟩ := hDdriftBds k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkPos
    · exact ⟨hwPos, hwLe, hLstep12 0, by dsimp only [θ_step]; positivity, hθ0Small, hDnn, hDle⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have ⟨hθP, hθS⟩ := hθSuccSmall k' hk
      exact ⟨hwPos, hwLe, hLstep12 (k' + 1), hθP, hθS, hDnn, hDle⟩
  have hTreeStep0 : max C_grad_step C_d2_step * L_step 0 ^ 2 * θ_step 0 ≤ D_drift 0 ∧
      (w_tilde 0)⁻¹ * C_d2_step * L_step 0 ^ 2 * θ_step 0 ≤ E_d2 0 := by
    refine ⟨le_rfl, ?_⟩
    dsimp only [E_d2]
    have hw0Inv : (w_tilde 0)⁻¹ ≤ 5 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 5) hw0In.1; norm_num at this; exact this
    calc (w_tilde 0)⁻¹ * C_d2_step * L_step 0 ^ 2 * θ_step 0
        = (w_tilde 0)⁻¹ * C_d2_step * (L_step 0 ^ 2 * θ_step 0) := by ring
      _ ≤ 5 * C_d2_step * ((1 / 5 : ℝ) * δ₀ ^ ((3 : ℝ) / 4)) := by
          have h1 : (w_tilde 0)⁻¹ * C_d2_step ≤ 5 * C_d2_step := mul_le_mul_of_nonneg_right hw0Inv hCd2Pos.le
          exact mul_le_mul h1 hStep0Alg (by dsimp only [θ_step]; positivity) (by positivity)
      _ = C_d2_step * δ₀ ^ ((3 : ℝ) / 4) := by ring
      _ ≤ 4 * C_d2_step * δ₀ ^ ((3 : ℝ) / 4) := by
          nlinarith only [hCd2Pos, Real.rpow_nonneg hδ₀Pos.le ((3 : ℝ) / 4)]
  have hTreeStepSucc (k : ℕ) (hk : k + 1 ≤ K) :
      L_step k ≤ L_step (k + 1) ∧
      7 / 2 ≤ w_tilde k / w_tilde (k + 1) ∧ w_tilde k / w_tilde (k + 1) ≤ 9 / 2 ∧
      D_drift k + max C_grad_step C_d2_step * L_step (k + 1) ^ 2 * θ_step (k + 1) ≤ D_drift (k + 1) ∧
      E_d2 k + (w_tilde (k + 1))⁻¹ * C_d2_step * L_step (k + 1) ^ 2 * θ_step (k + 1) ≤ E_d2 (k + 1) := by
    have ⟨hθP, hθS⟩ := hθSuccSmall k hk
    have hL2θ : L_step (k + 1) ^ 2 * θ_step (k + 1) ≤ (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4) := by
      have hPow : (L_step (k + 1) ^ 2 * θ_step (k + 1) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ 1 ^ (4 : ℕ) := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hθP.le, show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num,
          Real.rpow_one, one_pow, mul_comm]
        exact hθS.trans hθ₀Le1
      have hLe1 : L_step (k + 1) ^ 2 * θ_step (k + 1) ^ ((1 : ℝ) / 4) ≤ 1 :=
        (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 4 ≠ 0)).mp hPow
      have hSplit : θ_step (k + 1) = θ_step (k + 1) ^ ((1 : ℝ) / 4) * θ_step (k + 1) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hθP]; norm_num
      calc L_step (k + 1) ^ 2 * θ_step (k + 1)
          = (L_step (k + 1) ^ 2 * θ_step (k + 1) ^ ((1 : ℝ) / 4)) * θ_step (k + 1) ^ ((3 : ℝ) / 4) := by
            conv_lhs => rw [hSplit]
            ring
        _ ≤ 1 * θ_step (k + 1) ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_right hLe1 (Real.rpow_nonneg hθP.le _)
        _ = (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4) := by rw [one_mul]
    have hwInvLe : (w_tilde (k + 1))⁻¹ ≤ 4 * (curvatureIterationHeight k)⁻¹ := by
      have h1 := (hwPosBds (k + 1) (by omega) hk).1
      have hInv := inv_anti₀ (curvatureIterationHeight_pos (k + 1)) h1
      rwa [curvatureIterationHeight_succ, inv_div, div_eq_mul_inv] at hInv
    refine ⟨hLstepMono k, (hRatioBds k hk).1, (hRatioBds k hk).2, ?_, ?_⟩
    · change D_drift k + C_dr * L_step (k + 1) ^ 2 * θ_step (k + 1) ≤
        D_drift k + C_dr * (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4)
      rw [mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hL2θ hCdrPos.le) _
    · change E_d2 k + (w_tilde (k + 1))⁻¹ * C_d2_step * L_step (k + 1) ^ 2 * θ_step (k + 1) ≤
        E_d2 k + 4 * C_d2_step * (curvatureIterationHeight k)⁻¹ * (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4)
      refine add_le_add_right ?_ _
      calc (w_tilde (k + 1))⁻¹ * C_d2_step * L_step (k + 1) ^ 2 * θ_step (k + 1)
          = C_d2_step * ((w_tilde (k + 1))⁻¹ * (L_step (k + 1) ^ 2 * θ_step (k + 1))) := by ring
        _ ≤ C_d2_step * ((4 * (curvatureIterationHeight k)⁻¹) *
            (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hwInvLe hL2θ (by positivity) (by have := curvatureIterationHeight_pos k; positivity))
              hCd2Pos.le
        _ = 4 * C_d2_step * (curvatureIterationHeight k)⁻¹ * (curvatureIterationError c₀ C₀ δ₀ n k) ^ ((3 : ℝ) / 4) := by ring
  obtain ⟨stepTree, hTree0, hTreeSucc⟩ :=
    exists_curvatureStep_tree hB hMGNN (le_max_right _ _) hCgradPos hCd2Pos hIntC40 hTriple
      hgNet hx₀ hΩ₀Open hΩ₀Sub hG₀CD hG₀PDE hG₀Slope hG₀Ft hG₀yy
      (fun m hm1 hm40 p hp => (hG₀Deriv m hm1 hm40 p hp).trans (le_max_left _ _))
      hG₀Trace hTreeScales hTreeStep0 hTreeStepSucc
  -- Step 5: Nested cut times `a_cut k < b_cut k` and exact coordinate identities!
  have hCutIn (k : ℕ) (hk : k ≤ K) :
      0 < ((s₀ - w_tilde k / (2 * L_step k)) / A + 1) / 2 ∧
      ((s₀ - w_tilde k / (2 * L_step k)) / A + 1) / 2 < ((s₀ + w_tilde k / (2 * L_step k)) / A + 1) / 2 ∧
      ((s₀ + w_tilde k / (2 * L_step k)) / A + 1) / 2 < 1 := by
    have ⟨_, _, hwPos, hwLe⟩ := hwAllBds k hk
    have hL12 := hLstep12 k
    have hHalfPos : 0 < w_tilde k / (2 * L_step k) := by positivity
    have hHalfLe : w_tilde k / (2 * L_step k) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hsLo : -A / 2 ≤ s₀ := hs₀.1
    have hsHi : s₀ ≤ A / 2 := hs₀.2
    refine ⟨?_, ?_, ?_⟩
    · have : -A < s₀ - w_tilde k / (2 * L_step k) := by linarith
      have hDiv : -1 < (s₀ - w_tilde k / (2 * L_step k)) / A := by
        rw [lt_div_iff₀ hAPos]; linarith
      linarith
    · have hDiv : (s₀ - w_tilde k / (2 * L_step k)) / A < (s₀ + w_tilde k / (2 * L_step k)) / A :=
        div_lt_div_of_pos_right (by linarith) hAPos
      linarith
    · have : s₀ + w_tilde k / (2 * L_step k) < A := by linarith
      have hDiv : (s₀ + w_tilde k / (2 * L_step k)) / A < 1 := (div_lt_one hAPos).mpr this
      linarith
  let a_cut (k : ℕ) : UnitTime :=
    if hk : k ≤ K then
      ⟨((s₀ - w_tilde k / (2 * L_step k)) / A + 1) / 2,
        ⟨(hCutIn k hk).1.le, ((hCutIn k hk).2.1.trans (hCutIn k hk).2.2).le⟩⟩
    else unitTimeZero
  let b_cut (k : ℕ) : UnitTime :=
    if hk : k ≤ K then
      ⟨((s₀ + w_tilde k / (2 * L_step k)) / A + 1) / 2,
        ⟨((hCutIn k hk).1.trans (hCutIn k hk).2.1).le, (hCutIn k hk).2.2.le⟩⟩
    else unitTimeOne
  have haCutVal (k : ℕ) (hk : k ≤ K) : (a_cut k : ℝ) = ((s₀ - w_tilde k / (2 * L_step k)) / A + 1) / 2 := by
    dsimp only [a_cut]; rw [dif_pos hk]
  have hbCutVal (k : ℕ) (hk : k ≤ K) : (b_cut k : ℝ) = ((s₀ + w_tilde k / (2 * L_step k)) / A + 1) / 2 := by
    dsimp only [b_cut]; rw [dif_pos hk]
  have habCut (k : ℕ) (hk : k ≤ K) : a_cut k < b_cut k := by
    show (a_cut k : ℝ) < (b_cut k : ℝ); rw [haCutVal k hk, hbCutVal k hk]; exact (hCutIn k hk).2.1
  have habWidth (k : ℕ) (hk : k ≤ K) : (b_cut k : ℝ) - (a_cut k : ℝ) = w_tilde k / (2 * A * L_step k) := by
    rw [haCutVal k hk, hbCutVal k hk]; field_simp [hAPos.ne', (show 0 < L_step k by linarith [hLstep12 k]).ne']; ring
  have hCutNested (l k : ℕ) (hlk : l ≤ k) (hk : k ≤ K) :
      (a_cut l : ℝ) ≤ (a_cut k : ℝ) ∧ (b_cut k : ℝ) ≤ (b_cut l : ℝ) := by
    have hMono : w_tilde k / (2 * L_step k) ≤ w_tilde l / (2 * L_step l) := by
      have hwDec : ∀ a b : ℕ, a ≤ b → b ≤ K → w_tilde b ≤ w_tilde a := by
        intro a b hab
        induction hab with
        | refl => intro _; exact le_rfl
        | step hle ih =>
          intro hb
          rename_i c
          have hR := (hRatioBds c hb).1
          have hwP := (hwAllBds (c + 1) hb).2.2.1
          have h1 : w_tilde (c + 1) ≤ w_tilde c := by
            have := (le_div_iff₀ hwP).mp hR; linarith
          exact h1.trans (ih (by omega))
      have hLInc : ∀ a b : ℕ, a ≤ b → L_step a ≤ L_step b := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hLstepMono _)
      have h1 := hwDec l k hlk hk
      have h2 := hLInc l k hlk
      have hLPosL : 0 < 2 * L_step l := by linarith [hLstep12 l]
      have hLPosK : 0 < 2 * L_step k := by linarith [hLstep12 k]
      have hwPosK := (hwAllBds k hk).2.2.1
      calc w_tilde k / (2 * L_step k) ≤ w_tilde l / (2 * L_step k) := div_le_div_of_nonneg_right h1 hLPosK.le
        _ ≤ w_tilde l / (2 * L_step l) := div_le_div_of_nonneg_left (by linarith) hLPosL (by linarith)
    rw [haCutVal l (hlk.trans hk), haCutVal k hk, hbCutVal l (hlk.trans hk), hbCutVal k hk]
    have hDivL : (s₀ - w_tilde l / (2 * L_step l)) / A ≤ (s₀ - w_tilde k / (2 * L_step k)) / A :=
      div_le_div_of_nonneg_right (by linarith) hAPos.le
    have hDivR : (s₀ + w_tilde k / (2 * L_step k)) / A ≤ (s₀ + w_tilde l / (2 * L_step l)) / A :=
      div_le_div_of_nonneg_right (by linarith) hAPos.le
    exact ⟨by linarith, by linarith⟩
  -- Time-coordinate conversion: `-A + 2 A * cut_u = s₀ + w_tilde k * t_u`!
  have hCutTimePhys (k : ℕ) (hk : k ≤ K) (u : UnitTime) :
      let w_t : ℝ := 1 / (2 * L_step k)
      let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
      let cut_u : UnitTime := bridgeCutTime (a_cut k) (b_cut k) (habCut k hk).le u;
      -A + 2 * A * (cut_u : ℝ) = s₀ + w_tilde k * t_u := by
    intro w_t t_u cut_u
    have hCutVal : (cut_u : ℝ) = (a_cut k : ℝ) + ((b_cut k : ℝ) - (a_cut k : ℝ)) * (u : ℝ) := rfl
    rw [hCutVal, habWidth k hk, haCutVal k hk]
    dsimp only [t_u, w_t]
    have hLkPos : 0 < L_step k := by linarith [hLstep12 k]
    field_simp [hAPos.ne', hLkPos.ne']; ring
  -- Nested `UnitTime` inclusion: every `u` in step `k + 1` maps to `u'` in step `k` with `t_{u'} = r_k⁻¹ * t_u`!
  have hCutLift (k : ℕ) (hk : k + 1 ≤ K) (u : UnitTime) :
      let w_tk : ℝ := 1 / (2 * L_step k)
      let w_t1 : ℝ := 1 / (2 * L_step (k + 1))
      let r_k : ℝ := w_tilde k / w_tilde (k + 1)
      let t_u : ℝ := -w_t1 + 2 * w_t1 * (u : ℝ)
      let cut_u : UnitTime := bridgeCutTime (a_cut (k + 1)) (b_cut (k + 1)) (habCut (k + 1) hk).le u
      ∃ u' : UnitTime,
        bridgeCutTime (a_cut k) (b_cut k) (habCut k (by omega)).le u' = cut_u ∧
        -w_tk + 2 * w_tk * (u' : ℝ) = r_k⁻¹ * t_u := by
    intro w_tk w_t1 r_k t_u cut_u
    have hNst := hCutNested k (k + 1) (Nat.le_succ k) hk
    have hDenPos : 0 < (b_cut k : ℝ) - (a_cut k : ℝ) := sub_pos.mpr (habCut k (by omega))
    have hCutInK : (cut_u : ℝ) ∈ Icc (a_cut k : ℝ) (b_cut k : ℝ) := by
      have hC : (cut_u : ℝ) = (a_cut (k + 1) : ℝ) + ((b_cut (k + 1) : ℝ) - (a_cut (k + 1) : ℝ)) * (u : ℝ) := rfl
      have hd1 : 0 ≤ (b_cut (k + 1) : ℝ) - (a_cut (k + 1) : ℝ) := sub_nonneg.mpr (habCut (k + 1) hk).le
      exact ⟨by nlinarith only [hC, hNst.1, u.property.1, hd1], by nlinarith only [hC, hNst.2, u.property.2, hd1]⟩
    let u' : UnitTime := ⟨((cut_u : ℝ) - (a_cut k : ℝ)) / ((b_cut k : ℝ) - (a_cut k : ℝ)),
      ⟨div_nonneg (sub_nonneg.mpr hCutInK.1) hDenPos.le, (div_le_one hDenPos).mpr (by linarith [hCutInK.2])⟩⟩
    have hEqCut : bridgeCutTime (a_cut k) (b_cut k) (habCut k (by omega)).le u' = cut_u := by
      apply Subtype.ext
      change (a_cut k : ℝ) + ((b_cut k : ℝ) - (a_cut k : ℝ)) * (((cut_u : ℝ) - (a_cut k : ℝ)) / ((b_cut k : ℝ) - (a_cut k : ℝ))) = _
      rw [mul_div_cancel₀ _ hDenPos.ne']; ring
    have hEqT : -w_tk + 2 * w_tk * (u' : ℝ) = r_k⁻¹ * t_u := by
      have hP1 := hCutTimePhys (k + 1) hk u
      have hP0 := hCutTimePhys k (by omega) u'
      rw [hEqCut] at hP0
      have hEqS : s₀ + w_tilde k * (-w_tk + 2 * w_tk * (u' : ℝ)) = s₀ + w_tilde (k + 1) * t_u := by
        linarith [hP0, hP1]
      have hwkPos := (hwAllBds k (by omega)).2.2.1
      have hw1Pos := (hwAllBds (k + 1) hk).2.2.1
      dsimp only [r_k]; rw [inv_div]
      have hSub : w_tilde k * (-w_tk + 2 * w_tk * (u' : ℝ)) = w_tilde (k + 1) * t_u := by linarith
      calc -w_tk + 2 * w_tk * (u' : ℝ)
          = (w_tilde k)⁻¹ * (w_tilde k * (-w_tk + 2 * w_tk * (u' : ℝ))) := by field_simp [hwkPos.ne']
        _ = (w_tilde k)⁻¹ * (w_tilde (k + 1) * t_u) := by rw [hSub]
        _ = w_tilde (k + 1) / w_tilde k * t_u := by ring
    exact ⟨u', hEqCut, hEqT⟩
  -- Step 6: Define the scaled slice map `Z_scaled`, exact algebraic error bounds, and shifted events `P', E', A', C'`!
  let Z_scaled (Z : Block m) (t : UnitTime) : Fin n → ℝ := fun i => (onScaleTime n ^ 2)⁻¹ * Z i t
  let E_full : Set (Block m) := {Z : Block m | ∀ i : Fin n, ∀ u : UnitTime,
    |(onScaleTime n ^ 2)⁻¹ * Z i u -
      normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))| ≤ 3 * η}
  -- Uniform bound on `normalizedCurvatureProfile` on `[-A, A] × [0, 1]` giving `|Z_scaled Z u i| ≤ A^2 + 9`:
  have hZscaledBd (Z : Block m) (hZ : Z ∈ E_full) (u : UnitTime) (i : Fin n) :
      |Z_scaled Z u i| ≤ (A ^ 2 + 10) - ε_net := by
    have h1 := hZ i u
    have hProf : |normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))| ≤ A ^ 2 + 6 := by
      unfold normalizedCurvatureProfile curvatureBoundaryProfile
      have hsAbs : |-A + 2 * A * (u : ℝ)| ≤ A := abs_le.mpr ⟨by nlinarith only [u.property.1, hAPos], by nlinarith only [u.property.2, hAPos]⟩
      have hsSq : (-A + 2 * A * (u : ℝ)) ^ 2 / Real.sqrt 2 ≤ A ^ 2 := by
        have hS1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hSqLe : (-A + 2 * A * (u : ℝ)) ^ 2 ≤ A ^ 2 := by nlinarith only [(abs_le.mp hsAbs).1, (abs_le.mp hsAbs).2]
        exact (div_le_self (sq_nonneg _) hS1).trans hSqLe
      have hxIn : ((i.val : ℝ) + 1) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hnPos).mpr (by exact_mod_cast i.isLt)⟩
      have hPow23 : (((i.val : ℝ) + 1) / (n : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ 2 := by
        have hLe2 : ((i.val : ℝ) + 1) / (n : ℝ) + 1 ≤ 2 := by linarith only [hxIn.2]
        have h1' : (((i.val : ℝ) + 1) / (n : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by linarith only [hxIn.1]) hLe2 (by norm_num)
        exact h1'.trans (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) / 3 ≤ 1))
      have hCLe3 : airyRankConstant ≤ 3 := by
        have hCube := airyRankConstant_cube
        have hPi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        have hS1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have h3 : airyRankConstant ^ 3 ≤ (3 : ℝ) ^ 3 := by
          rw [hCube, div_le_iff₀ (by positivity)]
          have hPi2 : Real.pi ^ 2 ≤ 16 := by nlinarith only [Real.pi_pos, hPi4]
          nlinarith only [hPi2, hS1]
        exact (pow_le_pow_iff_left₀ airyRankConstant_pos.le (by norm_num) (by decide : 3 ≠ 0)).mp h3
      have hNeg : -((-A + 2 * A * (u : ℝ)) ^ 2 / Real.sqrt 2) -
          airyRankConstant * (((i.val : ℝ) + 1) / (n : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ 0 := by
        have hA' : 0 ≤ (-A + 2 * A * (u : ℝ)) ^ 2 / Real.sqrt 2 := by positivity
        have hB' : 0 ≤ airyRankConstant * (((i.val : ℝ) + 1) / (n : ℝ) + 1) ^ ((2 : ℝ) / 3) :=
          mul_nonneg airyRankConstant_pos.le (Real.rpow_nonneg (by linarith [hxIn.1]) _)
        linarith
      rw [abs_of_nonpos hNeg]
      have hProd : airyRankConstant * (((i.val : ℝ) + 1) / (n : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ 6 := by
        calc airyRankConstant * (((i.val : ℝ) + 1) / (n : ℝ) + 1) ^ ((2 : ℝ) / 3)
            ≤ 3 * 2 := mul_le_mul hCLe3 hPow23 (Real.rpow_nonneg (by linarith [hxIn.1]) _) (by norm_num)
          _ = 6 := by norm_num
      linarith
    have hTri := abs_sub_le (Z_scaled Z u i)
      (normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))) 0
    rw [sub_zero, sub_zero] at hTri
    have hεLe1 : ε_net ≤ 1 := by dsimp only [ε_net]; linarith [hPow19Sm, hη100]
    linarith [hTri, h1, hProf, hη100, hεLe1]
  -- Algebraic noise & tail bounds for every `k ≤ K`:
  have hNoiseBd (k : ℕ) (hk : k ≤ K) :
      ε_side k ≤ (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ)) ∧
      (7 / 2 : ℝ) * (N_sub k : ℝ) ^ (-(9 / 10 : ℝ)) ≤ (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ)) ∧
      (B + 4) / (w_tilde k * (n : ℝ)) ≤ (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ)) ∧
      2 * (N_sub k : ℝ) ^ (-(23 : ℝ)) ≤ (n : ℝ) ^ (-(20 : ℝ)) := by
    have hwLo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 25000 : ℝ)) ≤ w_tilde k := by
      have h1 := (hwAllBds k hk).1
      have h2 := hHeightLo k hk
      nlinarith only [h1, h2, Real.rpow_nonneg hnPos.le (-(1 / 25000 : ℝ))]
    have hwPos := (hwAllBds k hk).2.2.1
    have hInvW : (w_tilde k)⁻¹ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 25000) := by
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 25000 : ℝ))) hwLo
      refine h1.trans_eq ?_
      rw [mul_inv, Real.rpow_neg hnPos.le, inv_inv]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [ε_side]; rw [div_eq_mul_inv]
      calc 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) * (w_tilde k)⁻¹
          ≤ 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) * (2 * (n : ℝ) ^ ((1 : ℝ) / 25000)) :=
            mul_le_mul_of_nonneg_left hInvW (by positivity)
        _ = 4 * (n : ℝ) ^ (-(19 / 20 : ℝ) + 1 / 25000) := by rw [Real.rpow_add hnPos]; ring
        _ ≤ 4 * (n : ℝ) ^ (-(13 / 15 : ℝ) - 1 / 20) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
        _ = (4 * (n : ℝ) ^ (-(1 / 20 : ℝ))) * (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hnPos]; ring
        _ ≤ (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnPos.le _)
            have h1 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ (200 * (B + 10))⁻¹ := by
              rw [Real.rpow_neg hnPos.le]; exact inv_anti₀ (by positivity) hErr1Ge
            have h2 : 4 * (200 * (B + 10))⁻¹ ≤ 1 / 100 := by
              rw [mul_inv_le_iff₀ (by positivity)]; linarith only [hB]
            linarith only [h2, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)]
    · have hN910 : (N_sub k : ℝ) ^ (-(9 / 10 : ℝ)) ≤ ((n : ℝ) ^ (1 - 1 / 25000 : ℝ)) ^ (-(9 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hNsubLo k hk) (by norm_num)
      rw [← Real.rpow_mul hnPos.le] at hN910
      calc (7 / 2 : ℝ) * (N_sub k : ℝ) ^ (-(9 / 10 : ℝ))
          ≤ (7 / 2 : ℝ) * (n : ℝ) ^ ((1 - 1 / 25000 : ℝ) * -(9 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_left hN910 (by norm_num)
        _ ≤ (7 / 2 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ) - 1 / 50) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
        _ = ((7 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 50 : ℝ))) * (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hnPos]; ring
        _ ≤ (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnPos.le _)
            have h1 : (n : ℝ) ^ (-(1 / 50 : ℝ)) ≤ (100 * (B + 10))⁻¹ := by
              rw [Real.rpow_neg hnPos.le]; exact inv_anti₀ (by positivity) hErr2Ge
            have h2 : (7 / 2 : ℝ) * (100 * (B + 10))⁻¹ ≤ 1 / 100 := by
              rw [mul_inv_le_iff₀ (by positivity)]; linarith only [hB]
            linarith only [h2, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    · rw [div_eq_mul_inv, mul_inv]
      calc (B + 4) * ((w_tilde k)⁻¹ * (n : ℝ)⁻¹)
          ≤ (B + 4) * (2 * (n : ℝ) ^ ((1 : ℝ) / 25000) * (n : ℝ) ^ (-(1 : ℝ))) := by
            rw [Real.rpow_neg_one]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInvW (by positivity)) (by linarith only [hB])
        _ = (2 * (B + 4)) * (n : ℝ) ^ ((1 : ℝ) / 25000 + (-1 : ℝ)) := by rw [Real.rpow_add hnPos]; ring
        _ ≤ (2 * (B + 4)) * (n : ℝ) ^ (-(13 / 15 : ℝ) - 1 / 20) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by linarith only [hB])
        _ = ((2 * (B + 4)) * (n : ℝ) ^ (-(1 / 20 : ℝ))) * (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hnPos]; ring
        _ ≤ (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnPos.le _)
            have h1 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ (200 * (B + 10))⁻¹ := by
              rw [Real.rpow_neg hnPos.le]; exact inv_anti₀ (by positivity) hErr1Ge
            have h2 : (2 * (B + 4)) * (200 * (B + 10))⁻¹ ≤ 1 / 100 := by
              rw [mul_inv_le_iff₀ (by positivity)]; linarith only [hB]
            linarith only [h2, mul_le_mul_of_nonneg_left h1 (by linarith only [hB] : (0 : ℝ) ≤ 2 * (B + 4))]
    · have hN23 : (N_sub k : ℝ) ^ (-(23 : ℝ)) ≤ ((n : ℝ) ^ (1 - 1 / 25000 : ℝ)) ^ (-(23 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hNsubLo k hk) (by norm_num)
      rw [← Real.rpow_mul hnPos.le] at hN23
      calc 2 * (N_sub k : ℝ) ^ (-(23 : ℝ))
          ≤ 2 * (n : ℝ) ^ ((1 - 1 / 25000 : ℝ) * -(23 : ℝ)) := mul_le_mul_of_nonneg_left hN23 (by norm_num)
        _ ≤ 2 * (n : ℝ) ^ (-(20 : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
        _ = (2 * (n : ℝ)⁻¹) * (n : ℝ) ^ (-(20 : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hnPos, Real.rpow_neg_one]; ring
        _ ≤ 1 * (n : ℝ) ^ (-(20 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnPos.le _)
            rw [mul_inv_le_iff₀ hnPos]; linarith
        _ = (n : ℝ) ^ (-(20 : ℝ)) := one_mul _
  -- Exponential forgetting bound matching `curvatureIterationBoundaryError`:
  have hExpStepBd (k : ℕ) :
      c_bar⁻¹ * Real.exp (-c_bar * (L_step k) ^ ((1 : ℝ) / 8)) ≤
        (1 / 5 : ℝ) * curvatureIterationBoundaryError c₀ C₀ δ₀ k := by
    unfold curvatureIterationBoundaryError
    have hEqC : (1 / 5 : ℝ) * (5 * C₀ * Real.exp (-(c₀ / 2) * curvatureIterationAspect δ₀ k ^ (1 / 80 : ℝ))) =
        c_bar⁻¹ * Real.exp (-c_bar * curvatureIterationAspect δ₀ k ^ (1 / 80 : ℝ)) := by
      dsimp only [c₀, C₀]
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [hEqC]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hPowGe : curvatureIterationAspect δ₀ k ^ (1 / 80 : ℝ) ≤ (L_step k) ^ ((1 : ℝ) / 8) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkPos
      · dsimp only [L_step, curvatureIterationAspect]
        rw [if_pos rfl]
        rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num, Real.sqrt_one, ← Real.rpow_mul hδ₀Pos.le,
          ← Real.rpow_mul hδ₀Pos.le]; norm_num
      · dsimp only [L_step]; rw [if_neg (by omega)]
        exact Real.rpow_le_rpow_of_exponent_le (curvatureIterationAspect_one_le hδ₀Pos hδ₀1 k) (by norm_num)
    nlinarith only [hcbarPos, hPowGe]
  -- Define shifted induction events `P', E', A', C' : ℕ → Set (Block m)`!
  let y_sub (k : ℕ) (i : Fin (N_sub k)) : ℝ := -(7 / 8 : ℝ) + (7 / 4 : ℝ) * (((i.val : ℝ) + 1 / 2) / (N_sub k : ℝ))
  let MatchesHist (k : ℕ) (hist : Fin (k + 1) → Fin M_net × Fin M_net) (Z : Block m) : Prop :=
    ∀ l : Fin (k + 1), sel (Z_scaled Z (a_cut l.val)) = some (hist l).1 ∧
      sel (Z_scaled Z (b_cut l.val)) = some (hist l).2
  let GoodBoxAt (k : ℕ) (Z : Block m) : Prop :=
    ∀ (hk : k ≤ K) (hist : Fin (k + 1) → Fin M_net × Fin M_net) (hValid : (stepTree k hist).isSome),
      MatchesHist k hist Z →
      let sol := (stepTree k hist).get hValid
      let w_t : ℝ := 1 / (2 * L_step k)
      ∀ i : Fin (N_sub k), ∀ u : UnitTime,
        let idx : Fin n := ⟨(j.val - h_sub k) + i.val, hSubIdxLt k hk i⟩
        let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
        let cut_u : UnitTime := bridgeCutTime (a_cut k) (b_cut k) (habCut k hk).le u
        sol.F_lo (t_u, y_sub k i) - ε_side k - (7 / 2 : ℝ) * (N_sub k : ℝ) ^ (-(9 / 10 : ℝ)) ≤
          (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) ∧
        (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) ≤
          sol.F_up (t_u, y_sub k i) + ε_side k + (7 / 2 : ℝ) * (N_sub k : ℝ) ^ (-(9 / 10 : ℝ))
  let C' (k : ℕ) : Set (Block m) :=
    match k with
    | 0 => univ
    | k' + 1 => {Z : Block m | GoodBoxAt k' Z}
  let P' : ℕ → Set (Block m) :=
    Nat.rec E_full fun k prev =>
      (prev ∩ {Z : Block m | ∃ hist : Fin (k + 1) → Fin M_net × Fin M_net,
        MatchesHist k hist Z ∧ (stepTree k hist).isSome}) ∩ C' (k + 1)
  let A' (k : ℕ) : Set (Block m) :=
    match k with
    | 0 => E_full
    | k' + 1 => P' k' ∩ {Z : Block m | ∃ hist : Fin (k' + 1) → Fin M_net × Fin M_net,
        MatchesHist k' hist Z ∧ (stepTree k' hist).isSome}
  have hPSubFull (k : ℕ) : P' k ⊆ E_full := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact fun Z hZ => ih hZ.1.1
  have hNext (k : ℕ) (_ : k < K + 1) : P' (k + 1) = A' (k + 1) ∩ C' (k + 1) := rfl
  -- Exact grid coordinate identity `y_sub k i = (idx - j) / (w_tilde k * n)`:
  have hySubEq (k : ℕ) (hk : k ≤ K) (i : Fin (N_sub k)) :
      let idx : Fin n := ⟨(j.val - h_sub k) + i.val, hSubIdxLt k hk i⟩
      y_sub k i = ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ)) := by
    intro idx
    have hhLtJ := (hjMargin k hk).2.2.1
    have hCast : (idx.val : ℝ) - (j.val : ℝ) = (i.val : ℝ) - (h_sub k : ℝ) := by
      dsimp only [idx]
      rw [Nat.cast_add, Nat.cast_sub hhLtJ.le]; ring
    rw [hCast]
    have hNsubPos : (0 : ℝ) < (N_sub k : ℝ) := by dsimp only [N_sub]; positivity
    dsimp only [y_sub, w_tilde, N_sub]
    push_cast
    field_simp [hnPos.ne', (show (2 : ℝ) * (h_sub k : ℝ) + 1 ≠ 0 by positivity)]
    ring
  -- Helper: given `y_k = (idx - j) / (w_tilde (k+1) * n) ∈ [-5/4, 5/4]` and `k + 1 ≤ K`, find `i_prev : Fin (N_sub k)`
  -- such that `idx = (j - h_sub k) + i_prev` and `y_sub k i_prev ∈ [-1/2, 1/2]`!
  have hGridLiftPrev (k : ℕ) (hk : k + 1 ≤ K) (idx : Fin n)
      (hyIn : ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k + 1) * (n : ℝ)) ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
      ∃ i_prev : Fin (N_sub k),
        (j.val - h_sub k) + i_prev.val = idx.val ∧
        y_sub k i_prev ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        y_sub k i_prev = (w_tilde k / w_tilde (k + 1))⁻¹ *
          (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k + 1) * (n : ℝ))) := by
    have hw1Pos := (hwAllBds (k + 1) hk).2.2.1
    have hwkPos := (hwAllBds k (by omega)).2.2.1
    have hrLo := (hRatioBds k hk).1
    have hrPos : 0 < w_tilde k / w_tilde (k + 1) := div_pos hwkPos hw1Pos
    have hRatioY : ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ)) =
        (w_tilde k / w_tilde (k + 1))⁻¹ * (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k + 1) * (n : ℝ))) := by
      field_simp [hw1Pos.ne', hwkPos.ne', hnPos.ne']
    have hyPrevIn : ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ)) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      rw [hRatioY]
      have hInvLe : (w_tilde k / w_tilde (k + 1))⁻¹ ≤ 2 / 7 :=
        (inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 2) hrLo).trans_eq (by norm_num)
      have hAbs : |((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k + 1) * (n : ℝ))| ≤ 5 / 4 := abs_le.mpr hyIn
      have hProd : |(w_tilde k / w_tilde (k + 1))⁻¹ * (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k + 1) * (n : ℝ)))| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hrPos)]
        calc (w_tilde k / w_tilde (k + 1))⁻¹ * _ ≤ (2 / 7 : ℝ) * (5 / 4 : ℝ) :=
              mul_le_mul hInvLe hAbs (abs_nonneg _) (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      exact abs_le.mp hProd
    have hDiffLe : |(idx.val : ℝ) - (j.val : ℝ)| ≤ (h_sub k : ℝ) := by
      have h1 : |(idx.val : ℝ) - (j.val : ℝ)| ≤ (1 / 2 : ℝ) * (w_tilde k * (n : ℝ)) := by
        have hA := abs_le.mpr hyPrevIn
        rw [abs_div, abs_of_pos (mul_pos hwkPos hnPos), div_le_iff₀ (mul_pos hwkPos hnPos)] at hA
        exact hA
      have hNw : (2 * (h_sub k : ℝ) + 1) = (7 / 4 : ℝ) * w_tilde k * (n : ℝ) := by
        dsimp only [w_tilde, N_sub]; push_cast; field_simp [hnPos.ne']
      have hWkN : (100 : ℝ) ≤ w_tilde k * (n : ℝ) := by
        have h1 := hSubFloorN k (by omega)
        have h2 := mul_le_mul_of_nonneg_right (hwAllBds k (by omega)).1 hnPos.le
        linarith only [h1, h2]
      linarith
    have hhLtJ := (hjMargin k (by omega)).2.2.1
    have hIdxLo : j.val - h_sub k ≤ idx.val := by
      have h1 : (j.val : ℝ) - (h_sub k : ℝ) ≤ (idx.val : ℝ) := by linarith [(abs_le.mp hDiffLe).1]
      rw [← Nat.cast_sub hhLtJ.le] at h1; exact_mod_cast h1
    have hIdxHi : idx.val - (j.val - h_sub k) < N_sub k := by
      have h1 : (idx.val : ℝ) ≤ (j.val : ℝ) + (h_sub k : ℝ) := by linarith [(abs_le.mp hDiffLe).2]
      have h2 : idx.val ≤ j.val + h_sub k := by exact_mod_cast h1
      dsimp only [N_sub]; omega
    let i_prev : Fin (N_sub k) := ⟨idx.val - (j.val - h_sub k), hIdxHi⟩
    have hEqIdx : (j.val - h_sub k) + i_prev.val = idx.val := by dsimp only [i_prev]; omega
    have hyEq : y_sub k i_prev = ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ)) := by
      have h := hySubEq k (by omega) i_prev
      dsimp only at h; rw [hEqIdx] at h; exact h
    exact ⟨i_prev, hEqIdx, hyEq ▸ hyPrevIn, hyEq.trans hRatioY⟩
  -- Step 7: Verify the 3 probability bounds (`hBase`, `hA`, `hC`) for `measure_compl_curvatureIteration_le`!
  have hBase : V L (P' 0)ᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-(20 : ℝ))) := by
    have hCompl : (P' 0)ᶜ = {Z : Block m | ∃ i : Fin n, ∃ u : UnitTime,
        3 * η < |(onScaleTime n ^ 2)⁻¹ * Z i u -
          normalizedCurvatureProfile (-A + 2 * A * (u : ℝ)) (((i.val : ℝ) + 1) / (n : ℝ))|} := by
      change E_fullᶜ = _
      ext Z; simp only [E_full, mem_compl_iff, mem_setOf_eq, not_forall, not_le]
    rw [hCompl]
    refine (hFullConc L hL hProb).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hA : ∀ k < K + 1, V L (P' k \ A' (k + 1)) ≤ 2 * ENNReal.ofReal ((n : ℝ) ^ (-(20 : ℝ))) := by
    intro k hkLt
    have hkK : k ≤ K := by omega
    obtain ⟨F_L, _, hFLc, hFLg⟩ := hSmooth (a_cut k)
    obtain ⟨F_R, _, hFRc, hFRg⟩ := hSmooth (b_cut k)
    have hIncl : P' k \ A' (k + 1) ⊆ F_Lᶜ ∪ F_Rᶜ := by
      intro Z ⟨hZPk, hZNotA⟩
      by_contra hNotU
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hNotU
      rcases hNotU with ⟨hZFL, hZFR⟩
      have hZFull : Z ∈ E_full := hPSubFull k hZPk
      -- Extract net selections `(r_L, r_R)` at `(a_cut k, b_cut k)`!
      obtain ⟨r_L, hrL⟩ := hselCov (Z_scaled Z (a_cut k)) (hZscaledBd Z hZFull (a_cut k))
        (by
          obtain ⟨g, hg, hvg⟩ := hFLg Z hZFL
          exact ⟨g, hg, fun i => by simpa only [Z_scaled, hOnScaleInv] using hvg i⟩)
      obtain ⟨r_R, hrR⟩ := hselCov (Z_scaled Z (b_cut k)) (hZscaledBd Z hZFull (b_cut k))
        (by
          obtain ⟨g, hg, hvg⟩ := hFRg Z hZFR
          exact ⟨g, hg, fun i => by simpa only [Z_scaled, hOnScaleInv] using hvg i⟩)
      -- Zoomed net profiles `gL_z, gR_z` are `C¹` with derivative `≤ B`:
      have hwPos := (hwAllBds k hkK).2.2.1
      have hwLe := (hwAllBds k hkK).2.2.2
      have ⟨hUyOpen, hUySub, hgLCD, hgLD⟩ := spatialProfileClass_zoom_contDiffOn hBPos.le hx₀ hwPos hwLe (hgNet r_L)
      have ⟨_, _, hgRCD, hgRD⟩ := spatialProfileClass_zoom_contDiffOn hBPos.le hx₀ hwPos hwLe (hgNet r_R)
      let gL_z (y : ℝ) : ℝ := (w_tilde k)⁻¹ * gNet r_L (x₀ + w_tilde k * y)
      let gR_z (y : ℝ) : ℝ := (w_tilde k)⁻¹ * gNet r_R (x₀ + w_tilde k * y)
      have hgLD1 (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
          HasDerivWithinAt gL_z (deriv gL_z y) (Icc (-(5 / 4 : ℝ)) (5 / 4)) y ∧ |deriv gL_z y| ≤ B := by
        have hAt := (hgLCD.contDiffAt (hUyOpen.mem_nhds (hUySub hy))).differentiableAt (by norm_num)
        refine ⟨hAt.hasDerivAt.hasDerivWithinAt, ?_⟩
        simpa only [iteratedDeriv_one] using hgLD 1 le_rfl (by omega) y hy
      have hgRD1 (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
          HasDerivWithinAt gR_z (deriv gR_z y) (Icc (-(5 / 4 : ℝ)) (5 / 4)) y ∧ |deriv gR_z y| ≤ B := by
        have hAt := (hgRCD.contDiffAt (hUyOpen.mem_nhds (hUySub hy))).differentiableAt (by norm_num)
        refine ⟨hAt.hasDerivAt.hasDerivWithinAt, ?_⟩
        simpa only [iteratedDeriv_one] using hgRD 1 le_rfl (by omega) y hy
      have hGridX (idx : Fin n) :
          x₀ + w_tilde k * (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ))) = ((idx.val : ℝ) + 1) / (n : ℝ) := by
        dsimp only [x₀]; field_simp [hwPos.ne', hnPos.ne']; ring
      have hNetGridL (idx : Fin n) :
          |(w_tilde k)⁻¹ * Z_scaled Z (a_cut k) idx -
            gL_z (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ)))| ≤ ε_side k := by
        dsimp only [gL_z, ε_side]
        rw [hGridX idx, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hwPos),
          show 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) / w_tilde k = (w_tilde k)⁻¹ * (2 * ε_net) by dsimp only [ε_net]; ring]
        exact mul_le_mul_of_nonneg_left (hselClose _ _ hrL idx) (inv_nonneg.mpr hwPos.le)
      have hNetGridR (idx : Fin n) :
          |(w_tilde k)⁻¹ * Z_scaled Z (b_cut k) idx -
            gR_z (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ)))| ≤ ε_side k := by
        dsimp only [gR_z, ε_side]
        rw [hGridX idx, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hwPos),
          show 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) / w_tilde k = (w_tilde k)⁻¹ * (2 * ε_net) by dsimp only [ε_net]; ring]
        exact mul_le_mul_of_nonneg_left (hselClose _ _ hrR idx) (inv_nonneg.mpr hwPos.le)
      -- Split `k = 0` vs `k = k' + 1` to extend the valid history and contradict `hZNotA`!
      cases k with
      | zero =>
        let hist : Fin 1 → Fin M_net × Fin M_net := fun _ => (r_L, r_R)
        have hMatch : MatchesHist 0 hist Z := fun l => by fin_cases l; exact ⟨hrL, hrR⟩
        have hG₀D (s_t : ℝ) (hs_t : s_t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
            (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
            HasDerivWithinAt (fun z => G₀ (s_t, z)) (deriv (fun z => G₀ (s_t, z)) y) (Icc (-(5 / 4 : ℝ)) (5 / 4)) y ∧
            |deriv (fun z => G₀ (s_t, z)) y| ≤ 4 := by
          have hAt := ((hG₀CD.of_le (m := 1) (by norm_num)).contDiffAt (hΩ₀Open.mem_nhds (hΩ₀Sub ⟨hs_t, hy⟩))).comp y
            (contDiffAt_const.prodMk contDiffAt_id)
          have hSl := hG₀Slope (s_t, y) (hΩ₀Sub ⟨hs_t, hy⟩)
          refine ⟨(hAt.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt, ?_⟩
          change |inverseHeightPartialY G₀ (s_t, y)| ≤ 4
          rw [← abs_neg, abs_of_pos (by linarith [hSl.1])]; linarith [hSl.2]
        have hwt0Le : 1 / (2 * L_step 0) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith [hLstep12 0]) (by norm_num)]; linarith [hLstep12 0]
        have hGridG₀ (side : Bool) (idx : Fin n)
            (hyIn : ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde 0 * (n : ℝ)) ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
            let t_s : ℝ := if side then 1 / (2 * L_step 0) else -(1 / (2 * L_step 0))
            let g_s : ℝ → ℝ := if side then gR_z else gL_z
            |g_s (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde 0 * (n : ℝ))) -
              G₀ (t_s, ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde 0 * (n : ℝ)))| ≤ 15 * η + ε_side 0 := by
          intro t_s g_s
          let u_s : UnitTime := if side then b_cut 0 else a_cut 0
          have hTimeEq : -A + 2 * A * (u_s : ℝ) = s₀ + w_tilde 0 * t_s := by
            cases side
            · simp only [u_s, t_s, Bool.false_eq_true, ↓reduceIte]; rw [haCutVal 0 hkK]; field_simp [hAPos.ne', (show 0 < L_step 0 by linarith only [hLstep12 0]).ne']; ring
            · simp only [u_s, t_s, ↓reduceIte]; rw [hbCutVal 0 hkK]; field_simp [hAPos.ne', (show 0 < L_step 0 by linarith only [hLstep12 0]).ne']; ring
          have hG₀Eq : G₀ (t_s, ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde 0 * (n : ℝ))) =
              (w_tilde 0)⁻¹ * normalizedCurvatureProfile (-A + 2 * A * (u_s : ℝ)) (((idx.val : ℝ) + 1) / (n : ℝ)) := by
            dsimp only [G₀]; rw [hTimeEq, hGridX idx]
          rw [hG₀Eq]
          have hZCl := hZFull idx u_s
          have hZSc : |(w_tilde 0)⁻¹ * Z_scaled Z u_s idx -
              (w_tilde 0)⁻¹ * normalizedCurvatureProfile (-A + 2 * A * (u_s : ℝ)) (((idx.val : ℝ) + 1) / (n : ℝ))| ≤ 15 * η := by
            rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hwPos)]
            have hw0Inv : (w_tilde 0)⁻¹ ≤ 5 := by
              have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 5) hw0In.1; norm_num at this; exact this
            calc (w_tilde 0)⁻¹ * _ ≤ 5 * (3 * η) := mul_le_mul hw0Inv hZCl (abs_nonneg _) (by norm_num)
              _ = 15 * η := by ring
          have hNet : |(w_tilde 0)⁻¹ * Z_scaled Z u_s idx -
              g_s (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde 0 * (n : ℝ)))| ≤ ε_side 0 := by
            cases side
            · exact hNetGridL idx
            · exact hNetGridR idx
          have hTri := abs_sub_le (g_s (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde 0 * (n : ℝ))))
            ((w_tilde 0)⁻¹ * Z_scaled Z u_s idx)
            ((w_tilde 0)⁻¹ * normalizedCurvatureProfile (-A + 2 * A * (u_s : ℝ)) (((idx.val : ℝ) + 1) / (n : ℝ)))
          rw [abs_sub_comm] at hNet
          linarith only [hTri, hNet, hZSc]
        have hErr0Le : 15 * η + ε_side 0 + (B + 4) / (w_tilde 0 * (n : ℝ)) ≤ θ_step 0 := by
          dsimp only [θ_step, ε_side]
          have hw0Inv : (w_tilde 0)⁻¹ ≤ 5 := by
            have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 5) hw0In.1; norm_num at this; exact this
          have h1 : 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) / w_tilde 0 ≤ η := by
            rw [div_eq_mul_inv]
            calc 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) * (w_tilde 0)⁻¹
                ≤ 2 * (η / 100) * 5 := mul_le_mul (mul_le_mul_of_nonneg_left hPow19Sm.le (by norm_num)) hw0Inv (by positivity) (by positivity)
              _ ≤ η := by linarith
          have h2 : (B + 4) / (w_tilde 0 * (n : ℝ)) ≤ η := by
            rw [div_eq_mul_inv, mul_inv]
            calc (B + 4) * ((w_tilde 0)⁻¹ * (n : ℝ)⁻¹)
                ≤ (B + 4) * (5 * (η / (100 * (B + 10)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hw0Inv hInvNSm.le (by positivity) (by norm_num)) (by linarith)
              _ ≤ η := by
                  have hRat : (B + 4) * 5 ≤ 100 * (B + 10) := by linarith
                  have hDiv : (B + 4) * 5 / (100 * (B + 10)) ≤ 1 := (div_le_one (by positivity)).mpr hRat
                  have hEq : (B + 4) * (5 * (η / (100 * (B + 10)))) = ((B + 4) * 5 / (100 * (B + 10))) * η := by ring
                  rw [hEq]; nlinarith only [hDiv, hηPos]
          linarith
        have hValid0 : (stepTree 0 hist).isSome := by
          rw [(hTree0 hist).1]
          intro y hy
          have hwt0Pos : 0 < 1 / (2 * L_step 0) := div_pos zero_lt_one (by linarith only [hLstep12 0])
          have hL := (grid_to_interval_diff_bound (Nat.succ_pos m) hwPos hBPos.le (by norm_num)
            (hjMargin 0 hkK).1 (hjMargin 0 hkK).2.1 hgLD1
            (hG₀D (-(1 / (2 * L_step 0))) ⟨by linarith only [hwt0Le], by linarith only [hwt0Pos]⟩)
            (hGridG₀ false) y hy).trans hErr0Le
          have hR := (grid_to_interval_diff_bound (Nat.succ_pos m) hwPos hBPos.le (by norm_num)
            (hjMargin 0 hkK).1 (hjMargin 0 hkK).2.1 hgRD1
            (hG₀D (1 / (2 * L_step 0)) ⟨by linarith only [hwt0Pos], by linarith only [hwt0Le]⟩)
            (hGridG₀ true) y hy).trans hErr0Le
          exact ⟨hL, hR⟩
        exact hZNotA ⟨hZPk, ⟨hist, hMatch, hValid0⟩⟩
      | succ k' =>
        -- Extract previous history `prev_hist` and `prev` solution from `hZPk : Z ∈ P' (k' + 1)`!
        have hZPkCopy : Z ∈ P' (k' + 1) := hZPk
        rcases hZPkCopy with ⟨⟨_, ⟨prev_hist, hPrevMatch, hPrevValid⟩⟩, hPrevBox⟩
        let prev := (stepTree k' prev_hist).get hPrevValid
        have hPrevSome : stepTree k' prev_hist = some prev := (Option.some_get hPrevValid).symm
        let hist : Fin (k' + 2) → Fin M_net × Fin M_net := Fin.snoc prev_hist (r_L, r_R)
        have hHistInit : (fun l : Fin (k' + 1) => hist l.castSucc) = prev_hist := by
          funext l; simp only [hist, Fin.snoc_castSucc]
        have hHistLast : hist (Fin.last (k' + 1)) = (r_L, r_R) := by
          simp only [hist, Fin.snoc_last]
        have hMatch : MatchesHist (k' + 1) hist Z := fun l => by
          refine Fin.lastCases ?_ (fun l' => ?_) l
          · rw [hHistLast]; exact ⟨hrL, hrR⟩
          · rw [show hist l'.castSucc = prev_hist l' from congrFun hHistInit l']
            exact hPrevMatch l'
        -- Zoom `prev.F` to `G_next(p) = r_k' * prev.F (r_k'⁻¹ * p.1, r_k'⁻¹ * p.2)`!
        let r_k' : ℝ := w_tilde k' / w_tilde (k' + 1)
        have hrPos : 0 < r_k' := div_pos (hwAllBds k' (by omega)).2.2.1 hwPos
        let G_next (p : ℝ × ℝ) : ℝ := r_k' * prev.F (r_k'⁻¹ * p.1, r_k'⁻¹ * p.2)
        have ⟨hΩGOpen, hR54Sub, hGCD, _, hGSlope, _, _, _, _⟩ :=
          zoom_pde_step_props (L_prev := L_step k') (L_next := L_step (k' + 1)) (r := r_k')
            (c_lo := (1 / 2 : ℝ) - D_drift k') (c_hi := 2 + D_drift k')
            (M_t := (2 * A + 1) + D_drift k') (M_yy := 1 + D_drift k') (M_G := M_G)
            (by linarith [hLstep12 k']) (hLstepMono k') (hRatioBds k' hkK).1 (hRatioBds k' hkK).2 hMGNN
            prev.F_cd40
            (fun p hp => prev.F_pde p (by
              have h1 : 1 / (4 * L_step k') < 1 / (2 * L_step k') := by
                rw [div_lt_div_iff₀ (by linarith [hLstep12 k']) (by linarith [hLstep12 k'])]; linarith [hLstep12 k']
              exact ⟨⟨by linarith [hp.1.1, h1], by linarith [hp.1.2, h1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩))
            prev.F_slope_int prev.F_ft_int prev.F_yy_int prev.F_norm40
        have hGnextD (s_t : ℝ) (hs_t : s_t ∈ Icc (-(1 / (2 * L_step (k' + 1)))) (1 / (2 * L_step (k' + 1))))
            (y : ℝ) (hy : y ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
            HasDerivWithinAt (fun z => G_next (s_t, z)) (deriv (fun z => G_next (s_t, z)) y) (Icc (-(5 / 4 : ℝ)) (5 / 4)) y ∧
            |deriv (fun z => G_next (s_t, z)) y| ≤ 4 := by
          have hAt := ((hGCD.of_le (m := 1) (by norm_num)).contDiffAt (hΩGOpen.mem_nhds (hR54Sub ⟨hs_t, hy⟩))).comp y
            (contDiffAt_const.prodMk contDiffAt_id)
          have hSl := hGSlope (s_t, y) (hR54Sub ⟨hs_t, hy⟩)
          have hDle := (hDdriftBds k' (by omega)).2
          refine ⟨(hAt.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt, ?_⟩
          change |inverseHeightPartialY G_next (s_t, y)| ≤ 4
          rw [← abs_neg, abs_of_pos (by linarith [hSl.1, hDle])]; linarith [hSl.2, hDle]
        let E_grid : ℝ := r_k' * (c_bar⁻¹ * Real.exp (-c_bar * (L_step k') ^ ((1 : ℝ) / 8)) +
            ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ))) + ε_side (k' + 1)
        have hGridNext (side : Bool) (idx : Fin n)
            (hyIn : ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ)) ∈ Icc (-(5 / 4 : ℝ)) (5 / 4)) :
            let t_s : ℝ := if side then 1 / (2 * L_step (k' + 1)) else -(1 / (2 * L_step (k' + 1)))
            let g_s : ℝ → ℝ := if side then gR_z else gL_z
            |g_s (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ))) -
              G_next (t_s, ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ)))| ≤ E_grid := by
          intro t_s g_s
          obtain ⟨i_prev, hIdxEq, hyPrevMid, hyPrevEq⟩ := hGridLiftPrev k' hkK idx hyIn
          let u_side : UnitTime := if side then unitTimeOne else unitTimeZero
          obtain ⟨u', hu'Cut, hu'T⟩ := hCutLift k' hkK u_side
          have hCutSide : bridgeCutTime (a_cut (k' + 1)) (b_cut (k' + 1)) (habCut (k' + 1) hkK).le u_side =
              (if side then b_cut (k' + 1) else a_cut (k' + 1)) := by
            cases side
            · simp [u_side, bridgeCutTime_zero]
            · simp [u_side, bridgeCutTime_one]
          have htSide : -(1 / (2 * L_step (k' + 1))) + 2 * (1 / (2 * L_step (k' + 1))) * (u_side : ℝ) = t_s := by
            cases side
            · simp only [u_side, t_s, Bool.false_eq_true, ↓reduceIte]
              change -(1 / (2 * L_step (k' + 1))) + 2 * (1 / (2 * L_step (k' + 1))) * 0 = _; ring
            · simp only [u_side, t_s, ↓reduceIte]
              change -(1 / (2 * L_step (k' + 1))) + 2 * (1 / (2 * L_step (k' + 1))) * 1 = _; ring
          rw [htSide] at hu'T
          have hBoxBd := hPrevBox (by omega) prev_hist hPrevValid hPrevMatch i_prev u'
          dsimp only at hBoxBd
          have hIdxFin : (⟨(j.val - h_sub k') + i_prev.val, hSubIdxLt k' (by omega) i_prev⟩ : Fin n) = idx :=
            Fin.ext hIdxEq
          rw [hIdxFin, hu'Cut, hCutSide, hu'T] at hBoxBd
          have hPtMid : (r_k'⁻¹ * t_s, y_sub k' i_prev) ∈
              Icc (-(1 / (2 * L_step k'))) (1 / (2 * L_step k')) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
            refine ⟨?_, hyPrevMid⟩
            rw [← hu'T]
            have hwtP : 0 < 1 / (2 * L_step k') := div_pos zero_lt_one (by linarith only [hLstep12 k'])
            exact ⟨by nlinarith only [u'.property.1, hwtP], by nlinarith only [u'.property.2, hwtP]⟩
          have hUpM := prev.F_up_mid _ hPtMid
          have hLoM := prev.F_lo_mid _ hPtMid
          have hZPrev : |(w_tilde k')⁻¹ * Z_scaled Z (if side then b_cut (k' + 1) else a_cut (k' + 1)) idx -
              prev.F (r_k'⁻¹ * t_s, y_sub k' i_prev)| ≤
              c_bar⁻¹ * Real.exp (-c_bar * (L_step k') ^ ((1 : ℝ) / 8)) +
              ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ)) := by
            dsimp only [Z_scaled]
            have ⟨hU1, hU2⟩ := abs_le.mp hUpM
            have ⟨hL1, hL2⟩ := abs_le.mp hLoM
            exact abs_le.mpr ⟨by linarith [hBoxBd.1, hL1], by linarith [hBoxBd.2, hU2]⟩
          have hZNext : |(w_tilde (k' + 1))⁻¹ * Z_scaled Z (if side then b_cut (k' + 1) else a_cut (k' + 1)) idx -
              G_next (t_s, ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ)))| ≤
              r_k' * (c_bar⁻¹ * Real.exp (-c_bar * (L_step k') ^ ((1 : ℝ) / 8)) +
                ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ))) := by
            have hEq : (w_tilde (k' + 1))⁻¹ * Z_scaled Z (if side then b_cut (k' + 1) else a_cut (k' + 1)) idx -
                G_next (t_s, ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ))) =
                r_k' * ((w_tilde k')⁻¹ * Z_scaled Z (if side then b_cut (k' + 1) else a_cut (k' + 1)) idx -
                  prev.F (r_k'⁻¹ * t_s, y_sub k' i_prev)) := by
              dsimp only [G_next, r_k']; rw [hyPrevEq]
              have hwkPos := (hwAllBds k' (by omega)).2.2.1
              field_simp [hwkPos.ne', hwPos.ne']
            rw [hEq, abs_mul, abs_of_pos hrPos]
            exact mul_le_mul_of_nonneg_left hZPrev hrPos.le
          have hNet : |(w_tilde (k' + 1))⁻¹ * Z_scaled Z (if side then b_cut (k' + 1) else a_cut (k' + 1)) idx -
              g_s (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ)))| ≤ ε_side (k' + 1) := by
            cases side
            · exact hNetGridL idx
            · exact hNetGridR idx
          have hTri := abs_sub_le (g_s (((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ))))
            ((w_tilde (k' + 1))⁻¹ * Z_scaled Z (if side then b_cut (k' + 1) else a_cut (k' + 1)) idx)
            (G_next (t_s, ((idx.val : ℝ) - (j.val : ℝ)) / (w_tilde (k' + 1) * (n : ℝ))))
          rw [abs_sub_comm] at hNet
          dsimp only [E_grid]; linarith only [hTri, hNet, hZNext]
        have hErrNextLe : E_grid + (B + 4) / (w_tilde (k' + 1) * (n : ℝ)) ≤ θ_step (k' + 1) := by
          dsimp only [E_grid, θ_step, curvatureIterationError]
          have hrHi : r_k' ≤ 9 / 2 := (hRatioBds k' hkK).2
          have hExp1 : r_k' * (c_bar⁻¹ * Real.exp (-c_bar * (L_step k') ^ ((1 : ℝ) / 8))) ≤
              curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by
            have hE := hExpStepBd k'
            have hBNN : 0 ≤ curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by
              unfold curvatureIterationBoundaryError; positivity
            calc r_k' * _ ≤ (9 / 2 : ℝ) * ((1 / 5 : ℝ) * curvatureIterationBoundaryError c₀ C₀ δ₀ k') :=
                  mul_le_mul hrHi hE (by positivity) (by norm_num)
              _ ≤ curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by linarith
          have ⟨hN1a, hN1b, _, _⟩ := hNoiseBd k' (by omega)
          have ⟨hN2a, _, hN2c, _⟩ := hNoiseBd (k' + 1) hkK
          have hAlg : r_k' * (ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ))) +
              ε_side (k' + 1) + (B + 4) / (w_tilde (k' + 1) * (n : ℝ)) ≤ (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
            have hRk5 : r_k' * (ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ))) ≤
                (9 / 2 : ℝ) * ((2 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ))) :=
              mul_le_mul hrHi (by linarith) (by dsimp only [ε_side]; positivity) (by norm_num)
            have hPowNN := Real.rpow_nonneg hnPos.le (-(13 / 15 : ℝ))
            linarith
          linarith
        have hValidNext : (stepTree (k' + 1) hist).isSome := by
          rw [(hTreeSucc k' hkK hist).1]
          refine ⟨prev, by rw [hHistInit]; exact hPrevSome, fun y hy => ?_⟩
          have hwt1Pos : 0 < 1 / (2 * L_step (k' + 1)) := div_pos zero_lt_one (by linarith only [hLstep12 (k' + 1)])
          have hL := (grid_to_interval_diff_bound (Nat.succ_pos m) hwPos hBPos.le (by norm_num)
            (hjMargin (k' + 1) hkK).1 (hjMargin (k' + 1) hkK).2.1 hgLD1
            (hGnextD (-(1 / (2 * L_step (k' + 1)))) ⟨le_rfl, by linarith only [hwt1Pos]⟩)
            (hGridNext false) y hy).trans hErrNextLe
          have hR := (grid_to_interval_diff_bound (Nat.succ_pos m) hwPos hBPos.le (by norm_num)
            (hjMargin (k' + 1) hkK).1 (hjMargin (k' + 1) hkK).2.1 hgRD1
            (hGnextD (1 / (2 * L_step (k' + 1))) ⟨by linarith only [hwt1Pos], le_rfl⟩)
            (hGridNext true) y hy).trans hErrNextLe
          rw [hHistLast]
          exact ⟨hL, hR⟩
        exact hZNotA ⟨hZPk, ⟨hist, hMatch, hValidNext⟩⟩
    exact (measure_mono hIncl).trans ((measure_union_le _ _).trans (by
      calc V L F_Lᶜ + V L F_Rᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-(20 : ℝ))) + ENNReal.ofReal ((n : ℝ) ^ (-(20 : ℝ))) :=
            add_le_add hFLc hFRc
        _ = 2 * ENNReal.ofReal ((n : ℝ) ^ (-(20 : ℝ))) := (two_mul _).symm))
  have hC : ∀ k < K + 1, V L (A' (k + 1) \ C' (k + 1)) ≤ ENNReal.ofReal ((n : ℝ) ^ (-(20 : ℝ))) := by
    intro k hkLt
    have hkK : k ≤ K := by omega
    have hwPos := (hwAllBds k hkK).2.2.1
    have hLkPos : 0 < L_step k := by linarith [hLstep12 k]
    let w_t : ℝ := 1 / (2 * L_step k)
    let H_k := {hist : Fin (k + 1) → Fin M_net × Fin M_net // (stepTree k hist).isSome}
    -- Continuous exterior evaluation maps `extSliceLeft / extSliceRight` for `l : Fin (k + 1)`:
    have haPosK : 0 < (a_cut k : ℝ) := by rw [haCutVal k hkK]; exact (hCutIn k hkK).1
    have hbLtK : (b_cut k : ℝ) < 1 := by rw [hbCutVal k hkK]; exact (hCutIn k hkK).2.2
    let uL_p (l : Fin (k + 1)) : UnitTime :=
      ⟨(a_cut l.val : ℝ) / (a_cut k : ℝ),
        ⟨div_nonneg (a_cut l.val).property.1 haPosK.le,
         (div_le_one haPosK).mpr (hCutNested l.val k (Nat.lt_succ_iff.mp l.isLt) hkK).1⟩⟩
    let uR_p (l : Fin (k + 1)) : UnitTime :=
      ⟨((b_cut l.val : ℝ) - (b_cut k : ℝ)) / (1 - (b_cut k : ℝ)),
        ⟨div_nonneg (sub_nonneg.mpr (hCutNested l.val k (Nat.lt_succ_iff.mp l.isLt) hkK).2) (by linarith),
         (div_le_one (by linarith)).mpr (by linarith [(b_cut l.val).property.2])⟩⟩
    let extSliceL (l : Fin (k + 1)) (o : ExteriorBridgeFamily n) : Fin n → ℝ :=
      fun idx => (onScaleTime n ^ 2)⁻¹ * (o idx).1 (uL_p l)
    let extSliceR (l : Fin (k + 1)) (o : ExteriorBridgeFamily n) : Fin n → ℝ :=
      fun idx => (onScaleTime n ^ 2)⁻¹ * (o idx).2 (uR_p l)
    have hExtSliceLCont (l : Fin (k + 1)) : Continuous (extSliceL l) := by
      refine continuous_pi fun idx => ?_
      have hPath : Continuous (fun o : ExteriorBridgeFamily n => (o idx).1) :=
        continuous_fst.comp (continuous_apply idx)
      have hEval : Continuous (fun o : ExteriorBridgeFamily n => (o idx).1 (uL_p l)) :=
        (continuous_eval_const (uL_p l)).comp hPath
      exact continuous_const.mul hEval
    have hExtSliceRCont (l : Fin (k + 1)) : Continuous (extSliceR l) := by
      refine continuous_pi fun idx => ?_
      have hPath : Continuous (fun o : ExteriorBridgeFamily n => (o idx).2) :=
        continuous_snd.comp (continuous_apply idx)
      have hEval : Continuous (fun o : ExteriorBridgeFamily n => (o idx).2 (uR_p l)) :=
        (continuous_eval_const (uR_p l)).comp hPath
      exact continuous_const.mul hEval
    let G_ext (h : H_k) : Set (ExteriorBridgeFamily n) :=
      {o | ∀ l : Fin (k + 1), sel (extSliceL l o) = some (h.val l).1 ∧ sel (extSliceR l o) = some (h.val l).2}
    have hGextM (h : H_k) : MeasurableSet (G_ext h) := by
      have hEq : G_ext h = ⋂ l : Fin (k + 1),
          (extSliceL l ⁻¹' {v | sel v = some (h.val l).1}) ∩
          (extSliceR l ⁻¹' {v | sel v = some (h.val l).2}) := by
        ext o; simp [G_ext]
      rw [hEq]
      exact MeasurableSet.iInter fun l =>
        ((hExtSliceLCont l).measurable (hselMeas _)).inter ((hExtSliceRCont l).measurable (hselMeas _))
    have hDisj : Pairwise (fun h₁ h₂ : H_k => Disjoint (G_ext h₁) (G_ext h₂)) := by
      intro h₁ h₂ hne
      rw [Set.disjoint_left]
      intro o ho₁ ho₂
      apply hne; apply Subtype.ext; funext l
      have h1 := (ho₁ l).1.symm.trans (ho₂ l).1
      have h2 := (ho₁ l).2.symm.trans (ho₂ l).2
      exact Prod.ext (Option.some.inj h1) (Option.some.inj h2)
    let F_up_h (h : H_k) : ℝ × ℝ → ℝ := ((stepTree k h.val).get h.property).F_up
    let F_lo_h (h : H_k) : ℝ × ℝ → ℝ := ((stepTree k h.val).get h.property).F_lo
    -- Check `hBarriers` and `hEndBd` for `curvatureStep_oneBox_concentration`:
    have hBarriers (h : H_k) :
        ContDiffOn ℝ 36 (F_up_h h) (Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) ∧
        (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation (F_up_h h) p) ∧
        (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
          (1 / 8 : ℝ) ≤ -inverseHeightPartialY (F_up_h h) p ∧ -inverseHeightPartialY (F_up_h h) p ≤ 8) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 36 → ∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16),
          ‖iteratedFDerivWithin ℝ m (F_up_h h) (Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) p‖ ≤
            C_36_box * (L_step k) ^ (m - 1)) ∧
        ContDiffOn ℝ 36 (F_lo_h h) (Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) ∧
        (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16), SatisfiesInverseHeightEquation (F_lo_h h) p) ∧
        (∀ p ∈ Ioo (-w_t) w_t ×ˢ Ioo (-(15 / 16 : ℝ)) (15 / 16),
          (1 / 8 : ℝ) ≤ -inverseHeightPartialY (F_lo_h h) p ∧ -inverseHeightPartialY (F_lo_h h) p ≤ 8) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 36 → ∀ p ∈ Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16),
          ‖iteratedFDerivWithin ℝ m (F_lo_h h) (Icc (-w_t) w_t ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) p‖ ≤
            C_36_box * (L_step k) ^ (m - 1)) := by
      let sol := (stepTree k h.val).get h.property
      refine ⟨sol.F_up_cd36, sol.F_up_pde, sol.F_up_slope,
        fun m hm1 hm36 p hp => (sol.F_up_norm36 m hm1 hm36 p hp).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        sol.F_lo_cd36, sol.F_lo_pde, sol.F_lo_slope,
        fun m hm1 hm36 p hp => (sol.F_lo_norm36 m hm1 hm36 p hp).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
    have hEndBd (h : H_k) (o : ExteriorBridgeFamily n) (ho : o ∈ G_ext h) (i : Fin (N_sub k)) :
        let idx : Fin n := ⟨(j.val - h_sub k) + i.val, hSubIdxLt k hkK i⟩
        F_lo_h h (-w_t, y_sub k i) - ε_side k ≤ (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorLeftEndpoint o idx) ∧
        (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorLeftEndpoint o idx) ≤ F_up_h h (-w_t, y_sub k i) + ε_side k ∧
        F_lo_h h (w_t, y_sub k i) - ε_side k ≤ (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorRightEndpoint o idx) ∧
        (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorRightEndpoint o idx) ≤ F_up_h h (w_t, y_sub k i) + ε_side k := by
      intro idx
      let sol := (stepTree k h.val).get h.property
      have hSome : stepTree k h.val = some sol := (Option.some_get h.property).symm
      have hgLR : sol.g_L = (fun y => (w_tilde k)⁻¹ * gNet (h.val (Fin.last k)).1 (x₀ + w_tilde k * y)) ∧
          sol.g_R = (fun y => (w_tilde k)⁻¹ * gNet (h.val (Fin.last k)).2 (x₀ + w_tilde k * y)) := by
        cases k with
        | zero => exact ⟨(hTree0 h.val).2 sol hSome |>.2.1, (hTree0 h.val).2 sol hSome |>.2.2⟩
        | succ k' =>
          obtain ⟨_, _, _, h2, h3⟩ := (hTreeSucc k' hkK h.val).2 sol hSome
          exact ⟨h2, h3⟩
      have huL1 : uL_p (Fin.last k) = unitTimeOne := by
        apply Subtype.ext; change (a_cut k : ℝ) / (a_cut k : ℝ) = 1; exact div_self haPosK.ne'
      have huR0 : uR_p (Fin.last k) = unitTimeZero := by
        apply Subtype.ext; change ((b_cut k : ℝ) - (b_cut k : ℝ)) / (1 - (b_cut k : ℝ)) = 0; simp
      have hSelL := hselClose _ _ (ho (Fin.last k)).1 idx
      have hSelR := hselClose _ _ (ho (Fin.last k)).2 idx
      dsimp only [extSliceL, extSliceR] at hSelL hSelR
      rw [huL1] at hSelL; rw [huR0] at hSelR
      have hyIn78 : y_sub k i ∈ Icc (-(7 / 8 : ℝ)) (7 / 8) := by
        dsimp only [y_sub]
        have hNsubPos : (0 : ℝ) < (N_sub k : ℝ) := by dsimp only [N_sub]; positivity
        have h1 : (0 : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (N_sub k : ℝ) := by positivity
        have h2 : ((i.val : ℝ) + 1 / 2) / (N_sub k : ℝ) ≤ 1 := by
          rw [div_le_one hNsubPos]
          have hLt : (i.val : ℝ) + 1 ≤ (N_sub k : ℝ) := by exact_mod_cast i.isLt
          linarith only [hLt]
        exact ⟨by linarith only [h1], by linarith only [h2]⟩
      have hxEq : x₀ + w_tilde k * y_sub k i = ((idx.val : ℝ) + 1) / (n : ℝ) := by
        rw [hySubEq k hkK i]; dsimp only [x₀]; field_simp [hwPos.ne', hnPos.ne']; ring
      have hDivL : |(w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorLeftEndpoint o idx) - sol.g_L (y_sub k i)| ≤ ε_side k := by
        rw [hgLR.1]; dsimp only [exteriorLeftEndpoint, ε_side]
        rw [hxEq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hwPos),
          show 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) / w_tilde k = (w_tilde k)⁻¹ * (2 * ε_net) by dsimp only [ε_net]; ring]
        exact mul_le_mul_of_nonneg_left hSelL (inv_nonneg.mpr hwPos.le)
      have hDivR : |(w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * exteriorRightEndpoint o idx) - sol.g_R (y_sub k i)| ≤ ε_side k := by
        rw [hgLR.2]; dsimp only [exteriorRightEndpoint, ε_side]
        rw [hxEq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hwPos),
          show 2 * (n : ℝ) ^ (-(19 / 20 : ℝ)) / w_tilde k = (w_tilde k)⁻¹ * (2 * ε_net) by dsimp only [ε_net]; ring]
        exact mul_le_mul_of_nonneg_left hSelR (inv_nonneg.mpr hwPos.le)
      have ⟨hL1, hL2⟩ := abs_le.mp hDivL
      have ⟨hR1, hR2⟩ := abs_le.mp hDivR
      have hUp := sol.F_up_end (y_sub k i) hyIn78
      have hLo := sol.F_lo_end (y_sub k i) hyIn78
      exact ⟨by linarith [hLo.1], by linarith [hUp.1], by linarith [hLo.2], by linarith [hUp.2]⟩
    -- Prove `A' (k + 1) \ C' (k + 1)` is contained in the union event of `curvatureStep_oneBox_concentration`!
    let idxTop : Fin n := ⟨j.val - h_sub k - 1, by have := (hjMargin k hkK).2.2.1; omega⟩
    let idxBot : Fin n := ⟨j.val + h_sub k + 1, (hjMargin k hkK).2.2.2⟩
    have hIncl : A' (k + 1) \ C' (k + 1) ⊆
        ⋃ h : H_k, {Z : Block m |
          bridgeFamilyExterior (a_cut k) (b_cut k) Z ∈ G_ext h ∧
          (∀ u : UnitTime,
            let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
            let cut_u : UnitTime := bridgeCutTime (a_cut k) (b_cut k) (habCut k hkK).le u
            F_lo_h h (t_u, -(7 / 8 : ℝ)) - ε_side k ≤ (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxTop cut_u) ∧
            (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxTop cut_u) ≤ F_up_h h (t_u, -(7 / 8 : ℝ)) + ε_side k ∧
            F_lo_h h (t_u, 7 / 8) - ε_side k ≤ (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxBot cut_u) ∧
            (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idxBot cut_u) ≤ F_up_h h (t_u, 7 / 8) + ε_side k) ∧
          (∃ i : Fin (N_sub k), ∃ u : UnitTime,
            let idx : Fin n := ⟨(j.val - h_sub k) + i.val, hSubIdxLt k hkK i⟩
            let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
            let cut_u : UnitTime := bridgeCutTime (a_cut k) (b_cut k) (habCut k hkK).le u
            F_up_h h (t_u, y_sub k i) + ε_side k + (7 / 2 : ℝ) * (N_sub k : ℝ) ^ (-(9 / 10 : ℝ)) <
              (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) ∨
            (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z idx cut_u) <
              F_lo_h h (t_u, y_sub k i) - ε_side k - (7 / 2 : ℝ) * (N_sub k : ℝ) ^ (-(9 / 10 : ℝ)))} := by
      intro Z ⟨⟨hZPk, ⟨hist, hMatch, hValid⟩⟩, hZNotC⟩
      let h_elt : H_k := ⟨hist, hValid⟩
      refine mem_iUnion.mpr ⟨h_elt, ?_, ?_, ?_⟩
      · -- Exterior matches `G_ext h_elt`:
        intro l
        have hEqL : extSliceL l (bridgeFamilyExterior (a_cut k) (b_cut k) Z) = Z_scaled Z (a_cut l.val) := by
          funext idx; dsimp only [extSliceL, Z_scaled]
          congr 1; exact bridgeFamilyExterior_eval_le_left haPosK
            (hCutNested l.val k (Nat.lt_succ_iff.mp l.isLt) hkK).1 Z idx
        have hEqR : extSliceR l (bridgeFamilyExterior (a_cut k) (b_cut k) Z) = Z_scaled Z (b_cut l.val) := by
          funext idx; dsimp only [extSliceR, Z_scaled]
          congr 1; exact bridgeFamilyExterior_eval_ge_right hbLtK
            (hCutNested l.val k (Nat.lt_succ_iff.mp l.isLt) hkK).2 Z idx
        rw [hEqL, hEqR]; exact hMatch l
      · -- Both wall curves `idxTop` and `idxBot` stay inside `[F_lo_h - ε_side k, F_up_h + ε_side k]`!
        intro u
        let t_u : ℝ := -w_t + 2 * w_t * (u : ℝ)
        let cut_u : UnitTime := bridgeCutTime (a_cut k) (b_cut k) (habCut k hkK).le u
        have htMem : t_u ∈ Icc (-w_t) w_t := by
          have hwtP : 0 < w_t := by dsimp only [w_t]; positivity
          exact ⟨by nlinarith only [u.property.1, hwtP], by nlinarith only [u.property.2, hwtP]⟩
        let sol := (stepTree k hist).get hValid
        have hSome : stepTree k hist = some sol := (Option.some_get hValid).symm
        -- Unified wall bound for `w_idx ∈ {idxTop, idxBot}` corresponding to `y_wall ∈ {-7/8, 7/8}`:
        have hWallCheck (isBot : Bool) :
            let w_idx : Fin n := if isBot then idxBot else idxTop
            let y_w : ℝ := if isBot then 7 / 8 else -(7 / 8 : ℝ)
            sol.F_lo (t_u, y_w) - ε_side k ≤ (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u) ∧
            (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u) ≤ sol.F_up (t_u, y_w) + ε_side k := by
          intro w_idx y_w
          let y_idx : ℝ := ((w_idx.val : ℝ) - (j.val : ℝ)) / (w_tilde k * (n : ℝ))
          have hYDist : |y_idx - y_w| ≤ 1 / (w_tilde k * (n : ℝ)) := by
            have hhLtJ := (hjMargin k hkK).2.2.1
            have hNw : w_tilde k * (n : ℝ) = (4 / 7 : ℝ) * (2 * (h_sub k : ℝ) + 1) := by
              dsimp only [w_tilde, N_sub]; push_cast; field_simp [hnPos.ne']
            have hSubVal : y_idx - y_w = (if isBot then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) / (w_tilde k * (n : ℝ)) := by
              cases isBot
              · simp only [y_idx, w_idx, idxTop, y_w, Bool.false_eq_true, ↓reduceIte]
                rw [Nat.cast_sub (by omega : 1 ≤ j.val - h_sub k), Nat.cast_sub hhLtJ.le, Nat.cast_one, hNw]
                field_simp [show (2 : ℝ) * (h_sub k : ℝ) + 1 ≠ 0 by positivity]; ring
              · simp only [y_idx, w_idx, idxBot, y_w, ↓reduceIte]
                rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hNw]
                field_simp [show (2 : ℝ) * (h_sub k : ℝ) + 1 ≠ 0 by positivity]; ring
            rw [hSubVal, abs_div, abs_of_pos (mul_pos hwPos hnPos)]
            refine div_le_div_of_nonneg_right ?_ (mul_pos hwPos hnPos).le
            cases isBot <;> norm_num
          have hyIdxIn : y_idx ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) := by
            have h1 : 1 / (w_tilde k * (n : ℝ)) ≤ 1 / 100 := by
              have hS := hSubFloorN k hkK
              have hW := mul_le_mul_of_nonneg_right (hwAllBds k hkK).1 hnPos.le
              rw [div_le_div_iff₀ (mul_pos hwPos hnPos) (by norm_num)]; linarith only [hS, hW]
            have ⟨hA, hB'⟩ := abs_le.mp (hYDist.trans h1)
            cases isBot <;> simp only [y_w, Bool.false_eq_true, ↓reduceIte] at hA hB' <;>
              exact ⟨by linarith only [hA], by linarith only [hB']⟩
          have hyWIn : y_w ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) := by cases isBot <;> dsimp only [y_w] <;> norm_num
          have hGShift : |sol.G (t_u, y_idx) - sol.G (t_u, y_w)| ≤ 4 / (w_tilde k * (n : ℝ)) := by
            have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := fun y => sol.G (t_u, y)) (f' := fun y => inverseHeightPartialY sol.G (t_u, y)) (C := 4)
              (fun y hy => (sol.G_slope (t_u, y) ⟨htMem, hy⟩).1)
              (fun y hy => by rw [Real.norm_eq_abs]; exact (sol.G_slope (t_u, y) ⟨htMem, hy⟩).2)
              (convex_Icc _ _) hyWIn hyIdxIn
            simp only [Real.norm_eq_abs] at hMVT
            calc |sol.G (t_u, y_idx) - sol.G (t_u, y_w)| ≤ 4 * |y_idx - y_w| := hMVT
              _ ≤ 4 * (1 / (w_tilde k * (n : ℝ))) := mul_le_mul_of_nonneg_left hYDist (by norm_num)
              _ = 4 / (w_tilde k * (n : ℝ)) := by ring
          have hZToG : |(w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u) - sol.G (t_u, y_idx)| ≤
              11 * θ_step k - 4 / (w_tilde k * (n : ℝ)) := by
            cases k with
            | zero =>
              have hGeq : sol.G = G₀ := (hTree0 hist).2 sol hSome |>.1
              rw [hGeq]
              have hPhys := hCutTimePhys 0 hkK u
              have hxEq : x₀ + w_tilde 0 * y_idx = ((w_idx.val : ℝ) + 1) / (n : ℝ) := by
                dsimp only [x₀, y_idx]; field_simp [hwPos.ne', hnPos.ne']; ring
              have hG₀V : G₀ (t_u, y_idx) = (w_tilde 0)⁻¹ *
                  normalizedCurvatureProfile (-A + 2 * A * (cut_u : ℝ)) (((w_idx.val : ℝ) + 1) / (n : ℝ)) := by
                dsimp only [G₀]; rw [hPhys, hxEq]
              rw [hG₀V, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hwPos)]
              have hw0Inv : (w_tilde 0)⁻¹ ≤ 5 := by
                have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 5) hw0In.1; norm_num at this; exact this
              have hZ15 : (w_tilde 0)⁻¹ * |(onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u -
                  normalizedCurvatureProfile (-A + 2 * A * (cut_u : ℝ)) (((w_idx.val : ℝ) + 1) / (n : ℝ))| ≤ 15 * η := by
                calc _ ≤ 5 * (3 * η) := mul_le_mul hw0Inv ((hPSubFull 0 hZPk) w_idx cut_u) (abs_nonneg _) (by norm_num)
                  _ = 15 * η := by ring
              have h4Sm : 4 / (w_tilde 0 * (n : ℝ)) ≤ η := by
                rw [div_eq_mul_inv, mul_inv]
                have h1 : 4 * (hw0Inv.trans_eq rfl |> fun _ => (w_tilde 0)⁻¹ * (n : ℝ)⁻¹) ≤ 4 * (5 * (η / (100 * (B + 10)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hw0Inv hInvNSm.le (by positivity) (by norm_num)) (by norm_num)
                have h2 : 4 * (5 * (η / (100 * (B + 10)))) ≤ η := by
                  have hRat : (20 : ℝ) ≤ 100 * (B + 10) := by linarith
                  have hDiv : (20 : ℝ) / (100 * (B + 10)) ≤ 1 := (div_le_one (by positivity)).mpr hRat
                  have hEq : 4 * (5 * (η / (100 * (B + 10)))) = ((20 : ℝ) / (100 * (B + 10))) * η := by ring
                  rw [hEq]; nlinarith only [hDiv, hηPos]
                linarith
              dsimp only [θ_step]; linarith
            | succ k' =>
              obtain ⟨prev, hPrevSome, hGeq, _, _⟩ := (hTreeSucc k' hkK hist).2 sol hSome
              let prev_hist : Fin (k' + 1) → Fin M_net × Fin M_net := fun l => hist l.castSucc
              have hPrevValid : (stepTree k' prev_hist).isSome := by rw [hPrevSome]; rfl
              have hPrevGet : (stepTree k' prev_hist).get hPrevValid = prev :=
                Option.some.inj ((Option.some_get hPrevValid).trans hPrevSome)
              have hPrevMatch : MatchesHist k' prev_hist Z := fun l => hMatch l.castSucc
              obtain ⟨i_prev, hIdxEq, hyPrevMid, hyPrevEq⟩ := hGridLiftPrev k' hkK w_idx hyIdxIn
              obtain ⟨u', hu'Cut, hu'T⟩ := hCutLift k' hkK u
              have hBoxBd := hZPk.2 (by omega) prev_hist hPrevValid hPrevMatch i_prev u'
              dsimp only at hBoxBd
              rw [hPrevGet] at hBoxBd
              have hIdxFin : (⟨(j.val - h_sub k') + i_prev.val, hSubIdxLt k' (by omega) i_prev⟩ : Fin n) = w_idx :=
                Fin.ext hIdxEq
              rw [hIdxFin, hu'Cut, hu'T] at hBoxBd
              let r_k' : ℝ := w_tilde k' / w_tilde (k' + 1)
              have hrPos : 0 < r_k' := div_pos (hwAllBds k' (by omega)).2.2.1 hwPos
              have hPtMid : (r_k'⁻¹ * t_u, y_sub k' i_prev) ∈
                  Icc (-(1 / (2 * L_step k'))) (1 / (2 * L_step k')) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
                refine ⟨?_, hyPrevMid⟩
                rw [← hu'T]
                have hwtP : 0 < 1 / (2 * L_step k') := div_pos zero_lt_one (by linarith only [hLstep12 k'])
                exact ⟨by nlinarith only [u'.property.1, hwtP], by nlinarith only [u'.property.2, hwtP]⟩
              have ⟨hU1, hU2⟩ := abs_le.mp (prev.F_up_mid _ hPtMid)
              have ⟨hL1, hL2⟩ := abs_le.mp (prev.F_lo_mid _ hPtMid)
              have hZPrev : |(w_tilde k')⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u) -
                  prev.F (r_k'⁻¹ * t_u, y_sub k' i_prev)| ≤
                  c_bar⁻¹ * Real.exp (-c_bar * (L_step k') ^ ((1 : ℝ) / 8)) +
                  ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ)) :=
                abs_le.mpr ⟨by linarith [hBoxBd.1, hL1], by linarith [hBoxBd.2, hU2]⟩
              have hEqG : (w_tilde (k' + 1))⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u) - sol.G (t_u, y_idx) =
                  r_k' * ((w_tilde k')⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u) -
                    prev.F (r_k'⁻¹ * t_u, y_sub k' i_prev)) := by
                rw [hGeq]; dsimp only [y_idx, r_k']; rw [hyPrevEq]
                have hwkPos := (hwAllBds k' (by omega)).2.2.1
                field_simp [hwkPos.ne', hwPos.ne']
              rw [hEqG, abs_mul, abs_of_pos hrPos]
              have hrHi := (hRatioBds k' hkK).2
              have hExp1 : r_k' * (c_bar⁻¹ * Real.exp (-c_bar * (L_step k') ^ ((1 : ℝ) / 8))) ≤
                  curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by
                have hE := hExpStepBd k'
                have hBNN : 0 ≤ curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by
                  unfold curvatureIterationBoundaryError; positivity
                calc _ ≤ (9 / 2 : ℝ) * ((1 / 5 : ℝ) * curvatureIterationBoundaryError c₀ C₀ δ₀ k') :=
                      mul_le_mul hrHi hE (by positivity) (by norm_num)
                  _ ≤ curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by linarith
              have ⟨hN1a, hN1b, _, _⟩ := hNoiseBd k' (by omega)
              have ⟨_, _, hN2c, _⟩ := hNoiseBd (k' + 1) hkK
              have h4Le : 4 / (w_tilde (k' + 1) * (n : ℝ)) ≤ (B + 4) / (w_tilde (k' + 1) * (n : ℝ)) :=
                div_le_div_of_nonneg_right (by linarith) (mul_pos hwPos hnPos).le
              have hAlg : r_k' * (ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ))) +
                  4 / (w_tilde (k' + 1) * (n : ℝ)) ≤ (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
                have h1 : r_k' * (ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ))) ≤
                    (9 / 2 : ℝ) * ((2 / 100 : ℝ) * (n : ℝ) ^ (-(13 / 15 : ℝ))) :=
                  mul_le_mul hrHi (by linarith) (by dsimp only [ε_side]; positivity) (by norm_num)
                have hPowNN := Real.rpow_nonneg hnPos.le (-(13 / 15 : ℝ))
                linarith
              have hStepLe : r_k' * (c_bar⁻¹ * Real.exp (-c_bar * (L_step k') ^ ((1 : ℝ) / 8)) +
                  ε_side k' + (7 / 2 : ℝ) * (N_sub k' : ℝ) ^ (-(9 / 10 : ℝ))) +
                  4 / (w_tilde (k' + 1) * (n : ℝ)) ≤ θ_step (k' + 1) := by
                dsimp only [θ_step, curvatureIterationError]; linarith
              have hθNN : 0 ≤ θ_step (k' + 1) := (hTreeScales (k' + 1) hkK).2.2.2.1.le
              have h1 := mul_le_mul_of_nonneg_left hZPrev hrPos.le
              linarith
          -- Compare `11 * θ_step k` against the wall barrier `12 * θ_step k - c_bar⁻¹ * exp(-c_bar * L_step k ^ (1/8))`!
          have hExpLeθ : c_bar⁻¹ * Real.exp (-c_bar * (L_step k) ^ ((1 : ℝ) / 8)) ≤ θ_step k := by
            cases k with
            | zero =>
              have hEq : (L_step 0) ^ ((1 : ℝ) / 8) = δ₀ ^ (-(1 / 80 : ℝ)) := by
                dsimp only [L_step]; rw [if_pos rfl, ← Real.rpow_mul hδ₀Pos.le]; norm_num
              rw [hEq]; dsimp only [θ_step]; linarith [hExpStep0]
            | succ k' =>
              have h1 := hExpStepBd (k' + 1)
              have hDec : curvatureIterationBoundaryError c₀ C₀ δ₀ (k' + 1) ≤
                  curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by
                unfold curvatureIterationBoundaryError
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                have hM := monotone_curvatureIterationAspect hδ₀Pos hδ₀1 (Nat.le_succ k')
                have hP := Real.rpow_le_rpow (by unfold curvatureIterationAspect; positivity) hM (by norm_num : (0 : ℝ) ≤ 1 / 80)
                nlinarith only [hc₀Pos, hP]
              have hLeErr : curvatureIterationBoundaryError c₀ C₀ δ₀ k' ≤ θ_step (k' + 1) := by
                dsimp only [θ_step, curvatureIterationError]
                exact le_add_of_nonneg_right (Real.rpow_nonneg hnPos.le _)
              have hBNN : 0 ≤ curvatureIterationBoundaryError c₀ C₀ δ₀ k' := by
                unfold curvatureIterationBoundaryError; positivity
              linarith
          have hTri := abs_sub_le ((w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u))
            (sol.G (t_u, y_idx)) (sol.G (t_u, y_w))
          have hZToGw : |(w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z w_idx cut_u) - sol.G (t_u, y_w)| ≤ 11 * θ_step k := by
            linarith [hTri, hZToG, hGShift]
          have ⟨hA1, hA2⟩ := abs_le.mp hZToGw
          have hUpW := sol.F_up_wall t_u htMem
          have hLoW := sol.F_lo_wall t_u htMem
          have hεNN : 0 ≤ ε_side k := by dsimp only [ε_side]; positivity
          cases isBot
          · simp only [y_w, Bool.false_eq_true, ↓reduceIte] at hA1 hA2 ⊢
            exact ⟨by linarith only [hA1, hLoW.1, hExpLeθ, hεNN], by linarith only [hA2, hUpW.1, hExpLeθ, hεNN]⟩
          · simp only [y_w, ↓reduceIte] at hA1 hA2 ⊢
            exact ⟨by linarith only [hA1, hLoW.2, hExpLeθ, hεNN], by linarith only [hA2, hUpW.2, hExpLeθ, hεNN]⟩
        exact ⟨(hWallCheck false).1, (hWallCheck false).2, (hWallCheck true).1, (hWallCheck true).2⟩
      · -- Since `Z ∉ C' (k + 1)`, some `(i, u)` exits the barrier tube for the unique matching history `hist`!
        change ¬ GoodBoxAt k Z at hZNotC
        dsimp only [GoodBoxAt] at hZNotC
        push Not at hZNotC
        obtain ⟨hk', hist', hValid', hMatch', i, u, hBad⟩ := hZNotC
        have hEqHist : hist' = hist := by
          funext l
          have h1 := (hMatch' l).1.symm.trans (hMatch l).1
          have h2 := (hMatch' l).2.symm.trans (hMatch l).2
          exact Prod.ext (Option.some.inj h1) (Option.some.inj h2)
        subst hEqHist
        refine ⟨i, u, ?_⟩
        by_cases hLoFail : (w_tilde k)⁻¹ * ((onScaleTime n ^ 2)⁻¹ * Z ⟨(j.val - h_sub k) + i.val, hSubIdxLt k hkK i⟩
            (bridgeCutTime (a_cut k) (b_cut k) (habCut k hkK).le u)) <
            F_lo_h h_elt (-w_t + 2 * w_t * (u : ℝ), y_sub k i) - ε_side k - (7 / 2 : ℝ) * (N_sub k : ℝ) ^ (-(9 / 10 : ℝ))
        · exact Or.inr hLoFail
        · push_neg at hLoFail
          exact Or.inl (hBad hLoFail)
    refine (measure_mono hIncl).trans ?_
    refine (hOneBox hAPos (by linarith [hLstep12 k]) (by dsimp only [ε_side]; positivity)
      (hNsubBox k hkK) (hLstepHi k hkK) (hjMargin k hkK).2.2.1 (hjMargin k hkK).2.2.2
      (habCut k hkK) (habWidth k hkK) hProb G_ext F_up_h F_lo_h hGextM hDisj hBarriers hEndBd).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (hNoiseBd k hkK).2.2.2
  -- Step 8: Apply `measure_compl_curvatureIteration_le` and extract the terminal `C²` parabolic approximant!
  have hProbFail : V L (P' (K + 1))ᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-(15 : ℝ))) := by
    have hInd := measure_compl_curvatureIteration_le (V L) P' P' A' C'
      (fun _ _ => Subset.rfl) hBase hNext hA hC (K + 1) le_rfl
    refine hInd.trans ?_
    have hKLeN : (K : ℝ) ≤ (n : ℝ) := by
      have hLogLeN : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hnPos).trans (by linarith only [])
      have hSqLe : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by change 4 ≤ Real.log (n : ℝ) at hLog4; linarith only [hLog4]
        nlinarith only [hL1, Real.sq_sqrt hLogPos.le, Real.sqrt_nonneg (Real.log (n : ℝ))]
      exact hKLeSqrt.trans (hSqLe.trans hLogLeN)
    have hCount : ((1 + 3 * (K + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) := by
      push_cast
      have h1 : (4 : ℝ) + 3 * (K : ℝ) ≤ 4 * (n : ℝ) := by linarith only [hKLeN, hn1000]
      have h2 : 4 * (n : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := by
        have hN4 : (4 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
          have h4n : (4 : ℝ) ≤ (n : ℝ) := by linarith only [hn1000]
          exact h4n.trans (le_self_pow₀ hn1 (by decide : 4 ≠ 0))
        calc 4 * (n : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) * (n : ℝ) := mul_le_mul_of_nonneg_right hN4 hnPos.le
          _ = (n : ℝ) ^ (5 : ℕ) := by ring
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [h1, h2]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((1 + 3 * (K + 1) : ℕ) : ℝ) * (n : ℝ) ^ (-(20 : ℝ))
        ≤ (n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (-(20 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCount (Real.rpow_nonneg hnPos.le _)
      _ = (n : ℝ) ^ (-(15 : ℝ)) := by rw [← Real.rpow_add hnPos]; norm_num
  -- Finally show `P' (K + 1) ⊆ curvatureLocalApproximationEvent (normalizedCurvatureBlockPath A j) A η n s₀`!
  have hFinalSub : P' (K + 1) ⊆
      curvatureLocalApproximationEvent (normalizedCurvatureBlockPath A j) A η n s₀ := by
    intro Z ⟨⟨_, ⟨hist, hMatch, hValid⟩⟩, hBoxK⟩
    let sol := (stepTree K hist).get hValid
    have hwKPos := (hwAllBds K le_rfl).2.2.1
    have hwKLe := (hwAllBds K le_rfl).2.2.2
    have hLKPos : 0 < L_step K := by linarith only [hLstep12 K]
    have hLKeq : L_step K = curvatureIterationAspect δ₀ K := by dsimp only [L_step]; rw [if_neg (by omega)]
    have hWidthTerm : 3 * curvatureMeshScale n * L_step K ≤ w_tilde K := by
      have hWGe := (hwPosBds K hKPos le_rfl).1
      rw [hLKeq]
      have h1 : 3 * curvatureMeshScale n * curvatureIterationAspect δ₀ K ≤ curvatureIterationHeight K := by
        unfold curvatureIterationWidth at hWidthK
        exact (le_div_iff₀ (by unfold curvatureIterationAspect; positivity)).mp hWidthK
      exact h1.trans hWGe
    -- Terminal path error bound `≤ 2 * n^{-(13/15)}`!
    have hPathTerm (s : ℝ) (hs : s ∈ Icc (-curvatureMeshScale n) (curvatureMeshScale n)) :
        |sol.F ((w_tilde K)⁻¹ * s, 0) - (w_tilde K)⁻¹ * normalizedCurvatureBlockPath A j Z (s + s₀)| ≤
          2 * (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
      let w_tK : ℝ := 1 / (2 * L_step K)
      have hwtKPos : 0 < w_tK := by dsimp only [w_tK]; positivity
      have hsScaled : |(w_tilde K)⁻¹ * s| ≤ w_tK := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hwKPos)]
        have hsAbs : |s| ≤ curvatureMeshScale n := abs_le.mpr hs
        dsimp only [w_tK]
        rw [inv_mul_le_iff₀ hwKPos, mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith only [hsAbs, hWidthTerm, hLKPos, curvatureMeshScale_pos n]
      let u_s : UnitTime := ⟨((w_tilde K)⁻¹ * s + w_tK) / (2 * w_tK),
        ⟨div_nonneg (by linarith only [(abs_le.mp hsScaled).1]) (by positivity),
         (div_le_one (by positivity)).mpr (by linarith only [(abs_le.mp hsScaled).2])⟩⟩
      have htUs : -w_tK + 2 * w_tK * (u_s : ℝ) = (w_tilde K)⁻¹ * s := by
        change -w_tK + 2 * w_tK * (((w_tilde K)⁻¹ * s + w_tK) / (2 * w_tK)) = _
        rw [mul_div_cancel₀ _ (by positivity)]; ring
      have hCutUs : bridgeCutTime (a_cut K) (b_cut K) (habCut K le_rfl).le u_s =
          projIcc 0 1 zero_le_one (((s + s₀) / A + 1) / 2) := by
        have hPhys := hCutTimePhys K le_rfl u_s
        dsimp only at hPhys
        rw [htUs, mul_inv_cancel_left₀ hwKPos.ne'] at hPhys
        have hVal : ((bridgeCutTime (a_cut K) (b_cut K) (habCut K le_rfl).le u_s) : ℝ) = ((s + s₀) / A + 1) / 2 := by
          have h1 : 2 * A * ((bridgeCutTime (a_cut K) (b_cut K) (habCut K le_rfl).le u_s) : ℝ) = A + s₀ + s := by
            linarith only [hPhys]
          field_simp [hAPos.ne']; linarith only [h1]
        have hMem01 : ((s + s₀) / A + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
          rw [← hVal]; exact (bridgeCutTime (a_cut K) (b_cut K) (habCut K le_rfl).le u_s).property
        rw [projIcc_of_mem _ hMem01]
        exact Subtype.ext hVal
      let i_mid : Fin (N_sub K) := ⟨h_sub K, by dsimp only [N_sub]; omega⟩
      have hyMid : y_sub K i_mid = 0 := by
        have h1 := hySubEq K le_rfl i_mid
        dsimp only [i_mid] at h1
        have hEqJ : j.val - h_sub K + h_sub K = j.val := Nat.sub_add_cancel (hjMargin K le_rfl).2.2.1.le
        rw [hEqJ, sub_self, zero_div] at h1; exact h1
      have hBox := hBoxK le_rfl hist hValid hMatch i_mid u_s
      dsimp only at hBox
      have hIdxMid : (⟨(j.val - h_sub K) + i_mid.val, hSubIdxLt K le_rfl i_mid⟩ : Fin n) = j :=
        Fin.ext (Nat.sub_add_cancel (hjMargin K le_rfl).2.2.1.le)
      rw [hIdxMid, htUs, hyMid, hCutUs] at hBox
      have hPtMid : ((w_tilde K)⁻¹ * s, (0 : ℝ)) ∈ Icc (-w_tK) w_tK ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨abs_le.mp hsScaled, by norm_num⟩
      have ⟨hU1, hU2⟩ := abs_le.mp (sol.F_up_mid _ hPtMid)
      have ⟨hL1, hL2⟩ := abs_le.mp (sol.F_lo_mid _ hPtMid)
      have hPathDiff : |sol.F ((w_tilde K)⁻¹ * s, 0) - (w_tilde K)⁻¹ * normalizedCurvatureBlockPath A j Z (s + s₀)| ≤
          c_bar⁻¹ * Real.exp (-c_bar * (L_step K) ^ ((1 : ℝ) / 8)) +
          ε_side K + (7 / 2 : ℝ) * (N_sub K : ℝ) ^ (-(9 / 10 : ℝ)) := by
        unfold normalizedCurvatureBlockPath
        exact abs_le.mpr ⟨by linarith only [hBox.2, hU2], by linarith only [hBox.1, hL1]⟩
      have hExpTerm : c_bar⁻¹ * Real.exp (-c_bar * (L_step K) ^ ((1 : ℝ) / 8)) ≤ (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
        have h1 := hExpStepBd K
        have hDec : curvatureIterationBoundaryError c₀ C₀ δ₀ K ≤
            curvatureIterationBoundaryError c₀ C₀ δ₀ (K - 1) := by
          unfold curvatureIterationBoundaryError
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hM := monotone_curvatureIterationAspect hδ₀Pos hδ₀1 (Nat.sub_le K 1)
          have hP := Real.rpow_le_rpow (by unfold curvatureIterationAspect; positivity) hM (by norm_num : (0 : ℝ) ≤ 1 / 80)
          nlinarith only [hc₀Pos, hP]
        have hErrK := hB175.scale_bounds.error_upper
        unfold curvatureIterationError at hErrK
        have hBdLe : curvatureIterationBoundaryError c₀ C₀ δ₀ (K - 1) ≤ (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
          linarith only [hErrK]
        have hBNN : 0 ≤ curvatureIterationBoundaryError c₀ C₀ δ₀ K := by
          unfold curvatureIterationBoundaryError; positivity
        linarith only [h1, hDec, hBdLe, hBNN]
      have ⟨hNa, hNb, _, _⟩ := hNoiseBd K le_rfl
      have hNpowNN : 0 ≤ (n : ℝ) ^ (-(13 / 15 : ℝ)) := Real.rpow_nonneg hnPos.le _
      linarith only [hPathDiff, hExpTerm, hNa, hNb, hNpowNN]
    exact curvatureLocalApproximation_of_terminalTrace (curvatureMeshScale_pos n) hwKPos hwKLe hLKPos
      hWidthTerm hnPos le_rfl
      (sol.F_cd2.mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))))
      hPathTerm (fun t ht => (sol.F_d2_trace t ht).trans hEd2Final) le_rfl
  exact (measure_mono (compl_subset_compl.mpr hFinalSub)).trans hProbFail

end

end AggarwalHuang

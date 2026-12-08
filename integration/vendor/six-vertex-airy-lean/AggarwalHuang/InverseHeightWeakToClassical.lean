import AggarwalHuang.InverseHeightHigherRegularity
import AggarwalHuang.EllipticContinuumRegularity
import AggarwalHuang.EllipticInverseHeightLimit

/-!
# Parabolic Edge Scaling (Proposition 9.7) and Weak-to-Classical Inverse-Height PDE Regularity

This module supplies the two core PDE bridges needed for Section 9–10 of Aggarwal–Huang:

1. **Part 1 — Parabolic Edge Scaling Bounds (`section9_parabolic_scaling_bounds`, Proposition 9.7)**:
   Given a classical `C²` inverse-height PDE solution `G` on `U ⊇ (t₁ - Δ_pad, t₂ + Δ_pad) × (0, 2 Y₀)`
   with two-sided edge-density scaling `c_lo y^{-1/3} ≤ -∂_y G ≤ c_hi y^{-1/3}` and `|G(t, 0)| ≤ M_G`,
   the exact parabolic rescaling
   `F_par(s, z) := s_sc⁻² * G (t₀ + s_sc * s, y₀ + s_sc³ * z)` (`s_sc = (y₀ / 2)^{1/3}`)
   preserves `SatisfiesInverseHeightEquation` and maps `-∂_z F_par` into `[3^{-1/3} c_lo, c_hi]`
   on `closedBall 0 r_par` with `r_par = min 1 (Δ_pad / (Y₀ / 2)^{1/3})`. Applying
   `inverseHeight_interior_higher_regularity` (`k = 2, 3`) yields uniform `C³` interior regularity,
   `|G_tt| ≤ M_tt`, `|G_ty| ≤ M_ty' y^{-2/3}`, `|G_yy| ≤ M_yy' y^{-4/3}`, and continuous extensions
   `u = G_t`, `ρ = -G_y⁻¹` up to `y = 0` matching every hypothesis of
   `centeredEdgeExpansion_of_section9_bounds` (`TallEdgeSection10Assembly`).

2. **Part 2 — Weak-to-Classical Regularity (`weakEL_to_classical_inverseHeight`)**:
   Any jointly continuous weak solution `G` on an open set `Ω ⊆ ℝ × ℝ` with weak `L²_loc` partials
   `(v, g_y)`, uniform ellipticity `c_lo ≤ -g_y ≤ c_hi` a.e., and weak nonlinear Euler–Lagrange
   equation `∫_Ω (v φ_t + inverseHeightFlux (g_y) φ_y) = 0` is automatically a classical `C²`
   solution (`ContDiffOn ℝ 2 G Ω ∧ ∀ p ∈ Ω, SatisfiesInverseHeightEquation G p`), proved via
   2D `L²` mollification, weak Caccioppoli + Widman hole-filling on difference quotients,
   Campanato–Hölder embedding, interior Schauder `C^{1, α/2}` on difference quotients, and
   `satisfiesInverseHeightEquation_of_weakEL_contDiff`.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open scoped BigOperators Topology Real ENNReal NNReal

noncomputable section

/-! ### Part 1: Parabolic Rescaling and Proposition 9.7 (`section9_parabolic_scaling_bounds`) -/

private lemma hasDerivAt_prod_fst (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
  (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)

private lemma hasDerivAt_prod_snd (x y : ℝ) :
    HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
  (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)

set_option maxHeartbeats 800000 in
/-- Parabolic invariance of `SatisfiesInverseHeightEquation` (`Main1.tex` Lemma 8.8):
for `s_sc > 0`, `F_par(s, z) := s_sc⁻² * G (t₀ + s_sc * s, y₀ + s_sc³ * z)` solves the
inverse-height equation with scaled partials
`∂_s F_par = s_sc⁻¹ * G_t`, `∂_z F_par = s_sc * G_y`,
`∂_{ss} F_par = G_tt`, `∂_{sz} F_par = s_sc² * G_ty`, `∂_{zz} F_par = s_sc⁴ * G_yy`. -/
lemma parabolic_rescale_inverseHeight {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {G : ℝ × ℝ → ℝ} (hG2 : ContDiffOn ℝ 2 G Ω)
    (hPDE : ∀ p ∈ Ω, SatisfiesInverseHeightEquation G p)
    {t₀ y₀ s_sc : ℝ} (hsPos : 0 < s_sc) :
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (t₀ + s_sc * q.1, y₀ + s_sc ^ 3 * q.2)
    let F_par : ℝ × ℝ → ℝ := fun q => s_sc⁻¹ ^ 2 * G (Ψ q)
    let Ω_par : Set (ℝ × ℝ) := Ψ ⁻¹' Ω
    IsOpen Ω_par ∧
    ContDiffOn ℝ 2 F_par Ω_par ∧
    (∀ q ∈ Ω_par,
      fderiv ℝ F_par q (1, 0) = s_sc⁻¹ * fderiv ℝ G (Ψ q) (1, 0) ∧
      fderiv ℝ F_par q (0, 1) = s_sc * fderiv ℝ G (Ψ q) (0, 1) ∧
      inverseHeightPartialY F_par q = s_sc * inverseHeightPartialY G (Ψ q) ∧
      SatisfiesInverseHeightEquation F_par q) := by
  intro Ψ F_par Ω_par
  have hΨCont : Continuous Ψ :=
    (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
      (continuous_const.add (continuous_const.mul continuous_snd))
  have hΩparOpen : IsOpen Ω_par := hΩ.preimage hΨCont
  have hΨCDTop : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hFCD2 : ContDiffOn ℝ 2 F_par Ω_par :=
    contDiffOn_const.mul (hG2.comp (hΨCDTop.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn fun _ h => h)
  have hΨFD (q : ℝ × ℝ) : HasFDerivAt Ψ
      ((s_sc • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s_sc ^ 3 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => t₀ + s_sc * p.1) (s_sc • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      simpa only [zero_add, Pi.add_def, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] using (hasFDerivAt_const t₀ q).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul s_sc)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => y₀ + s_sc ^ 3 * p.2) (s_sc ^ 3 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      simpa only [zero_add, Pi.add_def, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] using (hasFDerivAt_const y₀ q).add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (s_sc ^ 3))
    exact h1.prodMk h2
  have hFD1 (q : ℝ × ℝ) (hq : q ∈ Ω_par) :
      fderiv ℝ F_par q (1, 0) = s_sc⁻¹ * fderiv ℝ G (Ψ q) (1, 0) ∧
      fderiv ℝ F_par q (0, 1) = s_sc * fderiv ℝ G (Ψ q) (0, 1) := by
    have hGd := ((hG2.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hFd : HasFDerivAt F_par (s_sc⁻¹ ^ 2 • ((fderiv ℝ G (Ψ q)).comp
        ((s_sc • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s_sc ^ 3 • ContinuousLinearMap.snd ℝ ℝ ℝ)))) q := by
      simpa only [F_par, Function.comp_def, hGd.fderiv] using (hGd.comp q (hΨFD q)).const_mul (s_sc⁻¹ ^ 2)
    rw [hFd.fderiv]
    constructor
    · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero]
      have hVec : (s_sc, (0 : ℝ)) = s_sc • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hVec, map_smul, smul_eq_mul]
      field_simp [hsPos.ne']
    · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero]
      have hVec : ((0 : ℝ), s_sc ^ 3) = (s_sc ^ 3) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hVec, map_smul, smul_eq_mul]
      field_simp [hsPos.ne']
  have hPartY (q : ℝ × ℝ) (hq : q ∈ Ω_par) :
      inverseHeightPartialY F_par q = s_sc * inverseHeightPartialY G (Ψ q) := by
    have hF1 : inverseHeightPartialY F_par q = fderiv ℝ F_par q (0, 1) := by
      have hD := ((hFCD2.contDiffAt (hΩparOpen.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hD.comp_hasDerivAt q.2 (hasDerivAt_prod_snd q.1 q.2)).deriv
    have hG1 : inverseHeightPartialY G (Ψ q) = fderiv ℝ G (Ψ q) (0, 1) := by
      have hD := ((hG2.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hD.comp_hasDerivAt (Ψ q).2 (hasDerivAt_prod_snd (Ψ q).1 (Ψ q).2)).deriv
    rw [hF1, hG1, (hFD1 q hq).2]
  have hPartT (q : ℝ × ℝ) (hq : q ∈ Ω_par) :
      deriv (fun s => F_par (s, q.2)) q.1 = s_sc⁻¹ * deriv (fun t => G (t, (Ψ q).2)) (Ψ q).1 := by
    have hF1 : deriv (fun s => F_par (s, q.2)) q.1 = fderiv ℝ F_par q (1, 0) := by
      have hD := ((hFCD2.contDiffAt (hΩparOpen.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hD.comp_hasDerivAt q.1 (hasDerivAt_prod_fst q.1 q.2)).deriv
    have hG1 : deriv (fun t => G (t, (Ψ q).2)) (Ψ q).1 = fderiv ℝ G (Ψ q) (1, 0) := by
      have hD := ((hG2.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hD.comp_hasDerivAt (Ψ q).1 (hasDerivAt_prod_fst (Ψ q).1 (Ψ q).2)).deriv
    rw [hF1, hG1, (hFD1 q hq).1]
  refine ⟨hΩparOpen, hFCD2, fun q hq => ⟨(hFD1 q hq).1, (hFD1 q hq).2, hPartY q hq, ?_⟩⟩
  -- Compute `inverseHeightSecondT F_par q = inverseHeightSecondT G (Ψ q)` and
  -- `inverseHeightSecondY F_par q = s_sc ^ 4 * inverseHeightSecondY G (Ψ q)`:
  have hSecT : inverseHeightSecondT F_par q = inverseHeightSecondT G (Ψ q) := by
    have hNhds : {s : ℝ | (s, q.2) ∈ Ω_par} ∈ 𝓝 q.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩparOpen.mem_nhds hq)
    have hEv : deriv (fun s => F_par (s, q.2)) =ᶠ[𝓝 q.1]
        fun s => s_sc⁻¹ * deriv (fun t => G (t, (Ψ q).2)) (t₀ + s_sc * s) :=
      Filter.eventually_of_mem hNhds fun s hs => hPartT (s, q.2) hs
    unfold inverseHeightSecondT
    rw [hEv.deriv_eq]
    have hGtCD : ContDiffAt ℝ 1 (fun t => deriv (fun r => G (r, (Ψ q).2)) t) (Ψ q).1 := by
      have hG1 : ContDiffAt ℝ 1 (fun p => fderiv ℝ G p (1, 0)) (Ψ q) :=
        ((hG2.contDiffAt (hΩ.mem_nhds hq)).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const
      have hComp := hG1.comp (Ψ q).1 (contDiffAt_id.prodMk contDiffAt_const)
      refine hComp.congr_of_eventuallyEq ?_
      have hN2 : {t : ℝ | (t, (Ψ q).2) ∈ Ω} ∈ 𝓝 (Ψ q).1 :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hq)
      filter_upwards [hN2] with t ht
      exact (((hG2.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prod_fst t (Ψ q).2)).deriv
    have hIn : HasDerivAt (fun s : ℝ => t₀ + s_sc * s) s_sc q.1 := by
      simpa only [zero_add, mul_one, Pi.add_def, id_eq] using (hasDerivAt_const q.1 t₀).add ((hasDerivAt_id q.1).const_mul s_sc)
    have hD := (((hGtCD.differentiableAt one_ne_zero).hasDerivAt).comp q.1 hIn).const_mul s_sc⁻¹
    change deriv (fun y => s_sc⁻¹ * ((fun t => deriv (fun r => G (r, (Ψ q).2)) t) ∘ fun s => t₀ + s_sc * s) y) q.1 = _
    rw [hD.deriv]
    field_simp [hsPos.ne']
  have hSecY : inverseHeightSecondY F_par q = s_sc ^ 4 * inverseHeightSecondY G (Ψ q) := by
    have hNhds : {z : ℝ | (q.1, z) ∈ Ω_par} ∈ 𝓝 q.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩparOpen.mem_nhds hq)
    have hEv : deriv (fun z => F_par (q.1, z)) =ᶠ[𝓝 q.2]
        fun z => s_sc * deriv (fun y => G ((Ψ q).1, y)) (y₀ + s_sc ^ 3 * z) :=
      Filter.eventually_of_mem hNhds fun z hz => hPartY (q.1, z) hz
    unfold inverseHeightSecondY
    rw [hEv.deriv_eq]
    have hGyCD : ContDiffAt ℝ 1 (fun y => deriv (fun r => G ((Ψ q).1, r)) y) (Ψ q).2 := by
      have hG1 : ContDiffAt ℝ 1 (fun p => fderiv ℝ G p (0, 1)) (Ψ q) :=
        ((hG2.contDiffAt (hΩ.mem_nhds hq)).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const
      have hComp := hG1.comp (Ψ q).2 (contDiffAt_const.prodMk contDiffAt_id)
      refine hComp.congr_of_eventuallyEq ?_
      have hN2 : {y : ℝ | ((Ψ q).1, y) ∈ Ω} ∈ 𝓝 (Ψ q).2 :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hq)
      filter_upwards [hN2] with y hy
      exact (((hG2.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_prod_snd (Ψ q).1 y)).deriv
    have hIn : HasDerivAt (fun z : ℝ => y₀ + s_sc ^ 3 * z) (s_sc ^ 3) q.2 := by
      simpa only [zero_add, mul_one, Pi.add_def, id_eq] using (hasDerivAt_const q.2 y₀).add ((hasDerivAt_id q.2).const_mul (s_sc ^ 3))
    have hD := (((hGyCD.differentiableAt one_ne_zero).hasDerivAt).comp q.2 hIn).const_mul s_sc
    change deriv (fun z => s_sc * ((fun y => deriv (fun r => G ((Ψ q).1, r)) y) ∘ fun w => y₀ + s_sc ^ 3 * w) z) q.2 = _
    rw [hD.deriv]; ring
  have hEqG := hPDE (Ψ q) hq
  unfold SatisfiesInverseHeightEquation at hEqG ⊢
  rw [hSecT, hSecY, hPartY q hq, mul_inv, mul_pow]
  have hCancel : Real.pi ^ 2 * (s_sc⁻¹ ^ 4 * (inverseHeightPartialY G (Ψ q))⁻¹ ^ 4) *
      (s_sc ^ 4 * inverseHeightSecondY G (Ψ q)) =
      Real.pi ^ 2 * (inverseHeightPartialY G (Ψ q))⁻¹ ^ 4 * inverseHeightSecondY G (Ψ q) := by
    field_simp [hsPos.ne']
  rw [hCancel]; exact hEqG

/-- Helper: extracting a 2nd directional partial bound `|fderiv (fun q => fderiv F q u) p v| ≤ ‖iteratedFDeriv ℝ 2 F p‖`
for unit vectors `u, v ∈ ℝ × ℝ` with `‖u‖ ≤ 1, ‖v‖ ≤ 1` when `ContDiffAt ℝ 2 F p`. -/
private lemma abs_second_partial_le_iteratedFDeriv2 {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) {u v : ℝ × ℝ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fun q => fderiv ℝ F q u) p v| ≤ ‖iteratedFDeriv ℝ 2 F p‖ := by
  have h1 : fderiv ℝ (fun q => fderiv ℝ F q u) p v = iteratedFDeriv ℝ 2 F p ![v, u] := by
    have hD : HasFDerivAt (fun q => fderiv ℝ F q) (fderiv ℝ (fderiv ℝ F) p) p :=
      ((hF.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hEv : fderiv ℝ (fun q => fderiv ℝ F q u) p v = fderiv ℝ (fderiv ℝ F) p v u := by
      have hComp := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp p hD).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ F) p v = _
      rw [hComp]; rfl
    rw [hEv, iteratedFDeriv_two_apply]; simp
  rw [h1, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 F p) ![v, u]).trans ?_
  have hProd : (∏ i : Fin 2, ‖(![v, u] : Fin 2 → ℝ × ℝ) i‖) ≤ 1 := by
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith only [hu, hv, norm_nonneg v, norm_nonneg u]
  exact mul_le_of_le_one_right (norm_nonneg _) hProd

set_option maxHeartbeats 800000 in
/-- **Proposition 9.7 (`section9_parabolic_scaling_bounds`)**:
Given uniform parameters `t₁ < t₂`, `Δ_pad > 0`, `Y₀ > 0`, `0 < c_lo ≤ c_hi`, `M_G ≥ 0`,
there exist uniform constants `M_tt, M_ty, M_f, M_γ ≥ 0` depending ONLY on
`(t₂ - t₁, Δ_pad, Y₀, c_lo, c_hi, M_G)` such that EVERY classical `C²` inverse-height PDE solution `G`
on `U ⊇ (t₁ - Δ_pad, t₂ + Δ_pad) × (0, 2 Y₀)` with `c_lo y^{-1/3} ≤ -∂_y G ≤ c_hi y^{-1/3}`,
`ContinuousOn G ([t₁, t₂] × [0, Y₀])`, and `∀ t ∈ [t₁, t₂], |G(t, 0)| ≤ M_G` upgrades to:
- `ContDiffOn ℝ 3 G U_inner` on `U_inner := (t₁ - Δ_pad/2, t₂ + Δ_pad/2) × (0, (3/2) Y₀) ⊇ [t₁, t₂] × (0, Y₀]`,
- continuous extensions `u = ∂_t G` and `ρ = -(∂_y G)⁻¹` on `[t₁, t₂] × [0, Y₀]` with `ρ(t, 0) = 0`,
- `HasDerivAt (fun s => G (s, 0)) (u (t, 0)) t`, `|u(t, y) - u(t, 0)| ≤ M_ty * y^{1/3}`,
- `c_hi⁻¹ y^{1/3} ≤ ρ(t, y) ≤ c_lo⁻¹ y^{1/3}`, `‖u + i π ρ‖ ≤ M_f`, `|G(t, 0)|, |u(t, 0)| ≤ M_γ`,
- `|G_tt| ≤ M_tt` on `[t₁, t₂] × (0, Y₀]` and exact `fderiv`-form PDE on `U_inner`. -/
theorem section9_parabolic_scaling_bounds
    {t₁ t₂ Δ_pad Y₀ c_lo c_hi M_G : ℝ}
    (ht : t₁ < t₂) (hΔ : 0 < Δ_pad) (hY0 : 0 < Y₀)
    (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi) (hMG : 0 ≤ M_G) :
    ∃ (M_tt M_ty M_f M_γ : ℝ),
      0 ≤ M_tt ∧ 0 ≤ M_ty ∧ 0 ≤ M_f ∧ 0 ≤ M_γ ∧
      ∀ {U : Set (ℝ × ℝ)} {G : ℝ × ℝ → ℝ},
        IsOpen U →
        Ioo (t₁ - Δ_pad) (t₂ + Δ_pad) ×ˢ Ioo 0 (2 * Y₀) ⊆ U →
        ContDiffOn ℝ 2 G U →
        (∀ p ∈ U, SatisfiesInverseHeightEquation G p) →
        ContinuousOn G (Ioo (t₁ - Δ_pad) (t₂ + Δ_pad) ×ˢ Icc 0 Y₀) →
        (∀ t ∈ Ioo (t₁ - Δ_pad) (t₂ + Δ_pad), ∀ y ∈ Ioo 0 (2 * Y₀),
          c_lo * y ^ (-(1 / 3 : ℝ)) ≤ -inverseHeightPartialY G (t, y) ∧
          -inverseHeightPartialY G (t, y) ≤ c_hi * y ^ (-(1 / 3 : ℝ))) →
        (∀ t ∈ Icc t₁ t₂, |G (t, 0)| ≤ M_G) →
        let U_inner : Set (ℝ × ℝ) := Ioo (t₁ - Δ_pad / 2) (t₂ + Δ_pad / 2) ×ˢ Ioo 0 ((3 / 2) * Y₀)
        ∃ u ρ : ℝ × ℝ → ℝ,
          IsOpen U_inner ∧
          Icc t₁ t₂ ×ˢ Ioc 0 Y₀ ⊆ U_inner ∧
          ContDiffOn ℝ 3 G U_inner ∧
          (∀ p ∈ U_inner, fderiv ℝ G p (0, 1) < 0) ∧
          (∀ p ∈ U_inner,
            fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (1, 0) +
              Real.pi ^ 2 * (fderiv ℝ G p (0, 1))⁻¹ ^ 4 *
                fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1) = 0) ∧
          ContinuousOn u (Icc t₁ t₂ ×ˢ Icc 0 Y₀) ∧
          ContinuousOn ρ (Icc t₁ t₂ ×ˢ Icc 0 Y₀) ∧
          (∀ p ∈ U_inner, u p = fderiv ℝ G p (1, 0)) ∧
          (∀ p ∈ U_inner, ρ p = -(fderiv ℝ G p (0, 1))⁻¹) ∧
          (∀ t ∈ Icc t₁ t₂, ρ (t, 0) = 0) ∧
          (∀ p ∈ Icc t₁ t₂ ×ˢ Icc 0 Y₀, ‖(u p : ℂ) + (Real.pi : ℂ) * (ρ p : ℂ) * Complex.I‖ ≤ M_f) ∧
          (∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s => G (s, 0)) (u (t, 0)) t) ∧
          (∀ t ∈ Icc t₁ t₂, |G (t, 0)| ≤ M_γ ∧ |u (t, 0)| ≤ M_γ) ∧
          (∀ t ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 Y₀,
            c_hi⁻¹ * y ^ (1 / 3 : ℝ) ≤ ρ (t, y) ∧
            ρ (t, y) ≤ c_lo⁻¹ * y ^ (1 / 3 : ℝ) ∧
            |u (t, y) - u (t, 0)| ≤ M_ty * y ^ (1 / 3 : ℝ)) ∧
          (∀ t ∈ Icc t₁ t₂, ∀ y ∈ Ioc 0 Y₀,
            |fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (t, y) (1, 0)| ≤ M_tt) := by
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  -- Universal parabolic ellipticity range `[3^{-1/3} c_lo, c_hi]` and radius `r_par`:
  let c_lo' : ℝ := (3 : ℝ) ^ (-(1 / 3 : ℝ)) * c_lo
  have hclo'Pos : 0 < c_lo' := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hclo
  have hclo'Le : c_lo' ≤ c_hi := by
    have h3 : (3 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    exact (mul_le_of_le_one_left hclo.le h3).trans hchi
  obtain ⟨C₂, hC₂Pos, hReg2⟩ := inverseHeight_interior_higher_regularity hclo'Pos hclo'Le 2 le_rfl
  obtain ⟨C₃, hC₃Pos, hReg3⟩ := inverseHeight_interior_higher_regularity hclo'Pos hclo'Le 3 (by norm_num)
  let r_par : ℝ := min (1 / 4) ((Δ_pad / 4) / (Y₀ ^ (1 / 3 : ℝ)))
  have hrParPos : 0 < r_par := lt_min (by norm_num) (div_pos (by positivity) (Real.rpow_pos_of_pos hY0 _))
  let M_tt : ℝ := C₂ * r_par⁻¹
  have hMttNN : 0 ≤ M_tt := by dsimp only [M_tt]; positivity
  let M_ty' : ℝ := C₂ * r_par⁻¹ * (2 : ℝ) ^ (2 / 3 : ℝ)
  have hMty'NN : 0 ≤ M_ty' := by dsimp only [M_ty']; positivity
  let M_ty : ℝ := 3 * M_ty'
  have hMtyNN : 0 ≤ M_ty := by dsimp only [M_ty]; positivity
  let C_gap_hi : ℝ := (3 / 2 : ℝ) * c_hi
  have hCgapNN : 0 ≤ C_gap_hi := by dsimp only [C_gap_hi]; positivity
  let M_uY0 : ℝ := 2 * (M_G + C_gap_hi * Y₀ ^ (2 / 3 : ℝ)) / (t₂ - t₁) + M_tt * (t₂ - t₁)
  have hMuY0NN : 0 ≤ M_uY0 := add_nonneg
    (div_nonneg (mul_nonneg two_pos.le (add_nonneg hMG (mul_nonneg hCgapNN (Real.rpow_nonneg hY0.le _)))) (sub_pos.mpr ht).le)
    (mul_nonneg hMttNN (sub_pos.mpr ht).le)
  let M_u0 : ℝ := M_uY0 + M_ty * Y₀ ^ (1 / 3 : ℝ)
  have hMu0NN : 0 ≤ M_u0 := add_nonneg hMuY0NN (mul_nonneg hMtyNN (Real.rpow_nonneg hY0.le _))
  let M_γ : ℝ := max M_G M_u0
  have hMγNN : 0 ≤ M_γ := hMG.trans (le_max_left _ _)
  let M_f : ℝ := (M_u0 + M_ty * Y₀ ^ (1 / 3 : ℝ)) + Real.pi * (c_lo⁻¹ * Y₀ ^ (1 / 3 : ℝ))
  have hMfNN : 0 ≤ M_f := add_nonneg (add_nonneg hMu0NN (mul_nonneg hMtyNN (Real.rpow_nonneg hY0.le _)))
    (mul_nonneg Real.pi_pos.le (mul_nonneg (inv_nonneg.mpr hclo.le) (Real.rpow_nonneg hY0.le _)))
  refine ⟨M_tt, M_ty, M_f, M_γ, hMttNN, hMtyNN, hMfNN, hMγNN, ?_⟩
  intro U G hU hBoxU hG2 hPDE hGCont hGyScale hGBnd
  let U_inner : Set (ℝ × ℝ) := Ioo (t₁ - Δ_pad / 2) (t₂ + Δ_pad / 2) ×ˢ Ioo 0 ((3 / 2) * Y₀)
  let I_ext : Set ℝ := Icc (t₁ - Δ_pad / 4) (t₂ + Δ_pad / 4)
  have hUinnerOpen : IsOpen U_inner := isOpen_Ioo.prod isOpen_Ioo
  have hIccSubExt : Icc t₁ t₂ ⊆ I_ext := fun t htM => ⟨by linarith only [htM.1, hΔ], by linarith only [htM.2, hΔ]⟩
  have hExtSubInner : I_ext ×ˢ Ioc 0 Y₀ ⊆ U_inner := fun ⟨t, y⟩ ⟨htM, hyM⟩ =>
    ⟨⟨by linarith only [htM.1, hΔ], by linarith only [htM.2, hΔ]⟩,
     ⟨hyM.1, by linarith only [hyM.2, hY0]⟩⟩
  have hBoxInner : Icc t₁ t₂ ×ˢ Ioc 0 Y₀ ⊆ U_inner :=
    (Set.prod_mono hIccSubExt Set.Subset.rfl).trans hExtSubInner
  have hExtSubPad : I_ext ×ˢ Icc 0 Y₀ ⊆ Ioo (t₁ - Δ_pad) (t₂ + Δ_pad) ×ˢ Icc 0 Y₀ :=
    Set.prod_mono (fun t htM => ⟨by linarith only [htM.1, hΔ], by linarith only [htM.2, hΔ]⟩) Set.Subset.rfl
  have hInnerSubU : U_inner ⊆ U := fun p hp =>
    hBoxU ⟨⟨by linarith only [hp.1.1, hΔ], by linarith only [hp.1.2, hΔ]⟩,
           ⟨hp.2.1, by linarith only [hp.2.2, hY0]⟩⟩
  -- Step 1: Parabolic rescaling at any point `(t₀, y₀) ∈ U_inner`:
  have hParAt (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ U_inner) :
      ContDiffAt ℝ 3 G p₀ ∧
      |fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p₀ (1, 0)| ≤ M_tt ∧
      |fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p₀ (0, 1)| ≤ M_ty' * p₀.2 ^ (-(2 / 3 : ℝ)) := by
    rcases p₀ with ⟨t₀, y₀⟩
    have hy₀Pos : 0 < y₀ := hp₀.2.1
    have hy₀Le : y₀ < (3 / 2) * Y₀ := hp₀.2.2
    let s_sc : ℝ := (y₀ / 2) ^ (1 / 3 : ℝ)
    have hsPos : 0 < s_sc := Real.rpow_pos_of_pos (half_pos hy₀Pos) _
    have hsCube : s_sc ^ 3 = y₀ / 2 := by
      dsimp only [s_sc]; rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hy₀Pos).le]; norm_num
    have hsLeY0 : s_sc ≤ Y₀ ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (half_pos hy₀Pos).le (by linarith only [hy₀Le, hY0]) (by norm_num)
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (t₀ + s_sc * q.1, y₀ + s_sc ^ 3 * q.2)
    let F_par : ℝ × ℝ → ℝ := fun q => s_sc⁻¹ ^ 2 * G (Ψ q)
    let Ω_par : Set (ℝ × ℝ) := Ψ ⁻¹' U
    obtain ⟨hΩparOpen, hFCD2, hParProps⟩ := parabolic_rescale_inverseHeight hU hG2 hPDE hsPos
    -- Verify `closedBall 0 r_par ⊆ Ω_par` and `-∂_z F_par ∈ [c_lo', c_hi]` on `ball 0 (3/2 * r_par)`!
    let B_par : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) (2 * r_par)
    have hBparMap (q : ℝ × ℝ) (hq : q ∈ B_par) :
        (Ψ q).1 ∈ Ioo (t₁ - Δ_pad) (t₂ + Δ_pad) ∧ (Ψ q).2 ∈ Ioo (y₀ / 2) ((3 / 2) * y₀) := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq
      have hq1 : |q.1| < 2 * r_par := hq.1
      have hq2 : |q.2| < 2 * r_par := hq.2
      have hrLe1 : r_par ≤ 1 / 4 := min_le_left _ _
      have hrLe2 : r_par ≤ (Δ_pad / 4) / (Y₀ ^ (1 / 3 : ℝ)) := min_le_right _ _
      have hShiftT : |s_sc * q.1| < Δ_pad / 2 := by
        rw [abs_mul, abs_of_pos hsPos]
        calc s_sc * |q.1| < s_sc * (2 * r_par) := mul_lt_mul_of_pos_left hq1 hsPos
          _ ≤ Y₀ ^ (1 / 3 : ℝ) * (2 * ((Δ_pad / 4) / (Y₀ ^ (1 / 3 : ℝ)))) :=
              mul_le_mul hsLeY0 (by linarith only [hrLe2]) (by positivity) (Real.rpow_nonneg hY0.le _)
          _ = Δ_pad / 2 := by field_simp [(Real.rpow_pos_of_pos hY0 (1 / 3 : ℝ)).ne']; ring
      have hShiftY : |s_sc ^ 3 * q.2| < y₀ / 4 := by
        rw [hsCube, abs_mul, abs_of_pos (half_pos hy₀Pos)]
        nlinarith only [hq2, hrLe1, hy₀Pos]
      rw [abs_lt] at hShiftT hShiftY
      dsimp only [Ψ]
      exact ⟨⟨by linarith only [hp₀.1.1, hShiftT.1], by linarith only [hp₀.1.2, hShiftT.2]⟩,
             ⟨by linarith only [hShiftY.1, hy₀Pos], by linarith only [hShiftY.2, hy₀Pos]⟩⟩
    have hBparSub : B_par ⊆ Ω_par := fun q hq => by
      have hM := hBparMap q hq
      refine hBoxU ⟨hM.1, ?_⟩
      -- Wait: `(3/2) * y₀` can exceed `2 * Y₀` if `y₀ > (4/3) Y₀`? No! `|s_sc^3 q.2| < y₀ / 4`, so `(Ψ q).2 < (5/4) y₀ < (15/8) Y₀ < 2 Y₀`!
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq
      have hShiftY : |s_sc ^ 3 * q.2| < y₀ / 4 := by
        rw [hsCube, abs_mul, abs_of_pos (half_pos hy₀Pos)]
        nlinarith only [hq.2, min_le_left (1 / 4 : ℝ) ((Δ_pad / 4) / (Y₀ ^ (1 / 3 : ℝ))), hy₀Pos]
      rw [abs_lt] at hShiftY
      dsimp only [Ψ]
      exact ⟨by linarith only [hShiftY.1, hy₀Pos], by linarith only [hShiftY.2, hy₀Le, hY0]⟩
    have hBparBounds (q : ℝ × ℝ) (hq : q ∈ B_par) :
        c_lo' ≤ -inverseHeightPartialY F_par q ∧ -inverseHeightPartialY F_par q ≤ c_hi := by
      have hM := hBparMap q hq
      have hInU : (Ψ q).1 ∈ Ioo (t₁ - Δ_pad) (t₂ + Δ_pad) ∧ (Ψ q).2 ∈ Ioo 0 (2 * Y₀) := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq
        have hShiftY : |s_sc ^ 3 * q.2| < y₀ / 4 := by
          rw [hsCube, abs_mul, abs_of_pos (half_pos hy₀Pos)]
          nlinarith only [hq.2, min_le_left (1 / 4 : ℝ) ((Δ_pad / 4) / (Y₀ ^ (1 / 3 : ℝ))), hy₀Pos]
        rw [abs_lt] at hShiftY
        exact ⟨hM.1, ⟨by linarith only [hShiftY.1, hy₀Pos], by linarith only [hShiftY.2, hy₀Le, hY0]⟩⟩
      obtain ⟨hLoG, hHiG⟩ := hGyScale (Ψ q).1 hInU.1 (Ψ q).2 hInU.2
      rw [(hParProps q (hBparSub hq)).2.2.1, ← mul_neg]
      have hScaleLo : (3 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ s_sc * (Ψ q).2 ^ (-(1 / 3 : ℝ)) := by
        have hLe : (Ψ q).2 ≤ 3 * (y₀ / 2) := by linarith only [hM.2.2]
        have h1 : (3 * (y₀ / 2)) ^ (-(1 / 3 : ℝ)) ≤ (Ψ q).2 ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hInU.2.1 hLe (by norm_num)
        rw [Real.mul_rpow (by norm_num) (half_pos hy₀Pos).le] at h1
        have hCancel : s_sc * ((y₀ / 2) ^ (-(1 / 3 : ℝ))) = 1 := by
          dsimp only [s_sc]; rw [← Real.rpow_add (half_pos hy₀Pos)]; norm_num
        calc (3 : ℝ) ^ (-(1 / 3 : ℝ)) = (3 : ℝ) ^ (-(1 / 3 : ℝ)) * (s_sc * (y₀ / 2) ^ (-(1 / 3 : ℝ))) := by rw [hCancel, mul_one]
          _ = s_sc * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * (y₀ / 2) ^ (-(1 / 3 : ℝ))) := by ring
          _ ≤ s_sc * (Ψ q).2 ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h1 hsPos.le
      have hScaleHi : s_sc * (Ψ q).2 ^ (-(1 / 3 : ℝ)) ≤ 1 := by
        have h1 : (Ψ q).2 ^ (-(1 / 3 : ℝ)) ≤ (y₀ / 2) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hy₀Pos) hM.2.1.le (by norm_num)
        have hCancel : s_sc * ((y₀ / 2) ^ (-(1 / 3 : ℝ))) = 1 := by
          dsimp only [s_sc]; rw [← Real.rpow_add (half_pos hy₀Pos)]; norm_num
        exact (mul_le_mul_of_nonneg_left h1 hsPos.le).trans_eq hCancel
      constructor
      · calc c_lo' = c_lo * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by dsimp only [c_lo']; ring
          _ ≤ c_lo * (s_sc * (Ψ q).2 ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left hScaleLo hclo.le
          _ = s_sc * (c_lo * (Ψ q).2 ^ (-(1 / 3 : ℝ))) := by ring
          _ ≤ s_sc * (-inverseHeightPartialY G (Ψ q)) := mul_le_mul_of_nonneg_left hLoG hsPos.le
      · calc s_sc * (-inverseHeightPartialY G (Ψ q))
            ≤ s_sc * (c_hi * (Ψ q).2 ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left hHiG hsPos.le
          _ = c_hi * (s_sc * (Ψ q).2 ^ (-(1 / 3 : ℝ))) := by ring
          _ ≤ c_hi * 1 := mul_le_mul_of_nonneg_left hScaleHi hchiPos.le
          _ = c_hi := mul_one _
    have hClosSub : Metric.closedBall (0 : ℝ × ℝ) r_par ⊆ B_par :=
      Metric.closedBall_subset_ball (by linarith only [hrParPos])
    obtain ⟨hFpar2, hBound2⟩ := hReg2 Metric.isOpen_ball hrParPos hClosSub
      (hFCD2.mono hBparSub) (fun q hq => (hParProps q (hBparSub hq)).2.2.2) hBparBounds
    obtain ⟨hFpar3, _⟩ := hReg3 Metric.isOpen_ball hrParPos hClosSub
      (hFCD2.mono hBparSub) (fun q hq => (hParProps q (hBparSub hq)).2.2.2) hBparBounds
    -- Transfer `ContDiffAt ℝ 3 F_par 0` back to `ContDiffAt ℝ 3 G (t₀, y₀)` via `Ψinv`!
    change ContDiffOn ℝ 3 F_par (Metric.ball 0 (r_par / 2)) at hFpar3
    let Ψinv : ℝ × ℝ → ℝ × ℝ := fun p => (s_sc⁻¹ * (p.1 - t₀), (s_sc ^ 3)⁻¹ * (p.2 - y₀))
    have hΨinv0 : Ψinv (t₀, y₀) = 0 := by dsimp only [Ψinv]; simp
    have hΨinvCD : ContDiff ℝ (⊤ : ℕ∞) Ψinv :=
      (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
        (contDiff_const.mul (contDiff_snd.sub contDiff_const))
    have hGeq : G = fun p => s_sc ^ 2 * F_par (Ψinv p) := by
      funext ⟨t, y⟩; dsimp only [F_par, Ψ, Ψinv]
      have h1 : t₀ + s_sc * (s_sc⁻¹ * (t - t₀)) = t := by field_simp [hsPos.ne']; ring
      have h2 : y₀ + s_sc ^ 3 * ((s_sc ^ 3)⁻¹ * (y - y₀)) = y := by field_simp [hsPos.ne']; ring
      rw [h1, h2]; field_simp [hsPos.ne']
    have hG3At : ContDiffAt ℝ 3 G (t₀, y₀) := by
      rw [hGeq]
      have hFpar3At : ContDiffAt ℝ 3 F_par (Ψinv (t₀, y₀)) := by
        rw [hΨinv0]; exact hFpar3.contDiffAt (Metric.ball_mem_nhds 0 (half_pos hrParPos))
      exact contDiffAt_const.mul (hFpar3At.comp (t₀, y₀)
        (hΨinvCD.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    -- Extract `|G_tt(t₀, y₀)|` and `|G_ty(t₀, y₀)|` from `‖iteratedFDeriv ℝ 2 F_par 0‖ ≤ C₂ * r_par⁻¹`!
    have hB0 : ‖iteratedFDeriv ℝ 2 F_par 0‖ ≤ C₂ * r_par⁻¹ := by
      have h := hBound2 0 (Metric.mem_ball_self (half_pos hrParPos))
      change ‖iteratedFDeriv ℝ 2 F_par 0‖ ≤ C₂ * r_par ^ (1 - ((2 : ℕ) : ℤ)) at h
      have hExp : (1 - ((2 : ℕ) : ℤ) : ℤ) = -1 := by decide
      rw [hExp, zpow_neg_one] at h; exact h
    have hFparAt2 : ContDiffAt ℝ 2 F_par 0 := hFpar2.contDiffAt (Metric.ball_mem_nhds 0 (half_pos hrParPos))
    have hNorm10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hNorm01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hParEqT : (fun q => fderiv ℝ F_par q (1, 0)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
        fun q => s_sc⁻¹ * fderiv ℝ G (Ψ q) (1, 0) :=
      Filter.eventually_of_mem (hΩparOpen.mem_nhds (hBparSub (Metric.mem_ball_self (by positivity))))
        fun q hq => (hParProps q hq).1
    have hΨ0 : Ψ (0 : ℝ × ℝ) = (t₀, y₀) := by dsimp only [Ψ]; simp
    have hGtD : HasFDerivAt (fun p => fderiv ℝ G p (1, 0)) (fderiv ℝ (fun p => fderiv ℝ G p (1, 0)) (t₀, y₀)) (t₀, y₀) :=
      (((hG2.contDiffAt (hU.mem_nhds (hInnerSubU hp₀))).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero |>.hasFDerivAt
    have hΨFD0 : HasFDerivAt Ψ
        ((s_sc • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s_sc ^ 3 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0 : ℝ × ℝ) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => t₀ + s_sc * p.1) (s_sc • ContinuousLinearMap.fst ℝ ℝ ℝ) (0 : ℝ × ℝ) := by
        simpa only [zero_add, Pi.add_def, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] using (hasFDerivAt_const t₀ (0 : ℝ × ℝ)).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul s_sc)
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => y₀ + s_sc ^ 3 * p.2) (s_sc ^ 3 • ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) := by
        simpa only [zero_add, Pi.add_def, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] using (hasFDerivAt_const y₀ (0 : ℝ × ℝ)).add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (s_sc ^ 3))
      exact h1.prodMk h2
    have hCompFD : HasFDerivAt (fun q => s_sc⁻¹ * fderiv ℝ G (Ψ q) (1, 0))
        (s_sc⁻¹ • ((fderiv ℝ (fun p => fderiv ℝ G p (1, 0)) (t₀, y₀)).comp
          ((s_sc • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s_sc ^ 3 • ContinuousLinearMap.snd ℝ ℝ ℝ)))) (0 : ℝ × ℝ) := by
      have hGtD0 : HasFDerivAt (fun p => fderiv ℝ G p (1, 0))
          (fderiv ℝ (fun p => fderiv ℝ G p (1, 0)) (t₀, y₀)) (Ψ (0 : ℝ × ℝ)) := by
        rw [hΨ0]; exact hGtD
      exact (hGtD0.comp (0 : ℝ × ℝ) hΨFD0).const_mul s_sc⁻¹
    have hFpar_tt : fderiv ℝ (fun q => fderiv ℝ F_par q (1, 0)) 0 (1, 0) =
        fderiv ℝ (fun p => fderiv ℝ G p (1, 0)) (t₀, y₀) (1, 0) := by
      rw [hParEqT.fderiv_eq, hCompFD.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero]
      have hVec : (s_sc, (0 : ℝ)) = s_sc • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hVec, map_smul, smul_eq_mul]; field_simp [hsPos.ne']
    have hFpar_ty : fderiv ℝ (fun q => fderiv ℝ F_par q (1, 0)) 0 (0, 1) =
        s_sc ^ 2 * fderiv ℝ (fun p => fderiv ℝ G p (1, 0)) (t₀, y₀) (0, 1) := by
      rw [hParEqT.fderiv_eq, hCompFD.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero]
      have hVec : ((0 : ℝ), s_sc ^ 3) = (s_sc ^ 3) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hVec, map_smul, smul_eq_mul]; field_simp [hsPos.ne']
    refine ⟨hG3At, ?_, ?_⟩
    · rw [← hFpar_tt]
      exact (abs_second_partial_le_iteratedFDeriv2 hFparAt2 hNorm10 hNorm10).trans hB0
    · have h1 := (abs_second_partial_le_iteratedFDeriv2 hFparAt2 hNorm10 hNorm01).trans hB0
      rw [hFpar_ty, abs_mul, abs_of_pos (pow_pos hsPos 2)] at h1
      have h2 := (le_div_iff₀' (pow_pos hsPos 2)).mpr h1
      refine h2.trans_eq ?_
      have hsSq : (s_sc ^ 2)⁻¹ = (2 : ℝ) ^ (2 / 3 : ℝ) * y₀ ^ (-(2 / 3 : ℝ)) := by
        dsimp only [s_sc]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hy₀Pos).le,
          show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 by norm_num,
          Real.div_rpow hy₀Pos.le two_pos.le, inv_div, div_eq_mul_inv, ← Real.rpow_neg hy₀Pos.le]
      rw [div_eq_mul_inv, hsSq]; dsimp only [M_ty']; ring
  have hG3Inner : ContDiffOn ℝ 3 G U_inner := fun p hp => (hParAt p hp).1.contDiffWithinAt
  have hGyNegInner (p : ℝ × ℝ) (hp : p ∈ U_inner) : fderiv ℝ G p (0, 1) < 0 := by
    have hD := ((hG2.contDiffAt (hU.mem_nhds (hInnerSubU hp))).differentiableAt (by norm_num)).hasFDerivAt
    have hEq : inverseHeightPartialY G p = fderiv ℝ G p (0, 1) :=
      (hD.comp_hasDerivAt p.2 (hasDerivAt_prod_snd p.1 p.2)).deriv
    have hLo := (hGyScale p.1 ⟨by linarith only [hp.1.1, hΔ], by linarith only [hp.1.2, hΔ]⟩
      p.2 ⟨hp.2.1, by linarith only [hp.2.2, hY0]⟩).1
    have hPos : 0 < c_lo * p.2 ^ (-(1 / 3 : ℝ)) := mul_pos hclo (Real.rpow_pos_of_pos hp.2.1 _)
    rw [hEq] at hLo; linarith only [hLo, hPos]
  have hPDEInner (p : ℝ × ℝ) (hp : p ∈ U_inner) :
      fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (1, 0) +
        Real.pi ^ 2 * (fderiv ℝ G p (0, 1))⁻¹ ^ 4 *
          fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1) = 0 := by
    have hD2 := hG2.contDiffAt (hU.mem_nhds (hInnerSubU hp))
    have hPartT : ∀ q ∈ U, deriv (fun t => G (t, q.2)) q.1 = fderiv ℝ G q (1, 0) := fun q hq =>
      (((hG2.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1
        (hasDerivAt_prod_fst q.1 q.2)).deriv
    have hPartY : ∀ q ∈ U, inverseHeightPartialY G q = fderiv ℝ G q (0, 1) := fun q hq =>
      (((hG2.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2
        (hasDerivAt_prod_snd q.1 q.2)).deriv
    have hSecT : inverseHeightSecondT G p = fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) p (1, 0) := by
      have hEv : deriv (fun t => G (t, p.2)) =ᶠ[𝓝 p.1] fun t => fderiv ℝ G (t, p.2) (1, 0) :=
        Filter.eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (hInnerSubU hp))) fun t ht => hPartT (t, p.2) ht
      unfold inverseHeightSecondT; rw [hEv.deriv_eq]
      exact ((((hD2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        p.1 (hasDerivAt_prod_fst p.1 p.2)).deriv
    have hSecY : inverseHeightSecondY G p = fderiv ℝ (fun q => fderiv ℝ G q (0, 1)) p (0, 1) := by
      have hEv : deriv (fun s => G (p.1, s)) =ᶠ[𝓝 p.2] fun s => fderiv ℝ G (p.1, s) (0, 1) :=
        Filter.eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (hInnerSubU hp))) fun s hs => hPartY (p.1, s) hs
      unfold inverseHeightSecondY; rw [hEv.deriv_eq]
      exact ((((hD2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        p.2 (hasDerivAt_prod_snd p.1 p.2)).deriv
    have hEq := hPDE p (hInnerSubU hp)
    unfold SatisfiesInverseHeightEquation at hEq
    rwa [hSecT, hSecY, hPartY p (hInnerSubU hp)] at hEq
  -- Step 2: Integrate `|G_ty(t, y)| ≤ M_ty' y^{-2/3}` in `y` to get uniform Cauchy modulus
  -- `|G_t(t, y₂) - G_t(t, y₁)| ≤ M_ty * (y₂^{1/3} - y₁^{1/3})` on `I_ext × (0, Y₀]`!
  have hGtMod (t : ℝ) (htM : t ∈ I_ext) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy12 : y₁ ≤ y₂) (hy₂ : y₂ ≤ Y₀) :
      |fderiv ℝ G (t, y₂) (1, 0) - fderiv ℝ G (t, y₁) (1, 0)| ≤
        M_ty * (y₂ ^ (1 / 3 : ℝ) - y₁ ^ (1 / 3 : ℝ)) := by
    have hSub : Icc y₁ y₂ ⊆ Ioc 0 Y₀ := fun s hs => ⟨hy₁.trans_le hs.1, hs.2.trans hy₂⟩
    have hDerivY (s : ℝ) (hs : s ∈ Set.uIcc y₁ y₂) :
        HasDerivAt (fun r => fderiv ℝ G (t, r) (1, 0))
          (fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (t, s) (0, 1)) s := by
      rw [Set.uIcc_of_le hy12] at hs
      have hMem : (t, s) ∈ U_inner := hExtSubInner ⟨htM, hSub hs⟩
      exact ((((hG3Inner.contDiffAt (hUinnerOpen.mem_nhds hMem)).fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prod_snd t s)
    have hContY : ContinuousOn (fun s => fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (t, s) (0, 1)) (Icc y₁ y₂) := by
      have hCD2 : ContDiffOn ℝ 2 (fun q => fderiv ℝ G q (1, 0)) U_inner := fun q hq =>
        (((hG3Inner.contDiffAt (hUinnerOpen.mem_nhds hq)).fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply
          contDiffAt_const).contDiffWithinAt
      have hCont2 : ContinuousOn (fun q => fderiv ℝ (fun r => fderiv ℝ G r (1, 0)) q (0, 1)) U_inner :=
        (hCD2.continuousOn_fderiv_of_isOpen hUinnerOpen (by norm_num)).clm_apply continuousOn_const
      exact hCont2.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => hExtSubInner ⟨htM, hSub hs⟩
    have hIntY : IntervalIntegrable (fun s => fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (t, s) (0, 1)) volume y₁ y₂ :=
      ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hy12]; exact hContY)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivY hIntY
    rw [← hFTC]
    have hIntPow : IntervalIntegrable (fun s : ℝ => M_ty' * s ^ (-(2 / 3 : ℝ))) volume y₁ y₂ :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hy12]
        exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (hy₁.trans_le hs.1).ne'))
    have hMono := (intervalIntegral.abs_integral_le_integral_abs hy12).trans
      (intervalIntegral.integral_mono_on hy12 hIntY.abs hIntPow fun s hs => (hParAt (t, s) (hExtSubInner ⟨htM, hSub hs⟩)).2.2)
    have hEval : (∫ s in y₁..y₂, M_ty' * s ^ (-(2 / 3 : ℝ))) = M_ty * (y₂ ^ (1 / 3 : ℝ) - y₁ ^ (1 / 3 : ℝ)) := by
      have hD (s : ℝ) (hs : s ∈ Set.uIcc y₁ y₂) :
          HasDerivAt (fun r : ℝ => M_ty * r ^ (1 / 3 : ℝ)) (M_ty' * s ^ (-(2 / 3 : ℝ))) s := by
        rw [Set.uIcc_of_le hy12] at hs
        have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl (hy₁.trans_le hs.1).ne')).const_mul M_ty
        convert h1 using 1
        dsimp only [M_ty]; norm_num; ring
      have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hIntPow
      linarith only [hF]
    exact hMono.trans_eq hEval
  -- Step 3: Define boundary slope `u₀(t) := lim_{n → ∞} G_t(t, Y₀ / (n + 1))` and continuous `u, ρ`!
  let u₀ (t : ℝ) : ℝ := limUnder atTop (fun n : ℕ => fderiv ℝ G (t, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0))
  have hu₀Tend (t : ℝ) (htM : t ∈ I_ext) :
      Tendsto (fun n : ℕ => fderiv ℝ G (t, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0)) atTop (𝓝 (u₀ t)) := by
    have hCauchy : CauchySeq (fun n : ℕ => fderiv ℝ G (t, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hTend0 : Tendsto (fun n : ℕ => (Y₀ / ((n + 1 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
        have hDiv0 : Tendsto (fun n : ℕ => Y₀ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat Y₀ |>.comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp hDiv0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hTend0) (ε / (2 * (M_ty + 1))) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      let ym : ℝ := Y₀ / ((m + 1 : ℕ) : ℝ)
      let yn : ℝ := Y₀ / ((n + 1 : ℕ) : ℝ)
      have hymP : 0 < ym := div_pos hY0 (by positivity)
      have hynP : 0 < yn := div_pos hY0 (by positivity)
      have hymLe : ym ≤ Y₀ := div_le_self hY0.le (by exact_mod_cast Nat.succ_pos m)
      have hynLe : yn ≤ Y₀ := div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n)
      have hBm : ym ^ (1 / 3 : ℝ) < ε / (2 * (M_ty + 1)) := by
        have h1 := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (div_pos hY0 (by positivity)) _)] at h1
        exact h1
      have hBn : yn ^ (1 / 3 : ℝ) < ε / (2 * (M_ty + 1)) := by
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (div_pos hY0 (by positivity)) _)] at h1
        exact h1
      have hMod : |fderiv ℝ G (t, ym) (1, 0) - fderiv ℝ G (t, yn) (1, 0)| ≤
          M_ty * (ym ^ (1 / 3 : ℝ) + yn ^ (1 / 3 : ℝ)) := by
        rcases le_total ym yn with hLe | hLe
        · rw [abs_sub_comm]
          exact (hGtMod t htM hymP hLe hynLe).trans (mul_le_mul_of_nonneg_left
            (by linarith only [Real.rpow_nonneg hymP.le (1 / 3 : ℝ)]) hMtyNN)
        · exact (hGtMod t htM hynP hLe hymLe).trans (mul_le_mul_of_nonneg_left
            (by linarith only [Real.rpow_nonneg hynP.le (1 / 3 : ℝ)]) hMtyNN)
      have hSumLt : M_ty * (ym ^ (1 / 3 : ℝ) + yn ^ (1 / 3 : ℝ)) < ε := by
        have hHalf : ε / (2 * (M_ty + 1)) + ε / (2 * (M_ty + 1)) = ε / (M_ty + 1) := by
          field_simp [(by linarith only [hMtyNN] : M_ty + 1 ≠ 0)]; ring
        have h1 : ym ^ (1 / 3 : ℝ) + yn ^ (1 / 3 : ℝ) < ε / (M_ty + 1) := by linarith only [hBm, hBn, hHalf]
        have h2 : M_ty * (ε / (M_ty + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hMtyNN])]; nlinarith only [hε]
        have h3 : M_ty * (ym ^ (1 / 3 : ℝ) + yn ^ (1 / 3 : ℝ)) ≤ M_ty * (ε / (M_ty + 1)) :=
          mul_le_mul_of_nonneg_left h1.le hMtyNN
        linarith only [h2, h3]
      exact hMod.trans_lt hSumLt
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
    dsimp only [u₀]; rwa [hL.limUnder_eq]
  have hu₀Diff (t : ℝ) (htM : t ∈ I_ext) (y : ℝ) (hy : y ∈ Ioc 0 Y₀) :
      |fderiv ℝ G (t, y) (1, 0) - u₀ t| ≤ M_ty * y ^ (1 / 3 : ℝ) := by
    have hTend : Tendsto (fun n : ℕ => |fderiv ℝ G (t, y) (1, 0) - fderiv ℝ G (t, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0)|)
        atTop (𝓝 |fderiv ℝ G (t, y) (1, 0) - u₀ t|) :=
      ((tendsto_const_nhds.sub (hu₀Tend t htM)).abs)
    refine le_of_tendsto hTend ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (Y₀ / y)
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hynP : 0 < Y₀ / ((n + 1 : ℕ) : ℝ) := div_pos hY0 (by positivity)
    have hynLe : Y₀ / ((n + 1 : ℕ) : ℝ) ≤ y := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : Y₀ < (N : ℝ) * y := (div_lt_iff₀ hy.1).mp hN
      have h2 : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 1)
      nlinarith only [h1, h2, hy.1]
    exact (hGtMod t htM hynP hynLe hy.2).trans (mul_le_mul_of_nonneg_left
      (by linarith only [Real.rpow_nonneg hynP.le (1 / 3 : ℝ)]) hMtyNN)
  -- Define `u` and `ρ` globally:
  classical
  let u : ℝ × ℝ → ℝ := fun p => if p.2 = 0 then u₀ p.1 else fderiv ℝ G p (1, 0)
  let ρ : ℝ × ℝ → ℝ := fun p => if p.2 = 0 then 0 else -(fderiv ℝ G p (0, 1))⁻¹
  have huEqInner : ∀ p ∈ U_inner, u p = fderiv ℝ G p (1, 0) := fun p hp => by
    dsimp only [u]; exact if_neg hp.2.1.ne'
  have hρEqInner : ∀ p ∈ U_inner, ρ p = -(fderiv ℝ G p (0, 1))⁻¹ := fun p hp => by
    dsimp only [ρ]; exact if_neg hp.2.1.ne'
  have hρZero : ∀ t ∈ Icc t₁ t₂, ρ (t, 0) = 0 := fun t _ => if_pos rfl
  have hρBounds (t : ℝ) (htM : t ∈ Icc t₁ t₂) (y : ℝ) (hy : y ∈ Icc 0 Y₀) :
      c_hi⁻¹ * y ^ (1 / 3 : ℝ) ≤ ρ (t, y) ∧ ρ (t, y) ≤ c_lo⁻¹ * y ^ (1 / 3 : ℝ) := by
    rcases hy.1.eq_or_lt with rfl | hyPos
    · simp [ρ]
    · rw [hρEqInner (t, y) (hBoxInner ⟨htM, ⟨hyPos, hy.2⟩⟩)]
      have hMemU : t ∈ Ioo (t₁ - Δ_pad) (t₂ + Δ_pad) ∧ y ∈ Ioo 0 (2 * Y₀) :=
        ⟨⟨by linarith only [htM.1, hΔ], by linarith only [htM.2, hΔ]⟩, ⟨hyPos, by linarith only [hy.2, hY0]⟩⟩
      obtain ⟨hLo, hHi⟩ := hGyScale t hMemU.1 y hMemU.2
      have hEqY : inverseHeightPartialY G (t, y) = fderiv ℝ G (t, y) (0, 1) :=
        (((hG2.contDiffAt (hU.mem_nhds (hBoxU hMemU))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
          (hasDerivAt_prod_snd t y)).deriv
      rw [hEqY] at hLo hHi
      have hPos1 : 0 < c_lo * y ^ (-(1 / 3 : ℝ)) := mul_pos hclo (Real.rpow_pos_of_pos hyPos _)
      have hPos2 : 0 < -fderiv ℝ G (t, y) (0, 1) := hPos1.trans_le hLo
      rw [← inv_neg]
      have hInvPow : (y ^ (-(1 / 3 : ℝ)))⁻¹ = y ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_neg hyPos.le, inv_inv]
      constructor
      · have h1 := inv_anti₀ hPos2 hHi
        rw [mul_inv, hInvPow] at h1; exact h1
      · have h1 := inv_anti₀ hPos1 hLo
        rw [mul_inv, hInvPow] at h1; exact h1
  have huScaling (t : ℝ) (htM : t ∈ Icc t₁ t₂) (y : ℝ) (hy : y ∈ Icc 0 Y₀) :
      |u (t, y) - u (t, 0)| ≤ M_ty * y ^ (1 / 3 : ℝ) := by
    rcases hy.1.eq_or_lt with rfl | hyPos
    · simp
    · rw [huEqInner (t, y) (hBoxInner ⟨htM, ⟨hyPos, hy.2⟩⟩)]
      change |fderiv ℝ G (t, y) (1, 0) - if (0 : ℝ) = 0 then u₀ t else fderiv ℝ G (t, 0) (1, 0)| ≤ _
      rw [if_pos rfl]
      exact hu₀Diff t (hIccSubExt htM) y ⟨hyPos, hy.2⟩
  -- Step 4: Continuity of `u` and `ρ` on `[t₁, t₂] × [0, Y₀]` and Lipschitz of `u₀` on `I_ext`!
  have hGtContInner : ContinuousOn (fun p => fderiv ℝ G p (1, 0)) U_inner :=
    (hG3Inner.continuousOn_fderiv_of_isOpen hUinnerOpen (by norm_num)).clm_apply continuousOn_const
  have hGyContInner : ContinuousOn (fun p => fderiv ℝ G p (0, 1)) U_inner :=
    (hG3Inner.continuousOn_fderiv_of_isOpen hUinnerOpen (by norm_num)).clm_apply continuousOn_const
  have hGtLipSlice (y : ℝ) (hy : y ∈ Ioc 0 Y₀) (s t : ℝ) (hs : s ∈ I_ext) (htM : t ∈ I_ext) :
      |fderiv ℝ G (t, y) (1, 0) - fderiv ℝ G (s, y) (1, 0)| ≤ M_tt * |t - s| := by
    rcases le_total s t with hst | hts
    · rcases hst.eq_or_lt with rfl | hLt
      · simp
      obtain ⟨c, hc, hSl⟩ := exists_hasDerivAt_eq_slope (fun r => fderiv ℝ G (r, y) (1, 0))
        (fun r => fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (r, y) (1, 0)) hLt
        (fun r hr => (hGtContInner.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x (hx : x ∈ Icc s t) => hExtSubInner ⟨⟨hs.1.trans hx.1, hx.2.trans htM.2⟩, hy⟩) r hr)
        (fun r hr => ((((hG3Inner.contDiffAt (hUinnerOpen.mem_nhds (hExtSubInner ⟨⟨hs.1.trans hr.1.le, hr.2.le.trans htM.2⟩, hy⟩))).fderiv_right
          (m := (2 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_prod_fst r y))
      have hDiff : fderiv ℝ G (t, y) (1, 0) - fderiv ℝ G (s, y) (1, 0) =
          fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (c, y) (1, 0) * (t - s) := by
        have := (eq_div_iff (sub_ne_zero.mpr hLt.ne')).mp hSl; linarith only [this]
      rw [hDiff, abs_mul, abs_of_pos (sub_pos.mpr hLt)]
      exact mul_le_mul_of_nonneg_right (hParAt (c, y) (hExtSubInner ⟨⟨hs.1.trans hc.1.le, hc.2.le.trans htM.2⟩, hy⟩)).2.1 (sub_pos.mpr hLt).le
    · rcases hts.eq_or_lt with rfl | hLt
      · simp
      rw [abs_sub_comm, abs_sub_comm t s]
      obtain ⟨c, hc, hSl⟩ := exists_hasDerivAt_eq_slope (fun r => fderiv ℝ G (r, y) (1, 0))
        (fun r => fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (r, y) (1, 0)) hLt
        (fun r hr => (hGtContInner.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x (hx : x ∈ Icc t s) => hExtSubInner ⟨⟨htM.1.trans hx.1, hx.2.trans hs.2⟩, hy⟩) r hr)
        (fun r hr => ((((hG3Inner.contDiffAt (hUinnerOpen.mem_nhds (hExtSubInner ⟨⟨htM.1.trans hr.1.le, hr.2.le.trans hs.2⟩, hy⟩))).fderiv_right
          (m := (2 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_prod_fst r y))
      have hDiff : fderiv ℝ G (s, y) (1, 0) - fderiv ℝ G (t, y) (1, 0) =
          fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) (c, y) (1, 0) * (s - t) := by
        have := (eq_div_iff (sub_ne_zero.mpr hLt.ne')).mp hSl; linarith only [this]
      rw [hDiff, abs_mul, abs_of_pos (sub_pos.mpr hLt)]
      exact mul_le_mul_of_nonneg_right (hParAt (c, y) (hExtSubInner ⟨⟨htM.1.trans hc.1.le, hc.2.le.trans hs.2⟩, hy⟩)).2.1 (sub_pos.mpr hLt).le
  have hu₀Lip (s t : ℝ) (hs : s ∈ I_ext) (htM : t ∈ I_ext) :
      |u₀ t - u₀ s| ≤ M_tt * |t - s| := by
    have hLim : Tendsto (fun n : ℕ => |fderiv ℝ G (t, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0) -
        fderiv ℝ G (s, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0)|) atTop (𝓝 |u₀ t - u₀ s|) :=
      ((hu₀Tend t htM).sub (hu₀Tend s hs)).abs
    refine le_of_tendsto hLim (Eventually.of_forall fun n => ?_)
    exact hGtLipSlice (Y₀ / ((n + 1 : ℕ) : ℝ))
      ⟨div_pos hY0 (by positivity), div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n)⟩ s t hs htM
  have hu₀ContExt : ContinuousOn u₀ I_ext := fun t htM => Metric.continuousWithinAt_iff.mpr fun ε hε =>
    ⟨ε / (M_tt + 1), by positivity, fun s hs hDist => by
      rw [Real.dist_eq] at hDist ⊢
      have h1 := hu₀Lip t s htM hs
      have h2 : M_tt * |s - t| ≤ M_tt * (ε / (M_tt + 1)) := mul_le_mul_of_nonneg_left hDist.le hMttNN
      have h3 : M_tt * (ε / (M_tt + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hMttNN])]; nlinarith only [hε]
      linarith only [h1, h2, h3]⟩
  have huCont : ContinuousOn u (Icc t₁ t₂ ×ˢ Icc 0 Y₀) := by
    intro ⟨t, y⟩ hp
    rcases hp.2.1.eq_or_lt with h0 | hyPos
    · dsimp only at h0; rw [← h0, Metric.continuousWithinAt_iff]
      intro ε hε
      let δ : ℝ := min (ε / (2 * (M_tt + 1))) ((ε / (2 * (M_ty + 1))) ^ 3)
      have hδPos : 0 < δ := lt_min (by positivity) (by positivity)
      refine ⟨δ, hδPos, fun ⟨s, z⟩ hsz hDist => ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hDist
      rw [Real.dist_eq]
      have h1 := huScaling s hsz.1 z hsz.2
      have h2 := hu₀Lip t s (hIccSubExt hp.1) (hIccSubExt hsz.1)
      have hTri : |u (s, z) - u (t, 0)| ≤ |u (s, z) - u (s, 0)| + |u₀ s - u₀ t| := by
        have hus : u (s, 0) = u₀ s := if_pos rfl
        have hut : u (t, 0) = u₀ t := if_pos rfl
        rw [hus, hut]
        calc |u (s, z) - u₀ t| = |(u (s, z) - u₀ s) + (u₀ s - u₀ t)| := by ring_nf
          _ ≤ |u (s, z) - u₀ s| + |u₀ s - u₀ t| := abs_add_le _ _
      have hz13 : z ^ (1 / 3 : ℝ) < ε / (2 * (M_ty + 1)) := by
        have hzLt : z < (ε / (2 * (M_ty + 1))) ^ 3 := by
          have := hDist.2.trans_le (min_le_right _ _)
          rwa [abs_of_nonneg hsz.2.1] at this
        have hPow := Real.rpow_lt_rpow hsz.2.1 hzLt (by norm_num : (0 : ℝ) < 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hPow
        norm_num at hPow; exact hPow
      have hsLt : |s - t| < ε / (2 * (M_tt + 1)) := hDist.1.trans_le (min_le_left _ _)
      have hT1 : M_ty * z ^ (1 / 3 : ℝ) < ε / 2 := by
        have hA : M_ty * z ^ (1 / 3 : ℝ) ≤ M_ty * (ε / (2 * (M_ty + 1))) := mul_le_mul_of_nonneg_left hz13.le hMtyNN
        have hB : M_ty * (ε / (2 * (M_ty + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith only [hε, hMtyNN]
        linarith only [hA, hB]
      have hT2 : M_tt * |s - t| < ε / 2 := by
        have hA : M_tt * |s - t| ≤ M_tt * (ε / (2 * (M_tt + 1))) := mul_le_mul_of_nonneg_left hsLt.le hMttNN
        have hB : M_tt * (ε / (2 * (M_tt + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith only [hε, hMttNN]
        linarith only [hA, hB]
      linarith only [hTri, h1, h2, hT1, hT2]
    · have hMem : (t, y) ∈ U_inner := hBoxInner ⟨hp.1, ⟨hyPos, hp.2.2⟩⟩
      have hAt : ContinuousAt u (t, y) :=
        (hGtContInner.continuousAt (hUinnerOpen.mem_nhds hMem)).congr
          (Filter.eventually_of_mem (hUinnerOpen.mem_nhds hMem) fun q hq => (huEqInner q hq).symm)
      exact hAt.continuousWithinAt
  have hρCont : ContinuousOn ρ (Icc t₁ t₂ ×ˢ Icc 0 Y₀) := by
    intro ⟨t, y⟩ hp
    rcases hp.2.1.eq_or_lt with h0 | hyPos
    · dsimp only at h0; rw [← h0, Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨(ε / (c_lo⁻¹ + 1)) ^ 3, by positivity, fun ⟨s, z⟩ hsz hDist => ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hDist
      rw [Real.dist_eq, hρZero t hp.1, sub_zero]
      obtain ⟨hLo, hHi⟩ := hρBounds s hsz.1 z hsz.2
      rw [abs_of_nonneg ((mul_nonneg (inv_nonneg.mpr hchiPos.le) (Real.rpow_nonneg hsz.2.1 _)).trans hLo)]
      have hzLt : z < (ε / (c_lo⁻¹ + 1)) ^ 3 := by rw [abs_of_nonneg hsz.2.1] at hDist; exact hDist.2
      have hPow := Real.rpow_lt_rpow hsz.2.1 hzLt (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hPow
      norm_num at hPow
      have h1 : c_lo⁻¹ * z ^ (1 / 3 : ℝ) ≤ c_lo⁻¹ * (ε / (c_lo⁻¹ + 1)) :=
        mul_le_mul_of_nonneg_left hPow.le (inv_nonneg.mpr hclo.le)
      have h2 : c_lo⁻¹ * (ε / (c_lo⁻¹ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith only [hε, hclo]
      linarith only [hHi, h1, h2]
    · have hMem : (t, y) ∈ U_inner := hBoxInner ⟨hp.1, ⟨hyPos, hp.2.2⟩⟩
      have hContAt : ContinuousAt (fun q => -(fderiv ℝ G q (0, 1))⁻¹) (t, y) :=
        ((hGyContInner.continuousAt (hUinnerOpen.mem_nhds hMem)).inv₀ (hGyNegInner (t, y) hMem).ne).neg
      exact (hContAt.congr (Filter.eventually_of_mem (hUinnerOpen.mem_nhds hMem)
        fun q hq => (hρEqInner q hq).symm)).continuousWithinAt
  -- Step 5: `HasDerivAt (fun s => G (s, 0)) (u (t, 0)) t` for every `t ∈ [t₁, t₂]` via FTC limit!
  let a_ext : ℝ := t₁ - Δ_pad / 4
  have haExtMem : a_ext ∈ I_ext := ⟨le_rfl, by dsimp only [a_ext]; linarith only [ht, hΔ]⟩
  have hG0FTC (s : ℝ) (hs : s ∈ I_ext) : G (s, 0) - G (a_ext, 0) = ∫ r in a_ext..s, u₀ r := by
    have hAs : a_ext ≤ s := hs.1
    have hLimL : Tendsto (fun n : ℕ => G (s, Y₀ / ((n + 1 : ℕ) : ℝ)) - G (a_ext, Y₀ / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (G (s, 0) - G (a_ext, 0))) := by
      have hDiv0 : Tendsto (fun n : ℕ => Y₀ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat Y₀ |>.comp (tendsto_add_atTop_nat 1)
      have hPt (x : ℝ) (hx : x ∈ I_ext) :
          Tendsto (fun n : ℕ => G (x, Y₀ / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (G (x, 0))) := by
        have hC := (hGCont.mono hExtSubPad) (x, 0) ⟨hx, ⟨le_rfl, hY0.le⟩⟩
        refine hC.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
        · exact tendsto_const_nhds.prodMk_nhds hDiv0
        · exact Eventually.of_forall fun n => ⟨hx, ⟨(div_pos hY0 (by positivity)).le,
            div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n)⟩⟩
      exact (hPt s hs).sub (hPt a_ext haExtMem)
    have hEqN (n : ℕ) : G (s, Y₀ / ((n + 1 : ℕ) : ℝ)) - G (a_ext, Y₀ / ((n + 1 : ℕ) : ℝ)) =
        ∫ r in a_ext..s, fderiv ℝ G (r, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0) := by
      let yn : ℝ := Y₀ / ((n + 1 : ℕ) : ℝ)
      have hynMem : yn ∈ Ioc 0 Y₀ := ⟨div_pos hY0 (by positivity), div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n)⟩
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => G (r, yn)) (a := a_ext) (b := s) (fun r hr => ?_) ?_
      · rw [Set.uIcc_of_le hAs] at hr
        have hMem : (r, yn) ∈ U_inner := hExtSubInner ⟨⟨hr.1, hr.2.trans hs.2⟩, hynMem⟩
        exact ((hG3Inner.contDiffAt (hUinnerOpen.mem_nhds hMem)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_prod_fst r yn)
      · exact ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hAs]
          exact hGtContInner.comp (continuous_id.prodMk continuous_const).continuousOn
            fun r hr => hExtSubInner ⟨⟨hr.1, hr.2.trans hs.2⟩, hynMem⟩)
    have hLimR : Tendsto (fun n : ℕ => ∫ r in a_ext..s, fderiv ℝ G (r, Y₀ / ((n + 1 : ℕ) : ℝ)) (1, 0))
        atTop (𝓝 (∫ r in a_ext..s, u₀ r)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hTend0 : Tendsto (fun n : ℕ => (Y₀ / ((n + 1 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
        have hDiv0 : Tendsto (fun n : ℕ => Y₀ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat Y₀ |>.comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp hDiv0
      have hDenPos : 0 < 2 * (M_ty + 1) * (s - a_ext + 1) := by
        have h1 : 0 < M_ty + 1 := by linarith only [hMtyNN]
        have h2 : 0 < s - a_ext + 1 := by linarith only [hAs]
        positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hTend0) (ε / (2 * (M_ty + 1) * (s - a_ext + 1))) (div_pos hε hDenPos)
      refine ⟨N, fun n hn => ?_⟩
      let yn : ℝ := Y₀ / ((n + 1 : ℕ) : ℝ)
      have hynMem : yn ∈ Ioc 0 Y₀ := ⟨div_pos hY0 (by positivity), div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n)⟩
      have hI1 : IntervalIntegrable (fun r => fderiv ℝ G (r, yn) (1, 0)) volume a_ext s :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hAs]
          exact hGtContInner.comp (continuous_id.prodMk continuous_const).continuousOn
            fun r hr => hExtSubInner ⟨⟨hr.1, hr.2.trans hs.2⟩, hynMem⟩)
      have hI2 : IntervalIntegrable u₀ volume a_ext s :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hAs]
          exact hu₀ContExt.mono fun r hr => ⟨hr.1, hr.2.trans hs.2⟩)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hI1 hI2]
      refine (intervalIntegral.abs_integral_le_integral_abs hAs).trans_lt ?_
      have hLe := intervalIntegral.integral_mono_on hAs (hI1.sub hI2).abs intervalIntegrable_const
        fun r hr => hu₀Diff r ⟨hr.1, hr.2.trans hs.2⟩ yn hynMem
      rw [intervalIntegral.integral_const, smul_eq_mul] at hLe
      have hB : yn ^ (1 / 3 : ℝ) < ε / (2 * (M_ty + 1) * (s - a_ext + 1)) := by
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (div_pos hY0 (by positivity)) _)] at h1
        exact h1
      have hLt : (s - a_ext) * (M_ty * yn ^ (1 / 3 : ℝ)) < ε := by
        have h1 : (s - a_ext) * M_ty ≤ (M_ty + 1) * (s - a_ext + 1) := by
          nlinarith only [sub_nonneg.mpr hAs, hMtyNN]
        have h2 : ((s - a_ext) * M_ty) * yn ^ (1 / 3 : ℝ) ≤
            ((M_ty + 1) * (s - a_ext + 1)) * (ε / (2 * (M_ty + 1) * (s - a_ext + 1))) :=
          mul_le_mul h1 hB.le (Real.rpow_nonneg hynMem.1.le _)
            (mul_nonneg (by linarith only [hMtyNN]) (by linarith only [hAs]))
        have h3 : ((M_ty + 1) * (s - a_ext + 1)) * (ε / (2 * (M_ty + 1) * (s - a_ext + 1))) = ε / 2 := by
          have hP1 : M_ty + 1 ≠ 0 := by linarith only [hMtyNN]
          have hP2 : s - a_ext + 1 ≠ 0 := by linarith only [hAs]
          field_simp [hP1, hP2]
        linarith only [h2, h3, hε]
      exact hLe.trans_lt hLt
    exact tendsto_nhds_unique (hLimL.congr hEqN) hLimR
  have hγDeriv (t : ℝ) (htM : t ∈ Icc t₁ t₂) : HasDerivAt (fun s => G (s, 0)) (u (t, 0)) t := by
    have hMemNhds : I_ext ∈ 𝓝 t := Icc_mem_nhds (by linarith only [htM.1, hΔ]) (by linarith only [htM.2, hΔ])
    have hEv : (fun s => G (s, 0)) =ᶠ[𝓝 t] fun s => G (a_ext, 0) + ∫ r in a_ext..s, u₀ r :=
      Filter.eventually_of_mem hMemNhds fun s hs => by linarith only [hG0FTC s hs]
    have hInt : IntervalIntegrable u₀ volume a_ext t :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (hIccSubExt htM).1]
        exact hu₀ContExt.mono fun r hr => ⟨hr.1, hr.2.trans (hIccSubExt htM).2⟩)
    have hStr : StronglyMeasurableAtFilter u₀ (𝓝 t) volume :=
      ⟨I_ext, hMemNhds, hu₀ContExt.aestronglyMeasurable measurableSet_Icc⟩
    have hContAt : ContinuousAt u₀ t := hu₀ContExt.continuousAt hMemNhds
    have hD := (intervalIntegral.integral_hasDerivAt_right hInt hStr hContAt).const_add (G (a_ext, 0))
    have hu0Eq : u (t, 0) = u₀ t := if_pos rfl
    rw [hu0Eq]
    exact hD.congr_of_eventuallyEq hEv
  -- Step 6: Uniform bounds `|G(t, 0)|, |u(t, 0)| ≤ M_γ` and `‖u + i π ρ‖ ≤ M_f`!
  have hGY0Bnd (t : ℝ) (htM : t ∈ Icc t₁ t₂) : |G (t, Y₀)| ≤ M_G + C_gap_hi * Y₀ ^ (2 / 3 : ℝ) := by
    have hGap (η : ℝ) (hη0 : 0 < η) (hηY : η ≤ Y₀) :
        0 ≤ G (t, η) - G (t, Y₀) ∧ G (t, η) - G (t, Y₀) ≤ C_gap_hi * Y₀ ^ (2 / 3 : ℝ) := by
      have hSub : Icc η Y₀ ⊆ Ioc 0 Y₀ := fun s hs => ⟨hη0.trans_le hs.1, hs.2⟩
      have hDy (s : ℝ) (hs : s ∈ Set.uIcc η Y₀) :
          HasDerivAt (fun r => -G (t, r)) (-fderiv ℝ G (t, s) (0, 1)) s := by
        rw [Set.uIcc_of_le hηY] at hs
        have hMem : (t, s) ∈ U_inner := hBoxInner ⟨htM, hSub hs⟩
        exact (((hG3Inner.contDiffAt (hUinnerOpen.mem_nhds hMem)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_prod_snd t s)).neg
      have hInt : IntervalIntegrable (fun s => -fderiv ℝ G (t, s) (0, 1)) volume η Y₀ :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hηY]
          exact (hGyContInner.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => hBoxInner ⟨htM, hSub hs⟩).neg)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDy hInt
      have hEq : G (t, η) - G (t, Y₀) = ∫ s in η..Y₀, (-fderiv ℝ G (t, s) (0, 1)) := by linarith only [hFTC]
      rw [hEq]
      have hIntHi : IntervalIntegrable (fun s : ℝ => c_hi * s ^ (-(1 / 3 : ℝ))) volume η Y₀ :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hηY]
          exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun s hs => Or.inl (hη0.trans_le hs.1).ne'))
      have hEval : (∫ s in η..Y₀, c_hi * s ^ (-(1 / 3 : ℝ))) = C_gap_hi * (Y₀ ^ (2 / 3 : ℝ) - η ^ (2 / 3 : ℝ)) := by
        have hD (s : ℝ) (hs : s ∈ Set.uIcc η Y₀) :
            HasDerivAt (fun r : ℝ => C_gap_hi * r ^ (2 / 3 : ℝ)) (c_hi * s ^ (-(1 / 3 : ℝ))) s := by
          rw [Set.uIcc_of_le hηY] at hs
          have h1 := (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl (hη0.trans_le hs.1).ne')).const_mul C_gap_hi
          convert h1 using 1; dsimp only [C_gap_hi]; norm_num; ring
        have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hIntHi
        linarith only [hF]
      constructor
      · exact intervalIntegral.integral_nonneg hηY fun s hs =>
          (neg_pos.mpr (hGyNegInner (t, s) (hBoxInner ⟨htM, hSub hs⟩))).le
      · have hMono := intervalIntegral.integral_mono_on hηY hInt hIntHi fun s hs => by
          have hMemU : t ∈ Ioo (t₁ - Δ_pad) (t₂ + Δ_pad) ∧ s ∈ Ioo 0 (2 * Y₀) :=
            ⟨⟨by linarith only [htM.1, hΔ], by linarith only [htM.2, hΔ]⟩,
             ⟨hη0.trans_le hs.1, by linarith only [hs.2, hY0]⟩⟩
          have hEqY : inverseHeightPartialY G (t, s) = fderiv ℝ G (t, s) (0, 1) :=
            (((hG2.contDiffAt (hU.mem_nhds (hBoxU hMemU))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
              (hasDerivAt_prod_snd t s)).deriv
          rw [← hEqY]; exact (hGyScale t hMemU.1 s hMemU.2).2
        rw [hEval] at hMono
        have hηNN : 0 ≤ C_gap_hi * η ^ (2 / 3 : ℝ) := mul_nonneg hCgapNN (Real.rpow_nonneg hη0.le _)
        linarith only [hMono, hηNN]
    have hLim : Tendsto (fun n : ℕ => G (t, Y₀ / ((n + 1 : ℕ) : ℝ)) - G (t, Y₀))
        atTop (𝓝 (G (t, 0) - G (t, Y₀))) := by
      have hDiv0 : Tendsto (fun n : ℕ => Y₀ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat Y₀ |>.comp (tendsto_add_atTop_nat 1)
      have hC := (hGCont.mono hExtSubPad) (t, 0) ⟨hIccSubExt htM, ⟨le_rfl, hY0.le⟩⟩
      refine (hC.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hDiv0) (Eventually.of_forall fun n =>
          ⟨hIccSubExt htM, ⟨(div_pos hY0 (by positivity)).le, div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n)⟩⟩))).sub tendsto_const_nhds
    have hLo0 : 0 ≤ G (t, 0) - G (t, Y₀) := ge_of_tendsto hLim (Eventually.of_forall fun n =>
      (hGap _ (div_pos hY0 (by positivity)) (div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n))).1)
    have hHi0 : G (t, 0) - G (t, Y₀) ≤ C_gap_hi * Y₀ ^ (2 / 3 : ℝ) := le_of_tendsto hLim (Eventually.of_forall fun n =>
      (hGap _ (div_pos hY0 (by positivity)) (div_le_self hY0.le (by exact_mod_cast Nat.succ_pos n))).2)
    have hG0 := abs_le.mp (hGBnd t htM)
    have hCgapY : 0 ≤ C_gap_hi * Y₀ ^ (2 / 3 : ℝ) := mul_nonneg hCgapNN (Real.rpow_nonneg hY0.le _)
    exact abs_le.mpr ⟨by linarith only [hG0.1, hHi0], by linarith only [hG0.2, hLo0, hCgapY]⟩
  have huY0Bnd (t : ℝ) (htM : t ∈ Icc t₁ t₂) : |fderiv ℝ G (t, Y₀) (1, 0)| ≤ M_uY0 := by
    obtain ⟨c, hc, hSl⟩ := exists_hasDerivAt_eq_slope (fun r => G (r, Y₀)) (fun r => fderiv ℝ G (r, Y₀) (1, 0)) ht
      (fun r hr => ((hG3Inner.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => hBoxInner ⟨hx, ⟨hY0, le_rfl⟩⟩) r hr))
      (fun r hr => ((hG3Inner.contDiffAt (hUinnerOpen.mem_nhds (hBoxInner ⟨Ioo_subset_Icc_self hr, ⟨hY0, le_rfl⟩⟩))).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_prod_fst r Y₀))
    have hcBnd : |fderiv ℝ G (c, Y₀) (1, 0)| ≤ 2 * (M_G + C_gap_hi * Y₀ ^ (2 / 3 : ℝ)) / (t₂ - t₁) := by
      rw [hSl, abs_div, abs_of_pos (sub_pos.mpr ht)]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr ht).le
      have h1 := hGY0Bnd t₂ ⟨ht.le, le_rfl⟩
      have h2 := hGY0Bnd t₁ ⟨le_rfl, ht.le⟩
      linarith only [abs_sub (G (t₂, Y₀)) (G (t₁, Y₀)), h1, h2]
    have hDiff := hGtLipSlice Y₀ ⟨hY0, le_rfl⟩ c t (hIccSubExt (Ioo_subset_Icc_self hc)) (hIccSubExt htM)
    have hDistLe : |t - c| ≤ t₂ - t₁ := abs_le.mpr ⟨by linarith only [htM.1, hc.2], by linarith only [htM.2, hc.1]⟩
    have hStep : |fderiv ℝ G (t, Y₀) (1, 0) - fderiv ℝ G (c, Y₀) (1, 0)| ≤ M_tt * (t₂ - t₁) :=
      hDiff.trans (mul_le_mul_of_nonneg_left hDistLe hMttNN)
    have hTri : |fderiv ℝ G (t, Y₀) (1, 0)| ≤
        |fderiv ℝ G (t, Y₀) (1, 0) - fderiv ℝ G (c, Y₀) (1, 0)| + |fderiv ℝ G (c, Y₀) (1, 0)| :=
      calc |fderiv ℝ G (t, Y₀) (1, 0)|
          = |(fderiv ℝ G (t, Y₀) (1, 0) - fderiv ℝ G (c, Y₀) (1, 0)) + fderiv ℝ G (c, Y₀) (1, 0)| := by ring_nf
        _ ≤ |fderiv ℝ G (t, Y₀) (1, 0) - fderiv ℝ G (c, Y₀) (1, 0)| + |fderiv ℝ G (c, Y₀) (1, 0)| := abs_add_le _ _
    dsimp only [M_uY0]; linarith only [hTri, hStep, hcBnd]
  have hu0Bnd (t : ℝ) (htM : t ∈ Icc t₁ t₂) : |u (t, 0)| ≤ M_u0 := by
    have h1 := huScaling t htM Y₀ ⟨hY0.le, le_rfl⟩
    rw [huEqInner (t, Y₀) (hBoxInner ⟨htM, ⟨hY0, le_rfl⟩⟩)] at h1
    have h2 := huY0Bnd t htM
    have hTri : |u (t, 0)| ≤ |fderiv ℝ G (t, Y₀) (1, 0)| + |fderiv ℝ G (t, Y₀) (1, 0) - u (t, 0)| :=
      calc |u (t, 0)|
          = |fderiv ℝ G (t, Y₀) (1, 0) - (fderiv ℝ G (t, Y₀) (1, 0) - u (t, 0))| := by ring_nf
        _ ≤ |fderiv ℝ G (t, Y₀) (1, 0)| + |fderiv ℝ G (t, Y₀) (1, 0) - u (t, 0)| := abs_sub _ _
    dsimp only [M_u0]; linarith only [hTri, h1, h2]
  have hComplexBnd (p : ℝ × ℝ) (hp : p ∈ Icc t₁ t₂ ×ˢ Icc 0 Y₀) :
      ‖(u p : ℂ) + (Real.pi : ℂ) * (ρ p : ℂ) * Complex.I‖ ≤ M_f := by
    rcases p with ⟨t, y⟩
    have hTri := norm_add_le (u (t, y) : ℂ) ((Real.pi : ℂ) * (ρ (t, y) : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at hTri
    have huB : |u (t, y)| ≤ M_u0 + M_ty * Y₀ ^ (1 / 3 : ℝ) := by
      have h1 := huScaling t hp.1 y hp.2
      have h2 := hu0Bnd t hp.1
      have h3 : y ^ (1 / 3 : ℝ) ≤ Y₀ ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hp.2.1 hp.2.2 (by norm_num)
      have hTriU : |u (t, y)| ≤ |u (t, y) - u (t, 0)| + |u (t, 0)| :=
        calc |u (t, y)| = |(u (t, y) - u (t, 0)) + u (t, 0)| := by ring_nf
          _ ≤ |u (t, y) - u (t, 0)| + |u (t, 0)| := abs_add_le _ _
      have hMul := mul_le_mul_of_nonneg_left h3 hMtyNN
      linarith only [hTriU, h1, h2, hMul]
    have hρB : |ρ (t, y)| ≤ c_lo⁻¹ * Y₀ ^ (1 / 3 : ℝ) := by
      obtain ⟨hLo, hHi⟩ := hρBounds t hp.1 y hp.2
      have hNN : 0 ≤ ρ (t, y) := (mul_nonneg (inv_nonneg.mpr hchiPos.le) (Real.rpow_nonneg hp.2.1 _)).trans hLo
      rw [abs_of_nonneg hNN]
      exact hHi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.2.1 hp.2.2 (by norm_num)) (inv_nonneg.mpr hclo.le))
    have hPiMul := mul_le_mul_of_nonneg_left hρB Real.pi_pos.le
    dsimp only [M_f]; linarith only [hTri, huB, hPiMul]
  refine ⟨u, ρ, hUinnerOpen, hBoxInner, hG3Inner, hGyNegInner, hPDEInner, huCont, hρCont,
    huEqInner, hρEqInner, hρZero, hComplexBnd, hγDeriv,
    fun t htM => ⟨(hGBnd t htM).trans (le_max_left _ _), (hu0Bnd t htM).trans (le_max_right _ _)⟩,
    fun t htM y hy => ⟨(hρBounds t htM y hy).1, (hρBounds t htM y hy).2, huScaling t htM y hy⟩,
    fun t htM y hy => (hParAt (t, y) (hBoxInner ⟨htM, hy⟩)).2.1⟩

end

end AggarwalHuang

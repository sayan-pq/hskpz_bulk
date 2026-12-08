import AggarwalHuang.InverseHeightRegularity

/-!
# Split-Plane Elliptic Regularity Across `{t = 0}` and Tangential `y`-Schauder Bootstrap

This module supplies the two core elliptic PDE ingredients needed for flat vertical boundary
regularity (`InverseHeightBoundaryRegularity.lean`):

1. **Split-Plane Caccioppoli, Poincaré, and Inhomogeneous Widman Hole-Filling Across `{t = 0}`**:
   - `weak_pde_of_splitPlane_lip`: extends `IsWeakDivEllipticRHS.weak_pde` to test functions `ψ`
     that are continuous on `Ω`, `C¹` on `Ω \ {t = 0}` with bounded gradient, and compactly
     supported in `Ω`, when `a, f₁, f₂` are continuous and bounded on `Ω \ {t = 0}` (mollifier +
     split 1D IBP at `t = 0` + Dominated Convergence).
   - `splitPlane_caccioppoli_ball`: interior Caccioppoli inequality for solutions `w` that are
     continuous on `Ω` and `C¹` on `Ω \ {t = 0}` with bounded gradient.
   - `splitPlane_rect_poincare_2d`, `splitPlane_sqAnnulus_poincare_2d`: 2D Poincaré inequalities
     for split-plane `C¹` functions (1D horizontal FTC split at `t = 0`).
   - `splitPlane_inhomogeneous_widman_holder`: inhomogeneous Widman hole-filling using the exact
     invariant `E(R / 2^k) ≤ θ^k * E(R) + (θ^k - (1/4)^k) * B_f * R²`, yielding a uniform
     `C^{0, α₀}` estimate depending ONLY on `(lam, Lam, E_tot, M_f, R_pad)` (completely
     independent of the Lipschitz gradient bound `M_grad`!).
2. **Pure Tangential (`e = (0, 1)`) Difference-Quotient Schauder Upgrade**:
   - `tangential_diffQuotient_schauder_step`: upgrades any `C^{1, α}` solution `w` of
     `div(diag(1, a) ∇w) = ∂_y f₂` to `w_y ∈ C^{1, α/2}` assuming ONLY that `a, f₂` are globally
     `C^{0, α}` and possess `C^{0, α}` tangential `y`-derivatives `a_y, f₂_y` (NEVER differentiating
     `a` or `f₂` in `t`, so even reflections `a_even` across `t = 0` are handled verbatim!).
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open scoped BigOperators Topology Real ENNReal Convolution

noncomputable section

/-! ### Part 1: Split-Plane Measure Zero, 1D Split FTC, and Mollifier Extension of `weak_pde` -/

/-- The vertical line `{p : ℝ × ℝ | p.1 = 0}` has 2D Lebesgue measure zero. -/
lemma volume_verticalLine_zero : volume ({p : ℝ × ℝ | p.1 = 0} : Set (ℝ × ℝ)) = 0 := by
  have hEq : ({p : ℝ × ℝ | p.1 = 0} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨t, y⟩; simp
  rw [hEq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Almost every point `p : ℝ × ℝ` satisfies `p.1 ≠ 0`. -/
lemma ae_fst_ne_zero : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
  rw [ae_iff]
  simpa [not_not] using volume_verticalLine_zero

/-- 1D Fundamental Theorem of Calculus on `[a, b]` for a function `u : ℝ → ℝ` that is continuous
on `[a, b]`, differentiable on `(a, b) \ {0}` with `HasDerivAt u (u' s) s`, and satisfies `|u' s| ≤ M`
with `u'` continuous on `(a, b) \ {0}` (allowing a jump in `u'` at `0`!). -/
lemma integral_eq_sub_of_split_zero {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {u u' : ℝ → ℝ} (huCont : ContinuousOn u (Icc a b))
    (hu'Cont : ContinuousOn u' (Ioo a b \ ({0} : Set ℝ)))
    (huDeriv : ∀ s ∈ Ioo a b, s ≠ 0 → HasDerivAt u (u' s) s)
    (hu'Bd : ∀ s ∈ Ioo a b, s ≠ 0 → |u' s| ≤ M) :
    (∫ s in a..b, u' s) = u b - u a := by
  -- Helper for a single side `[c, d]` with `c < d` and `0 ∉ Ioo c d`:
  have hSide {c d : ℝ} (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) (hNo0 : (0 : ℝ) ∉ Ioo c d) :
      (∫ s in c..d, u' s) = u d - u c := by
    have hSubIcc : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    have hSubIoo : Ioo c d ⊆ Ioo a b \ ({0} : Set ℝ) := fun s hs =>
      ⟨⟨hac.trans_lt hs.1, hs.2.trans_le hdb⟩, fun h0 => hNo0 (h0 ▸ hs)⟩
    have hIntIoo : IntegrableOn u' (Ioo c d) := by
      haveI : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine (MemLp.of_bound ((hu'Cont.mono hSubIoo).aestronglyMeasurable measurableSet_Ioo) M ?_).integrable one_le_two
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]; exact hu'Bd s (hSubIoo hs).1 (hSubIoo hs).2
    have hIntCD : IntervalIntegrable u' volume c d := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le]; exact hIntIoo
    -- Shrink `[c + ε, d - ε]` for `ε_n = (d - c) / (n + 4)` and take `n → ∞`!
    let ε (n : ℕ) : ℝ := (d - c) / ((n + 4 : ℕ) : ℝ)
    have hεPos (n : ℕ) : 0 < ε n := div_pos (sub_pos.mpr hcd) (by positivity)
    have hεLt (n : ℕ) : c + ε n < d - ε n := by
      dsimp only [ε]
      have hN : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 4)
      have hP : 0 < ((n + 4 : ℕ) : ℝ) := by positivity
      have h1 : 2 * ((d - c) / ((n + 4 : ℕ) : ℝ)) < d - c := by
        rw [mul_div_assoc', div_lt_iff₀ hP]; nlinarith only [hN, sub_pos.mpr hcd]
      linarith only [h1]
    have hεTend : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4))
    have hInner (n : ℕ) : (∫ s in (c + ε n)..(d - ε n), u' s) = u (d - ε n) - u (c + ε n) := by
      have hSub : Icc (c + ε n) (d - ε n) ⊆ Ioo c d := fun s hs =>
        ⟨by linarith only [hs.1, hεPos n], by linarith only [hs.2, hεPos n]⟩
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_) ?_
      · rw [Set.uIcc_of_le (hεLt n).le] at hs
        exact huDeriv s (hSubIoo (hSub hs)).1 (hSubIoo (hSub hs)).2
      · exact (hu'Cont.mono (hSub.trans hSubIoo)).intervalIntegrable_of_Icc (hεLt n).le
    have hLimRHS : Tendsto (fun n => u (d - ε n) - u (c + ε n)) atTop (𝓝 (u d - u c)) := by
      have hD : Tendsto (fun n => u (d - ε n)) atTop (𝓝 (u d)) := by
        refine (huCont.mono hSubIcc d (right_mem_Icc.mpr hcd.le)).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_nhds.sub hεTend, Eventually.of_forall fun n =>
          ⟨by linarith only [hεLt n, hεPos n], by linarith only [hεPos n]⟩⟩
      have hC : Tendsto (fun n => u (c + ε n)) atTop (𝓝 (u c)) := by
        refine (huCont.mono hSubIcc c (left_mem_Icc.mpr hcd.le)).tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_nhds.add hεTend, Eventually.of_forall fun n =>
          ⟨by linarith only [hεPos n], by linarith only [hεLt n, hεPos n]⟩⟩
      exact hD.sub hC
    have hLimLHS : Tendsto (fun n => ∫ s in (c + ε n)..(d - ε n), u' s) atTop (𝓝 (∫ s in c..d, u' s)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hεTend) (δ / (2 * (M + 1))) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have h1 : IntervalIntegrable u' volume c (c + ε n) :=
        hIntCD.mono_set (by rw [Set.uIcc_of_le (by linarith only [hεPos n]), Set.uIcc_of_le hcd.le]; exact Icc_subset_Icc le_rfl (by linarith only [hεLt n, hεPos n]))
      have h2 : IntervalIntegrable u' volume (c + ε n) (d - ε n) :=
        hIntCD.mono_set (by rw [Set.uIcc_of_le (hεLt n).le, Set.uIcc_of_le hcd.le]; exact Icc_subset_Icc (by linarith only [hεPos n]) (by linarith only [hεPos n]))
      have h3 : IntervalIntegrable u' volume (d - ε n) d :=
        hIntCD.mono_set (by rw [Set.uIcc_of_le (by linarith only [hεPos n]), Set.uIcc_of_le hcd.le]; exact Icc_subset_Icc (by linarith only [hεLt n, hεPos n]) le_rfl)
      have hSplit : (∫ s in c..d, u' s) =
          (∫ s in c..(c + ε n), u' s) + (∫ s in (c + ε n)..(d - ε n), u' s) + (∫ s in (d - ε n)..d, u' s) := by
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
      rw [Real.dist_eq, hSplit]
      have hDiff : (∫ s in c + ε n..d - ε n, u' s) -
          ((∫ s in c..c + ε n, u' s) + (∫ s in c + ε n..d - ε n, u' s) + (∫ s in d - ε n..d, u' s)) =
          -((∫ s in c..c + ε n, u' s) + (∫ s in d - ε n..d, u' s)) := by ring
      rw [hDiff, abs_neg]
      have hEndBd {p q : ℝ} (hpq : p < q) (hpSub : Ioo p q ⊆ Ioo c d) (hIntPQ : IntervalIntegrable u' volume p q) :
          |∫ s in p..q, u' s| ≤ M * (q - p) := by
        rw [intervalIntegral.integral_of_le hpq.le, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm u').trans ?_
        have hI : IntegrableOn (fun s => ‖u' s‖) (Ioo p q) := (hIntIoo.mono_set hpSub).norm
        have hMono := setIntegral_mono_on hI (integrableOn_const (C := M) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioo fun s hs => by rw [Real.norm_eq_abs]; exact hu'Bd s (hSubIoo (hpSub hs)).1 (hSubIoo (hpSub hs)).2
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hpq).le,
          mul_comm] at hMono
        exact hMono
      have hB1 := hEndBd (by linarith only [hεPos n]) (Ioo_subset_Ioo le_rfl (by linarith only [hεLt n, hεPos n])) h1
      have hB2 := hEndBd (by linarith only [hεPos n]) (Ioo_subset_Ioo (by linarith only [hεLt n, hεPos n]) le_rfl) h3
      have hεSmall : ε n < δ / (2 * (M + 1)) := by
        have h := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hεPos n)] at h; exact h
      have hTri := abs_add_le (∫ s in c..c + ε n, u' s) (∫ s in d - ε n..d, u' s)
      have hSum : |∫ s in c..c + ε n, u' s| + |∫ s in d - ε n..d, u' s| ≤ 2 * M * ε n := by
        have hE1 : c + ε n - c = ε n := by ring
        have hE2 : d - (d - ε n) = ε n := by ring
        rw [hE1] at hB1; rw [hE2] at hB2; linarith only [hB1, hB2]
      have hLt : 2 * M * ε n < δ := by
        calc 2 * M * ε n ≤ 2 * (M + 1) * ε n := by nlinarith only [hεPos n]
          _ < 2 * (M + 1) * (δ / (2 * (M + 1))) := mul_lt_mul_of_pos_left hεSmall (by positivity)
          _ = δ := by field_simp [(by positivity : (2 * (M + 1)) ≠ 0)]
      linarith only [hTri, hSum, hLt]
    simp_rw [hInner] at hLimLHS
    exact tendsto_nhds_unique hLimLHS hLimRHS
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · by_cases h0 : (0 : ℝ) ∈ Ioo a b
    · have hIntA0 : IntervalIntegrable u' volume a 0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h0.1.le]
        have hSub : Ioo a 0 ⊆ Ioo a b \ ({0} : Set ℝ) := fun s hs => ⟨⟨hs.1, hs.2.trans h0.2⟩, hs.2.ne⟩
        haveI : IsFiniteMeasure (volume.restrict (Ioo a 0)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        exact (MemLp.of_bound ((hu'Cont.mono hSub).aestronglyMeasurable measurableSet_Ioo) M
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; rw [Real.norm_eq_abs]; exact hu'Bd s (hSub hs).1 (hSub hs).2)).integrable one_le_two
      have hInt0B : IntervalIntegrable u' volume 0 b := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h0.2.le]
        have hSub : Ioo 0 b ⊆ Ioo a b \ ({0} : Set ℝ) := fun s hs => ⟨⟨h0.1.trans hs.1, hs.2⟩, hs.1.ne'⟩
        haveI : IsFiniteMeasure (volume.restrict (Ioo 0 b)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        exact (MemLp.of_bound ((hu'Cont.mono hSub).aestronglyMeasurable measurableSet_Ioo) M
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; rw [Real.norm_eq_abs]; exact hu'Bd s (hSub hs).1 (hSub hs).2)).integrable one_le_two
      rw [← intervalIntegral.integral_add_adjacent_intervals hIntA0 hInt0B,
        hSide h0.1 le_rfl h0.2.le (fun h => lt_irrefl 0 h.2),
        hSide h0.2 h0.1.le le_rfl (fun h => lt_irrefl 0 h.1)]
      ring
    · exact hSide hlt le_rfl le_rfl h0

/-- 1D split-plane integration by parts on `[a, b]` when `ψ` vanishes at the endpoints, is continuous
on `[a, b]`, `C¹` on `(a, b) \ {0}` with bounded derivative, and `φ` is `C¹` on `[a, b]`. -/
lemma ibp_1d_split_zero {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {φ φ' ψ ψ' : ℝ → ℝ}
    (hφCont : ContinuousOn φ (Icc a b)) (hφ'Cont : ContinuousOn φ' (Icc a b))
    (hφDeriv : ∀ s ∈ Ioo a b, HasDerivAt φ (φ' s) s)
    (hψCont : ContinuousOn ψ (Icc a b)) (hψ'Cont : ContinuousOn ψ' (Ioo a b \ ({0} : Set ℝ)))
    (hψDeriv : ∀ s ∈ Ioo a b, s ≠ 0 → HasDerivAt ψ (ψ' s) s)
    (hψ'Bd : ∀ s ∈ Ioo a b, s ≠ 0 → |ψ' s| ≤ M)
    (hEndA : ψ a = 0) (hEndB : ψ b = 0) :
    (∫ s in a..b, φ s * ψ' s) = -(∫ s in a..b, φ' s * ψ s) := by
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.image_of_continuousOn hφCont.norm).bddAbove
  obtain ⟨Mφ', hMφ'⟩ := (isCompact_Icc.image_of_continuousOn hφ'Cont.norm).bddAbove
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.image_of_continuousOn hψCont.norm).bddAbove
  let B : ℝ := max Mφ 0 * M + max Mφ' 0 * max Mψ 0
  have hBNN : 0 ≤ B := by dsimp only [B]; positivity
  have hFTC := integral_eq_sub_of_split_zero hab hBNN (u := fun s => φ s * ψ s)
    (u' := fun s => φ' s * ψ s + φ s * ψ' s)
    (hφCont.mul hψCont)
    (((hφ'Cont.mono (diff_subset.trans Ioo_subset_Icc_self)).mul (hψCont.mono (diff_subset.trans Ioo_subset_Icc_self))).add
      ((hφCont.mono (diff_subset.trans Ioo_subset_Icc_self)).mul hψ'Cont))
    (fun s hs hs0 => (hφDeriv s hs).mul (hψDeriv s hs hs0))
    (fun s hs hs0 => by
      have hsIcc := Ioo_subset_Icc_self hs
      have h1 : |φ s| ≤ max Mφ 0 := (hMφ ⟨s, hsIcc, rfl⟩).trans (le_max_left _ _)
      have h2 : |φ' s| ≤ max Mφ' 0 := (hMφ' ⟨s, hsIcc, rfl⟩).trans (le_max_left _ _)
      have h3 : |ψ s| ≤ max Mψ 0 := (hMψ ⟨s, hsIcc, rfl⟩).trans (le_max_left _ _)
      have hT := abs_add_le (φ' s * ψ s) (φ s * ψ' s)
      rw [abs_mul, abs_mul] at hT
      have hA := mul_le_mul h2 h3 (abs_nonneg _) (le_max_right _ _)
      have hC := mul_le_mul h1 (hψ'Bd s hs hs0) (abs_nonneg _) (le_max_right _ _)
      dsimp only [B]; linarith only [hT, hA, hC])
  rw [hEndB, hEndA, mul_zero, mul_zero, sub_self] at hFTC
  have hI1 : IntervalIntegrable (fun s => φ' s * ψ s) volume a b :=
    (hφ'Cont.mul hψCont).intervalIntegrable_of_Icc hab
  have hI2 : IntervalIntegrable (fun s => φ s * ψ' s) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hMeas : AEStronglyMeasurable (fun s => φ s * ψ' s) (volume.restrict (Ioo a b)) := by
      have hEq : (Ioo a b : Set ℝ) =ᵐ[volume] (Ioo a b \ ({0} : Set ℝ)) := by
        rw [ae_eq_set]
        refine ⟨?_, by simp [diff_subset]⟩
        have hSub : Ioo a b \ (Ioo a b \ ({0} : Set ℝ)) ⊆ ({0} : Set ℝ) := fun s hs => by
          by_contra h0; exact hs.2 ⟨hs.1, h0⟩
        exact measure_mono_null hSub Real.volume_singleton
      rw [Measure.restrict_congr_set hEq]
      exact ((hφCont.mono (diff_subset.trans Ioo_subset_Icc_self)).mul hψ'Cont).aestronglyMeasurable
        (measurableSet_Ioo.diff (measurableSet_singleton 0))
    refine (MemLp.of_bound hMeas (max Mφ 0 * M) ?_).integrable one_le_two
    have hNe0 : ∀ᵐ s ∂(volume.restrict (Ioo a b)), s ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with s hs _
      exact hs
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hNe0] with s hs hs0
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hMφ ⟨s, Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left _ _))
      (hψ'Bd s hs hs0) (abs_nonneg _) (le_max_right _ _)
  rw [intervalIntegral.integral_add hI1 hI2] at hFTC
  linarith only [hFTC]

set_option maxHeartbeats 800000 in
/-- **Split-Plane Weak PDE Extension (`weak_pde_of_splitPlane_lip`)**:
Extends `IsWeakDivEllipticRHS.weak_pde` from `C^∞_c(Ω)` to any test function `ψ` that is continuous
with compact support `tsupport ψ ⊆ Ω`, `C¹` on `Ω \ {t = 0}` with bounded gradient `|∇ψ| ≤ M_ψ`,
when `a, f₁, f₂` are continuous and bounded on `Ω \ {t = 0}`! -/
theorem weak_pde_of_splitPlane_lip {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ} {Lam M_f M_ψ : ℝ} (hLam : 0 ≤ Lam) (hMf : 0 ≤ M_f) (hMψ : 0 ≤ M_ψ)
    (haCont : ContinuousOn a (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hf₁Cont : ContinuousOn f₁ (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hf₂Cont : ContinuousOn f₂ (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (haBd : ∀ p ∈ Ω, p.1 ≠ 0 → |a p| ≤ Lam)
    (hf₁Bd : ∀ p ∈ Ω, p.1 ≠ 0 → |f₁ p| ≤ M_f)
    (hf₂Bd : ∀ p ∈ Ω, p.1 ≠ 0 → |f₂ p| ≤ M_f)
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y)
    {ψ : ℝ × ℝ → ℝ} (hψCont : Continuous ψ) (hSupp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω)
    (hψCD1 : ContDiffOn ℝ 1 ψ (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hψGradBd : ∀ p ∈ Ω, p.1 ≠ 0 → |fderiv ℝ ψ p (1, 0)| ≤ M_ψ ∧ |fderiv ℝ ψ p (0, 1)| ≤ M_ψ) :
    (∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1))) =
    (∫ p : ℝ × ℝ, (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1))) := by
  let S0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0}
  have hS0Open : IsOpen (Ω \ S0) := hΩ.sdiff (isClosed_eq continuous_fst continuous_const)
  by_cases hNe : (tsupport ψ).Nonempty
  · -- Construct compact `K ⊆ Ω` and padding radius `r₀ > 0` containing `tsupport ψ + closedBall 0 r₀`:
    have hCov : ∀ p ∈ tsupport ψ, ∃ r > 0, Metric.closedBall p (2 * r) ⊆ Ω := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ p (hSub hp)
      exact ⟨r / 4, by positivity, (Metric.closedBall_subset_ball (by linarith only [hr])).trans hsub⟩
    choose r_p hrpPos hrpSub using hCov
    let U_cov (p : tsupport ψ) : Set (ℝ × ℝ) := Metric.ball p.1 (r_p p.1 p.2)
    obtain ⟨S, hS⟩ := hSupp.elim_finite_subcover U_cov (fun _ => Metric.isOpen_ball)
      fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrpPos p hp)⟩
    have hSne : S.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hNe
      obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hS hp₀); exact ⟨q, hqS⟩
    obtain ⟨q₀, hq₀S, hq₀Min⟩ := S.exists_min_image (fun q => r_p q.1 q.2) hSne
    let r₀ : ℝ := r_p q₀.1 q₀.2
    have hr₀Pos : 0 < r₀ := hrpPos q₀.1 q₀.2
    let K : Set (ℝ × ℝ) := ⋃ q ∈ S, Metric.closedBall q.1 (2 * r_p q.1 q.2)
    have hKComp : IsCompact K := S.isCompact_biUnion fun q _ => isCompact_closedBall _ _
    have hKSubΩ : K ⊆ Ω := Set.iUnion₂_subset fun q _ => hrpSub q.1 q.2
    have hPadK : ∀ p ∈ tsupport ψ, Metric.closedBall p r₀ ⊆ K := fun p hp x hx => by
      obtain ⟨q, hqS, hpq⟩ := Set.mem_iUnion₂.mp (hS hp)
      refine Set.mem_iUnion₂.mpr ⟨q, hqS, ?_⟩
      rw [Metric.mem_closedBall] at hx ⊢
      calc dist x q.1 ≤ dist x p + dist p q.1 := dist_triangle _ _ _
        _ ≤ r₀ + r_p q.1 q.2 := add_le_add hx (Metric.mem_ball.mp hpq).le
        _ ≤ 2 * r_p q.1 q.2 := by linarith only [hq₀Min q hqS]
    -- Find an enclosing box `[-L, L] × [-L, L]` containing `tsupport ψ`:
    obtain ⟨L₀, hL₀⟩ := hSupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let L : ℝ := max L₀ 0 + 1
    have hLPos : 0 < L := by dsimp only [L]; linarith only [le_max_right L₀ 0]
    have hSuppInBox : tsupport ψ ⊆ Ioo (-L) L ×ˢ Ioo (-L) L := fun p hp => by
      have h1 : dist p 0 ≤ L₀ := hL₀ hp
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at h1
      have hA : |p.1| ≤ L₀ := (le_max_left _ _).trans h1
      have hB : |p.2| ≤ L₀ := (le_max_right _ _).trans h1
      have hL₀Le : L₀ < L := by dsimp only [L]; linarith only [le_max_left L₀ 0]
      exact ⟨⟨by linarith only [(abs_le.mp hA).1, hL₀Le], by linarith only [(abs_le.mp hA).2, hL₀Le]⟩,
        ⟨by linarith only [(abs_le.mp hB).1, hL₀Le], by linarith only [(abs_le.mp hB).2, hL₀Le]⟩⟩
    -- Define `ψ_t`, `ψ_y` supported in `tsupport ψ` and globally bounded by `M_ψ`:
    let ψ_t : ℝ × ℝ → ℝ := fun p => fderiv ℝ ψ p (1, 0)
    let ψ_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ ψ p (0, 1)
    have hψOut (p : ℝ × ℝ) (hp : p ∉ tsupport ψ) : ψ p = 0 ∧ ψ_t p = 0 ∧ ψ_y p = 0 := by
      have h1 : ψ p = 0 := image_eq_zero_of_notMem_tsupport hp
      have h2 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)
      exact ⟨h1, by dsimp only [ψ_t]; rw [h2]; simp, by dsimp only [ψ_y]; rw [h2]; simp⟩
    have hψCD1Compl : ContDiffOn ℝ 1 ψ (S0ᶜ) := fun p hp => by
      by_cases hpT : p ∈ tsupport ψ
      · exact (hψCD1.contDiffAt (hS0Open.mem_nhds ⟨hSub hpT, hp⟩)).contDiffWithinAt
      · have hEv : ψ =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hpT)
            fun q hq => image_eq_zero_of_notMem_tsupport hq
        exact (contDiffAt_const.congr_of_eventuallyEq hEv).contDiffWithinAt
    have hψtCont : ContinuousOn ψ_t (S0ᶜ) :=
      (hψCD1Compl.continuousOn_fderiv_of_isOpen (isClosed_eq continuous_fst continuous_const).isOpen_compl le_rfl).clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
    have hψyCont : ContinuousOn ψ_y (S0ᶜ) :=
      (hψCD1Compl.continuousOn_fderiv_of_isOpen (isClosed_eq continuous_fst continuous_const).isOpen_compl le_rfl).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    have hψGradGlob (p : ℝ × ℝ) (hp : p.1 ≠ 0) : |ψ_t p| ≤ M_ψ ∧ |ψ_y p| ≤ M_ψ := by
      by_cases hpT : p ∈ tsupport ψ
      · exact hψGradBd p (hSub hpT) hp
      · rw [(hψOut p hpT).2.1, (hψOut p hpT).2.2, abs_zero]; exact ⟨hMψ, hMψ⟩
    -- Mollifiers `φ_n` of radius `r₀ / (n + 2)`:
    let φ_n (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
      { rIn := r₀ / (2 * ((n + 2 : ℕ) : ℝ))
        rOut := r₀ / ((n + 2 : ℕ) : ℝ)
        rIn_pos := by positivity
        rIn_lt_rOut := by
          have hP : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          rw [div_lt_div_iff₀ (by positivity) hP]; nlinarith only [hr₀Pos, hP] }
    let ρ (n : ℕ) : ℝ × ℝ → ℝ := (φ_n n).normed volume
    let ψ_n (n : ℕ) : ℝ × ℝ → ℝ := ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
    have hψnSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ_n n) :=
      (φ_n n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ_n n).contDiff_normed hψCont.locallyIntegrable
    have hψnSuppSub (n : ℕ) : tsupport (ψ_n n) ⊆ K := by
      refine closure_minimal (fun x hx => ?_) hKComp.isClosed
      by_contra hNotK; apply hx
      dsimp only [ψ_n, MeasureTheory.convolution]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp only [Pi.zero_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      by_cases ht : t ∈ tsupport (ρ n)
      · rw [(φ_n n).tsupport_normed_eq (μ := volume)] at ht
        have hNorm : ‖t‖ ≤ r₀ :=
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using ht : ‖t‖ ≤ r₀ / ((n + 2 : ℕ) : ℝ)).trans
            (div_le_self hr₀Pos.le (by exact_mod_cast (by omega : 1 ≤ n + 2)))
        have hNotψ : x - t ∉ tsupport ψ := fun hψMem => hNotK (hPadK (x - t) hψMem
          (by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel]; exact hNorm))
        rw [image_eq_zero_of_notMem_tsupport hNotψ, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
    have hψnHasComp (n : ℕ) : HasCompactSupport (ψ_n n) :=
      hKComp.of_isClosed_subset (isClosed_tsupport _) (hψnSuppSub n)
    -- Exact derivative formula for `ψ_n`: `fderiv ℝ (ψ_n n) p (1, 0) = (ρ n ⋆ ψ_t) p` and same for `(0, 1)`!
    have hDerivEq (n : ℕ) (p : ℝ × ℝ) :
        fderiv ℝ (ψ_n n) p (1, 0) = (∫ q : ℝ × ℝ, ρ n (p - q) * ψ_t q) ∧
        fderiv ℝ (ψ_n n) p (0, 1) = (∫ q : ℝ × ℝ, ρ n (p - q) * ψ_y q) := by
      have hρCD : ContDiff ℝ (⊤ : ℕ∞) (ρ n) := (φ_n n).contDiff_normed
      have hρComp : HasCompactSupport (ρ n) := (φ_n n).hasCompactSupport_normed
      have hFd := hρComp.hasFDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
        (hρCD.of_le (WithTop.coe_le_coe.mpr le_top)) hψCont.locallyIntegrable p
      have hConvDeriv (v : ℝ × ℝ) :
          fderiv ℝ (ψ_n n) p v = ∫ q : ℝ × ℝ, fderiv ℝ (ρ n) (p - q) v * ψ q := by
        rw [hFd.fderiv, convolution_def]
        have hIntConv : Integrable (fun t : ℝ × ℝ =>
            ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ (ρ n) t) (ψ (p - t))) volume := by
          have hC : Continuous (fun t : ℝ × ℝ =>
              ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ (ρ n) t) (ψ (p - t))) :=
            (((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)).continuous.comp
              (hρCD.continuous_fderiv (by simp))).clm_apply (hψCont.comp (continuous_const.sub continuous_id))
          have hS : HasCompactSupport (fun t : ℝ × ℝ =>
              ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ (ρ n) t) (ψ (p - t))) :=
            HasCompactSupport.of_support_subset_isCompact (hρComp.fderiv ℝ).isCompact
              fun t ht => subset_tsupport _ fun h0 => ht (by simp [h0])
          exact hC.integrable_of_hasCompactSupport hS
        have hEval := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hIntConv
        change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t : ℝ × ℝ,
          ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ (ρ n) t) (ψ (p - t))) = _
        rw [← hEval]
        simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        simpa [sub_sub_cancel] using (MeasureTheory.integral_sub_left_eq_self
          (fun t : ℝ × ℝ => fderiv ℝ (ρ n) t v * ψ (p - t)) volume p).symm
      -- Now integrate by parts on `B := [-L, L] × [-L, L]`!
      let B : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (-L) L
      have hBComp : IsCompact B := isCompact_Icc.prod isCompact_Icc
      have hOutZero (g : ℝ × ℝ → ℝ) (hg : ∀ q ∉ tsupport ψ, g q = 0) :
          (∫ q : ℝ × ℝ, g q) = ∫ q in B, g q :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq =>
          hg q fun hT => hq (prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self (hSuppInBox hT))).symm
      have hFub1 (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F B) :
          (∫ q in B, F q) = ∫ y in (-L)..L, ∫ t in (-L)..L, F (t, y) := by
        dsimp only [B] at hF ⊢; unfold IntegrableOn at hF
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hF ⊢
        rw [MeasureTheory.integral_prod_symm F hF]
        rw [intervalIntegral.integral_of_le (by linarith only [hLPos]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith only [hLPos]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hFub2 (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F B) :
          (∫ q in B, F q) = ∫ t in (-L)..L, ∫ y in (-L)..L, F (t, y) := by
        dsimp only [B] at hF ⊢; unfold IntegrableOn at hF
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hF ⊢
        rw [MeasureTheory.integral_prod F hF]
        rw [intervalIntegral.integral_of_le (by linarith only [hLPos]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith only [hLPos]), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hρtC : Continuous (fun q => fderiv ℝ (ρ n) (p - q) (1, 0)) :=
        ((hρCD.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
      have hρyC : Continuous (fun q => fderiv ℝ (ρ n) (p - q) (0, 1)) :=
        ((hρCD.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
      have hρC : Continuous (fun q => ρ n (p - q)) := (φ_n n).continuous_normed.comp (continuous_const.sub continuous_id)
      have hIntPsiT : IntegrableOn (fun q => ρ n (p - q) * ψ_t q) B := by
        haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBComp.measure_lt_top⟩
        have hEqB : B =ᵐ[volume] (B \ S0) := by
          rw [ae_eq_set]
          exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero,
            by simp [diff_subset]⟩
        have hMeas : AEStronglyMeasurable (fun q => ρ n (p - q) * ψ_t q) (volume.restrict B) := by
          rw [Measure.restrict_congr_set hEqB]
          exact (hρC.continuousOn.mul (hψtCont.mono (show B \ S0 ⊆ S0ᶜ from fun _ h => h.2))).aestronglyMeasurable
            (hBComp.measurableSet.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
        obtain ⟨Mρ, hMρ⟩ := (hBComp.image_of_continuousOn hρC.continuousOn.norm).bddAbove
        refine (MemLp.of_bound hMeas (max Mρ 0 * M_ψ) ?_).integrable one_le_two
        filter_upwards [ae_restrict_mem hBComp.measurableSet, ae_restrict_of_ae ae_fst_ne_zero] with q hq hq0
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hMρ ⟨q, hq, rfl⟩).trans (le_max_left _ _)) (hψGradGlob q hq0).1 (abs_nonneg _) (le_max_right _ _)
      have hIntPsiY : IntegrableOn (fun q => ρ n (p - q) * ψ_y q) B := by
        haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBComp.measure_lt_top⟩
        have hEqB : B =ᵐ[volume] (B \ S0) := by
          rw [ae_eq_set]
          exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero,
            by simp [diff_subset]⟩
        have hMeas : AEStronglyMeasurable (fun q => ρ n (p - q) * ψ_y q) (volume.restrict B) := by
          rw [Measure.restrict_congr_set hEqB]
          exact (hρC.continuousOn.mul (hψyCont.mono (show B \ S0 ⊆ S0ᶜ from fun _ h => h.2))).aestronglyMeasurable
            (hBComp.measurableSet.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
        obtain ⟨Mρ, hMρ⟩ := (hBComp.image_of_continuousOn hρC.continuousOn.norm).bddAbove
        refine (MemLp.of_bound hMeas (max Mρ 0 * M_ψ) ?_).integrable one_le_two
        filter_upwards [ae_restrict_mem hBComp.measurableSet, ae_restrict_of_ae ae_fst_ne_zero] with q hq hq0
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hMρ ⟨q, hq, rfl⟩).trans (le_max_left _ _)) (hψGradGlob q hq0).2 (abs_nonneg _) (le_max_right _ _)
      have hEndT (y : ℝ) : ψ (-L, y) = 0 ∧ ψ (L, y) = 0 := by
        constructor <;> refine image_eq_zero_of_notMem_tsupport fun h => ?_
        · exact lt_irrefl (-L) (hSuppInBox h).1.1
        · exact lt_irrefl L (hSuppInBox h).1.2
      have hEndY (t : ℝ) : ψ (t, -L) = 0 ∧ ψ (t, L) = 0 := by
        constructor <;> refine image_eq_zero_of_notMem_tsupport fun h => ?_
        · exact lt_irrefl (-L) (hSuppInBox h).2.1
        · exact lt_irrefl L (hSuppInBox h).2.2
      constructor
      · rw [hConvDeriv (1, 0), hOutZero _ (fun q hq => by rw [(hψOut q hq).1, mul_zero]),
          hOutZero _ (fun q hq => by rw [(hψOut q hq).2.1, mul_zero])]
        have hInt : IntegrableOn (fun q => fderiv ℝ (ρ n) (p - q) (1, 0) * ψ q) B :=
          (hρtC.continuousOn.mul hψCont.continuousOn).integrableOn_compact hBComp
        rw [hFub1 _ hInt, hFub1 _ hIntPsiT]
        refine intervalIntegral.integral_congr fun y _ => ?_
        have hIBP := ibp_1d_split_zero (by linarith only [hLPos]) hMψ
          (φ := fun s => ρ n (p - (s, y))) (φ' := fun s => -fderiv ℝ (ρ n) (p - (s, y)) (1, 0))
          (ψ := fun s => ψ (s, y)) (ψ' := fun s => ψ_t (s, y))
          ((hρC.comp (continuous_id.prodMk continuous_const)).continuousOn)
          (((hρtC.comp (continuous_id.prodMk continuous_const)).neg).continuousOn)
          (fun s _ => by
            have hd1 := (hρCD.differentiable (by simp) (p - (s, y))).hasFDerivAt
            have hd2 : HasDerivAt (fun τ => p - (τ, y)) ((-1 : ℝ), (0 : ℝ)) s := by
              have hEq : (fun τ => p - (τ, y)) = fun τ => (p.1 - τ, p.2 - y) := funext fun τ => by ext <;> simp
              rw [hEq]
              exact ((hasDerivAt_const s p.1).sub (hasDerivAt_id s) |>.congr_deriv (by ring)).prodMk (hasDerivAt_const s (p.2 - y))
            have hC := hd1.comp_hasDerivAt s hd2
            have hNeg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
            rw [hNeg, ContinuousLinearMap.map_neg] at hC; exact hC)
          ((hψCont.comp (continuous_id.prodMk continuous_const)).continuousOn)
          (hψtCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => hs.2)
          (fun s _ hs0 => (((hψCD1Compl.contDiffAt ((isClosed_eq continuous_fst continuous_const).isOpen_compl.mem_nhds hs0)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s y)))
          (fun s _ hs0 => (hψGradGlob (s, y) hs0).1)
          (hEndT y).1 (hEndT y).2
        simp only [neg_mul, intervalIntegral.integral_neg, neg_neg] at hIBP
        exact hIBP.symm
      · rw [hConvDeriv (0, 1), hOutZero _ (fun q hq => by rw [(hψOut q hq).1, mul_zero]),
          hOutZero _ (fun q hq => by rw [(hψOut q hq).2.2, mul_zero])]
        have hInt : IntegrableOn (fun q => fderiv ℝ (ρ n) (p - q) (0, 1) * ψ q) B :=
          (hρyC.continuousOn.mul hψCont.continuousOn).integrableOn_compact hBComp
        rw [hFub2 _ hInt, hFub2 _ hIntPsiY]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with t ht0 _
        have hLine (s : ℝ) (_ : s ∈ Set.uIcc (-L) L) :
            HasDerivAt (fun τ => ρ n (p - (t, τ)) * ψ (t, τ))
              ((-fderiv ℝ (ρ n) (p - (t, s)) (0, 1)) * ψ (t, s) + ρ n (p - (t, s)) * ψ_y (t, s)) s := by
          have hd1 := (hρCD.differentiable (by simp) (p - (t, s))).hasFDerivAt
          have hd2 : HasDerivAt (fun τ => p - (t, τ)) ((0 : ℝ), (-1 : ℝ)) s := by
            have hEq : (fun τ => p - (t, τ)) = fun τ => (p.1 - t, p.2 - τ) := funext fun τ => by ext <;> simp
            rw [hEq]
            exact (hasDerivAt_const s (p.1 - t)).prodMk ((hasDerivAt_const s p.2).sub (hasDerivAt_id s) |>.congr_deriv (by ring))
          have hR := hd1.comp_hasDerivAt s hd2
          have hNeg : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [hNeg, ContinuousLinearMap.map_neg] at hR
          have hP := (((hψCD1Compl.contDiffAt ((isClosed_eq continuous_fst continuous_const).isOpen_compl.mem_nhds ht0)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt s
            ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
          exact hR.mul hP
        have hC1 : IntervalIntegrable (fun s => -fderiv ℝ (ρ n) (p - (t, s)) (0, 1) * ψ (t, s)) volume (-L) L :=
          (((hρyC.comp (continuous_const.prodMk continuous_id)).neg).mul
            (hψCont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-L) L
        have hC2 : IntervalIntegrable (fun s => ρ n (p - (t, s)) * ψ_y (t, s)) volume (-L) L :=
          (((hρC.comp (continuous_const.prodMk continuous_id)).continuousOn).mul
            (hψyCont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ht0)).intervalIntegrable_of_Icc
              (by linarith only [hLPos])
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hLine (hC1.add hC2)
        rw [intervalIntegral.integral_add hC1 hC2, (hEndY t).1, (hEndY t).2, mul_zero, mul_zero, sub_self] at hFTC
        simp only [neg_mul, intervalIntegral.integral_neg] at hFTC
        linarith only [hFTC]
    -- Uniform bound `|fderiv (ψ_n n) p v| ≤ M_ψ` and a.e. pointwise convergence (`p.1 ≠ 0`)!
    have hDerivBd (n : ℕ) (p : ℝ × ℝ) :
        |fderiv ℝ (ψ_n n) p (1, 0)| ≤ M_ψ ∧ |fderiv ℝ (ψ_n n) p (0, 1)| ≤ M_ψ := by
      have hBound (g : ℝ × ℝ → ℝ) (hgBd : ∀ q : ℝ × ℝ, q.1 ≠ 0 → |g q| ≤ M_ψ)
          (hgCont : ContinuousOn g (S0ᶜ)) (hgOut : ∀ q ∉ tsupport ψ, g q = 0) :
          |∫ q : ℝ × ℝ, ρ n (p - q) * g q| ≤ M_ψ := by
        have hInt1 : Integrable (fun q => ρ n (p - q) * M_ψ) volume :=
          (((φ_n n).integrable_normed.comp_sub_left p).mul_const M_ψ)
        have hInt2 : Integrable (fun q => ‖ρ n (p - q) * g q‖) volume := by
          have hMeas : AEStronglyMeasurable (fun q => ρ n (p - q) * g q) volume := by
            have hEqU : (Set.univ : Set (ℝ × ℝ)) =ᵐ[volume] (S0ᶜ) := by
              rw [ae_eq_set]
              exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 h) volume_verticalLine_zero, by simp⟩
            have h1 : ContinuousOn (fun q => ρ n (p - q) * g q) S0ᶜ :=
              (((φ_n n).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).continuousOn.mul hgCont
            have h2 := h1.aestronglyMeasurable (μ := volume) (isClosed_eq continuous_fst continuous_const).isOpen_compl.measurableSet
            rwa [← Measure.restrict_congr_set hEqU, Measure.restrict_univ] at h2
          refine (hInt1.mono' hMeas ?_).norm
          filter_upwards [ae_fst_ne_zero] with q hq0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ_n n).nonneg_normed _)]
          exact mul_le_mul_of_nonneg_left (hgBd q hq0) ((φ_n n).nonneg_normed _)
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hMono : (∫ q : ℝ × ℝ, ‖ρ n (p - q) * g q‖) ≤ ∫ q : ℝ × ℝ, ρ n (p - q) * M_ψ := by
          refine integral_mono_ae hInt2 hInt1 ?_
          filter_upwards [ae_fst_ne_zero] with q hq0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ_n n).nonneg_normed _)]
          exact mul_le_mul_of_nonneg_left (hgBd q hq0) ((φ_n n).nonneg_normed _)
        refine hMono.trans_eq ?_
        rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (ρ n) volume p,
          (φ_n n).integral_normed, one_mul]
      rw [(hDerivEq n p).1, (hDerivEq n p).2]
      exact ⟨hBound ψ_t (fun q hq => (hψGradGlob q hq).1) hψtCont (fun q hq => (hψOut q hq).2.1),
        hBound ψ_y (fun q hq => (hψGradGlob q hq).2) hψyCont (fun q hq => (hψOut q hq).2.2)⟩
    have hDerivTend (p : ℝ × ℝ) (hp0 : p.1 ≠ 0) :
        Tendsto (fun n => fderiv ℝ (ψ_n n) p (1, 0)) atTop (𝓝 (ψ_t p)) ∧
        Tendsto (fun n => fderiv ℝ (ψ_n n) p (0, 1)) atTop (𝓝 (ψ_y p)) := by
      have hLim (g : ℝ × ℝ → ℝ) (hgCont : ContinuousOn g (S0ᶜ)) (hgBd : ∀ q, q.1 ≠ 0 → |g q| ≤ M_ψ) :
          Tendsto (fun n => ∫ q : ℝ × ℝ, ρ n (p - q) * g q) atTop (𝓝 (g p)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hAt : ContinuousAt g p := hgCont.continuousAt ((isClosed_eq continuous_fst continuous_const).isOpen_compl.mem_nhds hp0)
        obtain ⟨δ, hδ, hδCont⟩ := Metric.continuousAt_iff.mp hAt (ε / 2) (half_pos hε)
        obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / δ)
        refine ⟨N, fun n hn => ?_⟩
        have hRad : r₀ / ((n + 2 : ℕ) : ℝ) < δ := by
          have hP : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          rw [div_lt_iff₀ hP]
          have h1 : (N : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + 2)
          have h2 := hN.trans h1
          rw [div_lt_iff₀ hδ] at h2; linarith only [h2]
        have hSub : (∫ q : ℝ × ℝ, ρ n (p - q) * g q) - g p = ∫ q : ℝ × ℝ, ρ n (p - q) * (g q - g p) := by
          have hI1 : Integrable (fun q => ρ n (p - q) * g p) volume :=
            ((φ_n n).integrable_normed.comp_sub_left p).mul_const (g p)
          have hI2 : Integrable (fun q => ρ n (p - q) * g q) volume := by
            have hMeas : AEStronglyMeasurable (fun q => ρ n (p - q) * g q) volume := by
              have hEqU : (Set.univ : Set (ℝ × ℝ)) =ᵐ[volume] (S0ᶜ) := by
                rw [ae_eq_set]
                exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 h) volume_verticalLine_zero, by simp⟩
              have h1 : ContinuousOn (fun q => ρ n (p - q) * g q) S0ᶜ :=
                (((φ_n n).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).continuousOn.mul hgCont
              have h2 := h1.aestronglyMeasurable (μ := volume) (isClosed_eq continuous_fst continuous_const).isOpen_compl.measurableSet
              rwa [← Measure.restrict_congr_set hEqU, Measure.restrict_univ] at h2
            refine (((φ_n n).integrable_normed.comp_sub_left p).mul_const M_ψ).mono' hMeas ?_
            filter_upwards [ae_fst_ne_zero] with q hq0
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ_n n).nonneg_normed _)]
            exact mul_le_mul_of_nonneg_left (hgBd q hq0) ((φ_n n).nonneg_normed _)
          have hG : g p = ∫ q : ℝ × ℝ, ρ n (p - q) * g p := by
            rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (ρ n) volume p,
              (φ_n n).integral_normed, one_mul]
          conv_lhs => rw [hG]
          rw [← integral_sub hI2 hI1]
          exact congr_arg (MeasureTheory.integral volume) (funext fun q => by ring)
        rw [Real.dist_eq, hSub, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_lt ?_
        have hI : Integrable (fun q => ‖ρ n (p - q) * (g q - g p)‖) volume := by
          have hMeas : AEStronglyMeasurable (fun q => ρ n (p - q) * (g q - g p)) volume := by
            have hEqU : (Set.univ : Set (ℝ × ℝ)) =ᵐ[volume] (S0ᶜ) := by
              rw [ae_eq_set]
              exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 h) volume_verticalLine_zero, by simp⟩
            have h1 : ContinuousOn (fun q => ρ n (p - q) * (g q - g p)) S0ᶜ :=
              (((φ_n n).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).continuousOn.mul (hgCont.sub continuousOn_const)
            have h2 := h1.aestronglyMeasurable (μ := volume) (isClosed_eq continuous_fst continuous_const).isOpen_compl.measurableSet
            rwa [← Measure.restrict_congr_set hEqU, Measure.restrict_univ] at h2
          refine ((((φ_n n).integrable_normed.comp_sub_left p).mul_const (2 * M_ψ)).mono' hMeas ?_).norm
          filter_upwards [ae_fst_ne_zero] with q hq0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ_n n).nonneg_normed _)]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hgBd q hq0, hgBd p hp0])) ((φ_n n).nonneg_normed _)
        have hMono : (∫ q : ℝ × ℝ, ‖ρ n (p - q) * (g q - g p)‖) ≤ ∫ q : ℝ × ℝ, ρ n (p - q) * (ε / 2) := by
          refine integral_mono_ae hI (((φ_n n).integrable_normed.comp_sub_left p).mul_const (ε / 2)) ?_
          filter_upwards with q
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ_n n).nonneg_normed _)]
          by_cases hqMem : p - q ∈ tsupport (ρ n)
          · rw [(φ_n n).tsupport_normed_eq (μ := volume)] at hqMem
            have hDist : dist q p < δ := by
              rw [dist_comm, dist_eq_norm]
              exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using hqMem : ‖p - q‖ ≤ r₀ / ((n + 2 : ℕ) : ℝ)).trans_lt hRad
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hδCont hDist).le) ((φ_n n).nonneg_normed _)
          · have h0 : ρ n (p - q) = 0 := image_eq_zero_of_notMem_tsupport hqMem
            dsimp only [ρ] at h0
            rw [h0, zero_mul]
            exact mul_nonneg ((φ_n n).nonneg_normed _) (half_pos hε).le
        rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (ρ n) volume p,
          (φ_n n).integral_normed, one_mul] at hMono
        linarith only [hMono, hε]
      constructor
      · simp_rw [fun n => (hDerivEq n p).1]; exact hLim ψ_t hψtCont (fun q hq => (hψGradGlob q hq).1)
      · simp_rw [fun n => (hDerivEq n p).2]; exact hLim ψ_y hψyCont (fun q hq => (hψGradGlob q hq).2)
    -- Pass `n → ∞` in `hPDE.weak_pde (ψ_n n)` via Dominated Convergence on `K`!
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
    have hEqK : K =ᵐ[volume] (K \ S0) := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero, by simp [diff_subset]⟩
    have hgtInt : IntegrableOn g_t K := (hPDE.gt_memLp K hKComp hKSubΩ).integrable one_le_two
    have hgyLp : MemLp g_y 2 (volume.restrict K) := hPDE.gy_memLp K hKComp hKSubΩ
    have haLp : MemLp a 2 (volume.restrict K) := by
      have hMeas : AEStronglyMeasurable a (volume.restrict K) := by
        rw [Measure.restrict_congr_set hEqK]
        exact (haCont.mono (show K \ S0 ⊆ Ω \ S0 from fun p hp => ⟨hKSubΩ hp.1, hp.2⟩)).aestronglyMeasurable
          (hKComp.measurableSet.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
      refine MemLp.of_bound hMeas Lam ?_
      filter_upwards [ae_restrict_mem hKComp.measurableSet, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
      rw [Real.norm_eq_abs]; exact haBd p (hKSubΩ hp) hp0
    have hagyInt : IntegrableOn (fun p => a p * g_y p) K := haLp.integrable_mul hgyLp
    have hfInt {f : ℝ × ℝ → ℝ} (hfC : ContinuousOn f (Ω \ S0)) (hfB : ∀ p ∈ Ω, p.1 ≠ 0 → |f p| ≤ M_f) :
        IntegrableOn f K := by
      have hMeas : AEStronglyMeasurable f (volume.restrict K) := by
        rw [Measure.restrict_congr_set hEqK]
        exact (hfC.mono (show K \ S0 ⊆ Ω \ S0 from fun p hp => ⟨hKSubΩ hp.1, hp.2⟩)).aestronglyMeasurable
          (hKComp.measurableSet.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
      refine (MemLp.of_bound hMeas M_f ?_).integrable one_le_two
      filter_upwards [ae_restrict_mem hKComp.measurableSet, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
      rw [Real.norm_eq_abs]; exact hfB p (hKSubΩ hp) hp0
    have hf₁Int := hfInt hf₁Cont hf₁Bd
    have hf₂Int := hfInt hf₂Cont hf₂Bd
    have hLimPair {h₁ h₂ : ℝ × ℝ → ℝ} (hh₁ : IntegrableOn h₁ K) (hh₂ : IntegrableOn h₂ K) :
        Tendsto (fun n => ∫ p : ℝ × ℝ, (h₁ p * fderiv ℝ (ψ_n n) p (1, 0) + h₂ p * fderiv ℝ (ψ_n n) p (0, 1)))
          atTop (𝓝 (∫ p : ℝ × ℝ, (h₁ p * ψ_t p + h₂ p * ψ_y p))) := by
      have hRestrictN (n : ℕ) :
          (∫ p : ℝ × ℝ, (h₁ p * fderiv ℝ (ψ_n n) p (1, 0) + h₂ p * fderiv ℝ (ψ_n n) p (0, 1))) =
          ∫ p in K, (h₁ p * fderiv ℝ (ψ_n n) p (1, 0) + h₂ p * fderiv ℝ (ψ_n n) p (0, 1)) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ (ψ_n n) p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
            hp (hψnSuppSub n (tsupport_fderiv_subset ℝ h))
          rw [h0]; simp).symm
      have hRestrictLim :
          (∫ p : ℝ × ℝ, (h₁ p * ψ_t p + h₂ p * ψ_y p)) = ∫ p in K, (h₁ p * ψ_t p + h₂ p * ψ_y p) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have hNotT : p ∉ tsupport ψ := fun hT => hp (hPadK p hT (Metric.mem_closedBall_self hr₀Pos.le))
          rw [(hψOut p hNotT).2.1, (hψOut p hNotT).2.2, mul_zero, mul_zero, add_zero]).symm
      simp_rw [hRestrictN]; rw [hRestrictLim]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun p => (‖h₁ p‖ + ‖h₂ p‖) * M_ψ) ?_ ((hh₁.norm.add hh₂.norm).mul_const M_ψ) ?_ ?_
      · intro n
        have hC1 : Continuous (fun p => fderiv ℝ (ψ_n n) p (1, 0)) := ((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
        have hC2 : Continuous (fun p => fderiv ℝ (ψ_n n) p (0, 1)) := ((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hh₁.aestronglyMeasurable.mul hC1.aestronglyMeasurable).add (hh₂.aestronglyMeasurable.mul hC2.aestronglyMeasurable)
      · intro n
        filter_upwards with p
        rw [Real.norm_eq_abs]
        have hT := abs_add_le (h₁ p * fderiv ℝ (ψ_n n) p (1, 0)) (h₂ p * fderiv ℝ (ψ_n n) p (0, 1))
        rw [abs_mul, abs_mul] at hT
        have hA := mul_le_mul_of_nonneg_left (hDerivBd n p).1 (abs_nonneg (h₁ p))
        have hB := mul_le_mul_of_nonneg_left (hDerivBd n p).2 (abs_nonneg (h₂ p))
        simp only [Real.norm_eq_abs]; linarith only [hT, hA, hB]
      · filter_upwards [ae_restrict_of_ae ae_fst_ne_zero] with p hp0
        exact ((hDerivTend p hp0).1.const_mul (h₁ p)).add ((hDerivTend p hp0).2.const_mul (h₂ p))
    have hL := hLimPair hgtInt hagyInt
    have hR := hLimPair hf₁Int hf₂Int
    have hEqN (n : ℕ) := hPDE.weak_pde (ψ_n n) (hψnSmooth n) (hψnHasComp n) ((hψnSuppSub n).trans hKSubΩ)
    simp_rw [hEqN] at hL
    exact tendsto_nhds_unique hL hR
  · -- Empty `tsupport ψ`: `ψ ≡ 0`, both sides are `0`!
    rw [Set.not_nonempty_iff_eq_empty] at hNe
    have hψ0 : ψ = 0 := funext fun p => image_eq_zero_of_notMem_tsupport (by rw [hNe]; simp)
    rw [hψ0]; simp

/-! ### Part 2: Split-Plane Caccioppoli, 2D Poincaré, and Inhomogeneous Widman Hole-Filling -/

set_option maxHeartbeats 600000 in
/-- **Split-Plane Caccioppoli Inequality on Balls**:
for any weak solution `w` continuous on `Ω`, `C¹` on `Ω \ {t = 0}` with bounded gradient `|∇w| ≤ M_w`,
and coefficients `a, f₁, f₂` continuous & bounded on `Ω \ {t = 0}` with `lam ≤ a ≤ Lam`:
`∫_{ball p₀ r} |∇w|² ≤ (80 max(1, Lam) / min(1, lam)) / (R - r)² * ∫_{ball p₀ R \ ball p₀ r} (w - c)² + (4 (1 + lam⁻¹) / min(1, lam)) * ∫_{ball p₀ R} (f₁² + f₂²)`! -/
theorem splitPlane_caccioppoli_ball {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {r R lam Lam M_f M_w : ℝ} (hr : 0 < r) (hrR : r < R)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hMf : 0 ≤ M_f) (hMw : 0 ≤ M_w)
    (hBallSub : Metric.closedBall p₀ R ⊆ Ω)
    {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ}
    (haCont : ContinuousOn a (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hf₁Cont : ContinuousOn f₁ (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hf₂Cont : ContinuousOn f₂ (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (haGe : ∀ p ∈ Ω, p.1 ≠ 0 → lam ≤ a p)
    (haLe : ∀ p ∈ Ω, p.1 ≠ 0 → a p ≤ Lam)
    (hf₁Bd : ∀ p ∈ Ω, p.1 ≠ 0 → |f₁ p| ≤ M_f)
    (hf₂Bd : ∀ p ∈ Ω, p.1 ≠ 0 → |f₂ p| ≤ M_f)
    (hwCont : ContinuousOn w Ω)
    (hwCD1 : ContDiffOn ℝ 1 w (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hwGradBd : ∀ p ∈ Ω, p.1 ≠ 0 → |fderiv ℝ w p (1, 0)| ≤ M_w ∧ |fderiv ℝ w p (0, 1)| ≤ M_w)
    (hgtEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_t p = fderiv ℝ w p (1, 0))
    (hgyEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_y p = fderiv ℝ w p (0, 1))
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y) (c : ℝ) :
    (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤
      (360 * max 1 Lam / min 1 lam) / (R - r) ^ 2 *
        (∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, (w p - c) ^ 2) +
      (4 * (1 + lam⁻¹) / min 1 lam) *
        (∫ p in Metric.ball p₀ R, ((f₁ p) ^ 2 + (f₂ p) ^ 2)) := by
  let S0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0}
  have hS0Open : IsOpen (Ω \ S0) := hΩ.sdiff (isClosed_eq continuous_fst continuous_const)
  let R' : ℝ := (r + R) / 2
  have hrR' : r < R' := by dsimp only [R']; linarith only [hrR]
  have hR'R : R' < R := by dsimp only [R']; linarith only [hrR]
  let η : ℝ × ℝ → ℝ := cubicCutoff2D p₀ r R'
  let ψ : ℝ × ℝ → ℝ := fun p => (η p) ^ 2 * (w p - c)
  have hηCD1 : ContDiff ℝ 1 η := cubicCutoff2D_contDiff p₀ hr hrR'
  have hηSupp : tsupport η ⊆ Metric.closedBall p₀ R' := cubicCutoff2D_tsupport_subset p₀ hrR'
  have hR'SubΩ : Metric.closedBall p₀ R' ⊆ Ω := (Metric.closedBall_subset_closedBall hR'R.le).trans hBallSub
  have hψSupp : tsupport ψ ⊆ Metric.closedBall p₀ R' := by
    refine closure_minimal (fun p hp => hηSupp (subset_tsupport η fun h0 => hp (by dsimp only [ψ]; rw [h0]; simp)))
      Metric.isClosed_closedBall
  have hψComp : HasCompactSupport ψ := (isCompact_closedBall p₀ R').of_isClosed_subset (isClosed_tsupport ψ) hψSupp
  have hψCont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ Metric.ball p₀ R
    · exact ((hηCD1.continuous.continuousAt.pow 2).mul ((hwCont.continuousAt (hΩ.mem_nhds (hBallSub (Metric.ball_subset_closedBall hp)))).sub continuousAt_const))
    · have hEv : ψ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        have hOut : p ∈ (Metric.closedBall p₀ R')ᶜ := fun hM => hp (Metric.closedBall_subset_ball hR'R hM)
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hOut] with q hq
        exact image_eq_zero_of_notMem_tsupport fun hT => hq (hψSupp hT)
      exact continuousAt_const.congr hEv.symm
  have hψCD1 : ContDiffOn ℝ 1 ψ (Ω \ S0) :=
    (hηCD1.contDiffOn.pow 2).mul (hwCD1.sub contDiffOn_const)
  have hψDeriv (p : ℝ × ℝ) (hp : p ∈ Ω) (hp0 : p.1 ≠ 0) (v : ℝ × ℝ) :
      fderiv ℝ ψ p v = (η p) ^ 2 * fderiv ℝ w p v + 2 * η p * fderiv ℝ η p v * (w p - c) := by
    have hdη := (hηCD1.differentiable one_ne_zero p).hasFDerivAt
    have hdw := ((hwCD1.contDiffAt (hS0Open.mem_nhds ⟨hp, hp0⟩)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 := (hdη.pow 2).mul (hdw.sub (hasFDerivAt_const c p))
    change fderiv ℝ ((fun x => (η x) ^ 2) * (w - fun _ => c)) p v = _
    rw [h1.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul, Pi.pow_apply, Pi.sub_apply, sub_zero, pow_one,
      Nat.cast_ofNat]
    ring
  -- Bound `|w - c|` on compact `closedBall p₀ R'`:
  obtain ⟨Mw0, hMw0⟩ := ((isCompact_closedBall p₀ R').image_of_continuousOn
    ((hwCont.mono hR'SubΩ).sub continuousOn_const).norm).bddAbove
  let M_ψ : ℝ := M_w + 2 * ((3 / 2 : ℝ) / (R' - r)) * max Mw0 0
  have hMψNN : 0 ≤ M_ψ := by have := sub_pos.mpr hrR'; dsimp only [M_ψ]; positivity
  have hψGradBd (p : ℝ × ℝ) (hp : p ∈ Ω) (hp0 : p.1 ≠ 0) :
      |fderiv ℝ ψ p (1, 0)| ≤ M_ψ ∧ |fderiv ℝ ψ p (0, 1)| ≤ M_ψ := by
    have hDir (v : ℝ × ℝ) (hvη : |fderiv ℝ η p v| ≤ (3 / 2 : ℝ) / (R' - r)) (hvw : |fderiv ℝ w p v| ≤ M_w) :
        |fderiv ℝ ψ p v| ≤ M_ψ := by
      by_cases hpIn : p ∈ Metric.closedBall p₀ R'
      · rw [hψDeriv p hp hp0 v]
        have hηB := cubicCutoff2D_bounds p₀ hr hrR' p
        have hT := abs_add_le ((η p) ^ 2 * fderiv ℝ w p v) (2 * η p * fderiv ℝ η p v * (w p - c))
        have hA : |(η p) ^ 2 * fderiv ℝ w p v| ≤ M_w := by
          rw [abs_mul, abs_pow, abs_of_nonneg hηB.1]
          have hSq : (η p) ^ 2 ≤ 1 := by nlinarith only [hηB.1, hηB.2]
          exact (mul_le_mul hSq hvw (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hwc : |w p - c| ≤ max Mw0 0 := (hMw0 ⟨p, hpIn, rfl⟩).trans (le_max_left _ _)
        have hB : |2 * η p * fderiv ℝ η p v * (w p - c)| ≤ 2 * ((3 / 2 : ℝ) / (R' - r)) * max Mw0 0 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hηB.1]
          have h1 : 2 * η p * |fderiv ℝ η p v| ≤ 2 * ((3 / 2 : ℝ) / (R' - r)) := by
            have := mul_le_mul hηB.2 hvη (abs_nonneg _) zero_le_one
            nlinarith only [this, hvη]
          exact mul_le_mul h1 hwc (abs_nonneg _) (by have := sub_pos.mpr hrR'; positivity)
        dsimp only [M_ψ]; linarith only [hT, hA, hB]
      · have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hpIn (hψSupp (tsupport_fderiv_subset ℝ h))
        rw [h0]; simpa using hMψNN
    exact ⟨hDir (1, 0) (cubicCutoff2D_fderiv_bounds p₀ hr hrR' p).1 (hwGradBd p hp hp0).1,
      hDir (0, 1) (cubicCutoff2D_fderiv_bounds p₀ hr hrR' p).2.1 (hwGradBd p hp hp0).2⟩
  have hWeak := weak_pde_of_splitPlane_lip hΩ (hlam.le.trans hLam) hMf hMψNN
    haCont hf₁Cont hf₂Cont
    (fun p hp hp0 => by rw [abs_of_pos (hlam.trans_le (haGe p hp hp0))]; exact haLe p hp hp0)
    hf₁Bd hf₂Bd hPDE hψCont hψComp (hψSupp.trans hR'SubΩ) hψCD1 hψGradBd
  -- Exact same pointwise Cauchy–Schwarz/Young algebra as `continuum_caccioppoli_ball` on `B := Metric.ball p₀ R`!
  let B : Set (ℝ × ℝ) := Metric.ball p₀ R
  have hBSubΩ : B ⊆ Ω := Metric.ball_subset_closedBall.trans hBallSub
  have hBR' : Metric.closedBall p₀ R' ⊆ B := Metric.closedBall_subset_ball hR'R
  have hOutZero (F : ℝ × ℝ → ℝ) (hF : ∀ p ∉ Metric.closedBall p₀ R', F p = 0) :
      (∫ p : ℝ × ℝ, F p) = ∫ p in B, F p :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hF p fun hM => hp (hBR' hM)).symm
  rw [hOutZero _ (fun p hp => by
      have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hψSupp (tsupport_fderiv_subset ℝ h))
      rw [h0]; simp),
    hOutZero _ (fun p hp => by
      have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hψSupp (tsupport_fderiv_subset ℝ h))
      rw [h0]; simp)] at hWeak
  -- Pointwise bound a.e. on `B` (for `p.1 ≠ 0`):
  have hLamPos : 0 < Lam := hlam.trans_le hLam
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxGe1 : 1 ≤ max 1 Lam := le_max_left 1 Lam
  have hPtAE : ∀ᵐ p ∂(volume.restrict B),
      (min 1 lam / 2) * (η p) ^ 2 * ((g_t p) ^ 2 + (g_y p) ^ 2) ≤
        (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) -
        (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1)) +
        (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2 +
        (2 * (1 + lam⁻¹)) * ((f₁ p) ^ 2 + (f₂ p) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    have hpΩ := hBSubΩ hp
    rw [hψDeriv p hpΩ hp0 (1, 0), hψDeriv p hpΩ hp0 (0, 1), ← hgtEq p hpΩ hp0, ← hgyEq p hpΩ hp0]
    have haLo := haGe p hpΩ hp0
    have haHi := haLe p hpΩ hp0
    have haPos : 0 < a p := hlam.trans_le haLo
    have hηB := cubicCutoff2D_bounds p₀ hr hrR' p
    have hηSqLe : (η p) ^ 2 ≤ 1 := by nlinarith only [hηB.1, hηB.2]
    have hMin1 : min 1 lam ≤ 1 := min_le_left 1 lam
    have hMinA : min 1 lam ≤ a p := (min_le_right 1 lam).trans haLo
    have hMax1 : 1 ≤ max 1 Lam := le_max_left 1 Lam
    have hMaxA : a p ≤ max 1 Lam := haHi.trans (le_max_right 1 Lam)
    -- Young inequalities:
    -- 1. `2 η g_t η_t (w-c) ≥ -(1/4) η² g_t² - 4 η_t² (w-c)²`
    -- 2. `2 a η g_y η_y (w-c) ≥ -(1/4) a η² g_y² - 4 a η_y² (w-c)²`
    -- 3. `-f₁ η² g_t ≥ -(1/4) η² g_t² - η² f₁²`
    -- 4. `-f₂ η² g_y ≥ -(1/4) a η² g_y² - a⁻¹ η² f₂²`
    -- 5. `-2 f₁ η η_t (w-c) ≥ -f₁² - η_t² (w-c)²`
    -- 6. `-2 f₂ η η_y (w-c) ≥ -f₂² - η_y² (w-c)²`
    have hY1 : -(1 / 4 : ℝ) * (η p) ^ 2 * (g_t p) ^ 2 - 4 * (fderiv ℝ η p (1, 0)) ^ 2 * (w p - c) ^ 2 ≤
        2 * η p * fderiv ℝ η p (1, 0) * (w p - c) * g_t p := by
      nlinarith only [sq_nonneg ((1 / 2 : ℝ) * η p * g_t p + 2 * fderiv ℝ η p (1, 0) * (w p - c))]
    have hY2 : -(1 / 4 : ℝ) * a p * (η p) ^ 2 * (g_y p) ^ 2 - 4 * a p * (fderiv ℝ η p (0, 1)) ^ 2 * (w p - c) ^ 2 ≤
        2 * a p * η p * fderiv ℝ η p (0, 1) * (w p - c) * g_y p := by
      have hSq := mul_nonneg haPos.le (sq_nonneg ((1 / 2 : ℝ) * η p * g_y p + 2 * fderiv ℝ η p (0, 1) * (w p - c)))
      nlinarith only [hSq]
    have hY3 : -(1 / 4 : ℝ) * (η p) ^ 2 * (g_t p) ^ 2 - (f₁ p) ^ 2 ≤ -((η p) ^ 2 * g_t p * f₁ p) := by
      have hSq := sq_nonneg ((1 / 2 : ℝ) * η p * g_t p - η p * f₁ p)
      nlinarith only [hSq, hηSqLe, sq_nonneg (f₁ p)]
    have hY4 : -(1 / 4 : ℝ) * a p * (η p) ^ 2 * (g_y p) ^ 2 - lam⁻¹ * (f₂ p) ^ 2 ≤ -((η p) ^ 2 * g_y p * f₂ p) := by
      have hSq := mul_nonneg (inv_pos.mpr haPos).le (sq_nonneg ((1 / 2 : ℝ) * a p * η p * g_y p - η p * f₂ p))
      have hCancel : (a p)⁻¹ * a p = 1 := inv_mul_cancel₀ haPos.ne'
      have hInvLe : (a p)⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam haLo
      have hExpand : (a p)⁻¹ * ((1 / 2 : ℝ) * a p * η p * g_y p - η p * f₂ p) ^ 2 =
          (1 / 4 : ℝ) * a p * (η p) ^ 2 * (g_y p) ^ 2 - (η p) ^ 2 * g_y p * f₂ p + (a p)⁻¹ * (η p) ^ 2 * (f₂ p) ^ 2 := by
        field_simp [haPos.ne']; ring
      rw [hExpand] at hSq
      have hF2 : (a p)⁻¹ * (η p) ^ 2 * (f₂ p) ^ 2 ≤ lam⁻¹ * (f₂ p) ^ 2 := by
        have h1 : (a p)⁻¹ * (η p) ^ 2 ≤ lam⁻¹ * 1 := mul_le_mul hInvLe hηSqLe (sq_nonneg _) (inv_pos.mpr hlam).le
        nlinarith only [h1, sq_nonneg (f₂ p)]
      linarith only [hSq, hF2]
    have hY5 : -(f₁ p) ^ 2 - (fderiv ℝ η p (1, 0)) ^ 2 * (w p - c) ^ 2 ≤
        -(2 * η p * fderiv ℝ η p (1, 0) * (w p - c) * f₁ p) := by
      have hSq := sq_nonneg (f₁ p - η p * fderiv ℝ η p (1, 0) * (w p - c))
      nlinarith only [hSq, hηSqLe, sq_nonneg (fderiv ℝ η p (1, 0) * (w p - c))]
    have hY6 : -(f₂ p) ^ 2 - (fderiv ℝ η p (0, 1)) ^ 2 * (w p - c) ^ 2 ≤
        -(2 * η p * fderiv ℝ η p (0, 1) * (w p - c) * f₂ p) := by
      have hSq := sq_nonneg (f₂ p - η p * fderiv ℝ η p (0, 1) * (w p - c))
      nlinarith only [hSq, hηSqLe, sq_nonneg (fderiv ℝ η p (0, 1) * (w p - c))]
    have hLHS : (min 1 lam / 2) * (η p) ^ 2 * ((g_t p) ^ 2 + (g_y p) ^ 2) ≤
        (1 / 2 : ℝ) * (η p) ^ 2 * (g_t p) ^ 2 + (1 / 2 : ℝ) * a p * (η p) ^ 2 * (g_y p) ^ 2 := by
      nlinarith only [hMin1, hMinA, sq_nonneg (η p * g_t p), sq_nonneg (η p * g_y p)]
    have hGradT : 5 * (fderiv ℝ η p (1, 0)) ^ 2 * (w p - c) ^ 2 + (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2 * (w p - c) ^ 2 ≤
        (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2 := by
      nlinarith only [hMax1, hMaxA, sq_nonneg (fderiv ℝ η p (1, 0) * (w p - c)),
        sq_nonneg (fderiv ℝ η p (0, 1) * (w p - c))]
    have hFterm : 2 * (f₁ p) ^ 2 + (1 + lam⁻¹) * (f₂ p) ^ 2 ≤ 2 * (1 + lam⁻¹) * ((f₁ p) ^ 2 + (f₂ p) ^ 2) := by
      have hInvP : 0 < lam⁻¹ := inv_pos.mpr hlam
      nlinarith only [hInvP, sq_nonneg (f₁ p), sq_nonneg (f₂ p)]
    linarith only [hY1, hY2, hY3, hY4, hY5, hY6, hLHS, hGradT, hFterm]
  -- Integrate `hPtAE` over `B` and bound each term!
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
  have hEqB : B =ᵐ[volume] (B \ S0) := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero, by simp [diff_subset]⟩
  have hIntOfBdd {F : ℝ × ℝ → ℝ} (hM : AEStronglyMeasurable F (volume.restrict B)) {C : ℝ}
      (hB : ∀ᵐ p ∂(volume.restrict B), |F p| ≤ C) : IntegrableOn F B :=
    (MemLp.of_bound hM C (by filter_upwards [hB] with p hp; rw [Real.norm_eq_abs]; exact hp)).integrable one_le_two
  have hgtMeas : AEStronglyMeasurable g_t (volume.restrict B) :=
    (hPDE.gt_memLp (Metric.closedBall p₀ R) (isCompact_closedBall p₀ R) hBallSub).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have hgyMeas : AEStronglyMeasurable g_y (volume.restrict B) :=
    (hPDE.gy_memLp (Metric.closedBall p₀ R) (isCompact_closedBall p₀ R) hBallSub).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have hMeasOfContS0 {F : ℝ × ℝ → ℝ} (hFC : ContinuousOn F (Ω \ S0)) :
      AEStronglyMeasurable F (volume.restrict B) := by
    rw [Measure.restrict_congr_set hEqB]
    exact (hFC.mono (show B \ S0 ⊆ Ω \ S0 from fun p hp => ⟨hBSubΩ hp.1, hp.2⟩)).aestronglyMeasurable
      (measurableSet_ball.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
  have haMeas := hMeasOfContS0 haCont
  have hf₁Meas := hMeasOfContS0 hf₁Cont
  have hf₂Meas := hMeasOfContS0 hf₂Cont
  have hψtMeas : AEStronglyMeasurable (fun p => fderiv ℝ ψ p (1, 0)) (volume.restrict B) :=
    hMeasOfContS0 ((hψCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))
  have hψyMeas : AEStronglyMeasurable (fun p => fderiv ℝ ψ p (0, 1)) (volume.restrict B) :=
    hMeasOfContS0 ((hψCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))
  have hIntG2 : IntegrableOn (fun p => (g_t p) ^ 2 + (g_y p) ^ 2) B := by
    refine hIntOfBdd ((hgtMeas.pow 2).add (hgyMeas.pow 2)) (C := 2 * M_w ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    have h1 := (hwGradBd p (hBSubΩ hp) hp0).1
    have h2 := (hwGradBd p (hBSubΩ hp) hp0).2
    rw [← hgtEq p (hBSubΩ hp) hp0] at h1; rw [← hgyEq p (hBSubΩ hp) hp0] at h2
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hs1 : (g_t p) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (g_y p) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith only [hs1, hs2]
  have hIntLHS : IntegrableOn (fun p => (min 1 lam / 2) * (η p) ^ 2 * ((g_t p) ^ 2 + (g_y p) ^ 2)) B := by
    refine hIntOfBdd ((continuous_const.mul (hηCD1.continuous.pow 2)).aestronglyMeasurable.mul ((hgtMeas.pow 2).add (hgyMeas.pow 2))) (C := (min 1 lam / 2) * (2 * M_w ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    have h1 := (hwGradBd p (hBSubΩ hp) hp0).1; have h2 := (hwGradBd p (hBSubΩ hp) hp0).2
    rw [← hgtEq p (hBSubΩ hp) hp0] at h1; rw [← hgyEq p (hBSubΩ hp) hp0] at h2
    have hηB := cubicCutoff2D_bounds p₀ hr hrR' p
    rw [abs_of_nonneg (by positivity)]
    have hSq : (η p) ^ 2 ≤ 1 := by nlinarith only [hηB.1, hηB.2]
    have hG2 : (g_t p) ^ 2 + (g_y p) ^ 2 ≤ 2 * M_w ^ 2 := by
      have hs1 : (g_t p) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs2 : (g_y p) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith only [hs1, hs2]
    have h1' : (min 1 lam / 2) * (η p) ^ 2 ≤ min 1 lam / 2 := by nlinarith only [hMinPos, hSq]
    exact mul_le_mul h1' hG2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  have hIntP1 : IntegrableOn (fun p => g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) B := by
    refine hIntOfBdd ((hgtMeas.mul hψtMeas).add ((haMeas.mul hgyMeas).mul hψyMeas)) (C := (1 + Lam) * M_w * M_ψ) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    have h1 := (hwGradBd p (hBSubΩ hp) hp0).1; have h2 := (hwGradBd p (hBSubΩ hp) hp0).2
    rw [← hgtEq p (hBSubΩ hp) hp0] at h1; rw [← hgyEq p (hBSubΩ hp) hp0] at h2
    have hT := abs_add_le (g_t p * fderiv ℝ ψ p (1, 0)) (a p * g_y p * fderiv ℝ ψ p (0, 1))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hlam.trans_le (haGe p (hBSubΩ hp) hp0))] at hT
    have hA := mul_le_mul h1 (hψGradBd p (hBSubΩ hp) hp0).1 (abs_nonneg _) hMw
    have hB1 := mul_le_mul (haLe p (hBSubΩ hp) hp0) h2 (abs_nonneg _) hLamPos.le
    have hB2 := mul_le_mul hB1 (hψGradBd p (hBSubΩ hp) hp0).2 (abs_nonneg _) (by positivity)
    linarith only [hT, hA, hB2]
  have hIntP2 : IntegrableOn (fun p => f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1)) B := by
    refine hIntOfBdd ((hf₁Meas.mul hψtMeas).add (hf₂Meas.mul hψyMeas)) (C := 2 * M_f * M_ψ) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    have hT := abs_add_le (f₁ p * fderiv ℝ ψ p (1, 0)) (f₂ p * fderiv ℝ ψ p (0, 1))
    rw [abs_mul, abs_mul] at hT
    have hA := mul_le_mul (hf₁Bd p (hBSubΩ hp) hp0) (hψGradBd p (hBSubΩ hp) hp0).1 (abs_nonneg _) hMf
    have hB := mul_le_mul (hf₂Bd p (hBSubΩ hp) hp0) (hψGradBd p (hBSubΩ hp) hp0).2 (abs_nonneg _) hMf
    linarith only [hT, hA, hB]
  have hηGradC : Continuous (fun p => (fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) :=
    (((hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).add
      (((hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2)
  have hIntAnn : IntegrableOn (fun p => ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) B :=
    ((hηGradC.continuousOn.mul (((hwCont.mono hBallSub).sub continuousOn_const).pow 2)).integrableOn_compact
      (isCompact_closedBall p₀ R)).mono_set Metric.ball_subset_closedBall
  have hIntW2 : IntegrableOn (fun p => (w p - c) ^ 2) B :=
    ((((hwCont.mono hBallSub).sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall p₀ R)).mono_set Metric.ball_subset_closedBall
  have hIntF2 : IntegrableOn (fun p => (f₁ p) ^ 2 + (f₂ p) ^ 2) B := by
    refine hIntOfBdd ((hf₁Meas.pow 2).add (hf₂Meas.pow 2)) (C := 2 * M_f ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 : (f₁ p) ^ 2 ≤ M_f ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf₁Bd p (hBSubΩ hp) hp0) 2
    have h2 : (f₂ p) ^ 2 ≤ M_f ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf₂Bd p (hBSubΩ hp) hp0) 2
    linarith only [h1, h2]
  have hIntRHS : IntegrableOn (fun p =>
      (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) -
      (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1)) +
      (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2 +
      (2 * (1 + lam⁻¹)) * ((f₁ p) ^ 2 + (f₂ p) ^ 2)) B := by
    have hA : IntegrableOn (fun p => (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) B := by
      have hEq : (fun p => (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) =
          fun p => (10 * max 1 Lam) * (((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) :=
        funext fun _ => by ring
      rw [hEq]; exact hIntAnn.const_mul _
    exact ((hIntP1.sub hIntP2).add hA).add (hIntF2.const_mul _)
  have hMono := integral_mono_ae hIntLHS hIntRHS hPtAE
  have hAInt : IntegrableOn (fun p => (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) B := by
    have hEq : (fun p => (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) =
        fun p => (10 * max 1 Lam) * (((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) :=
      funext fun _ => by ring
    rw [hEq]; exact hIntAnn.const_mul _
  have hSub12 : IntegrableOn (fun p =>
      (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) -
      (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1))) B := hIntP1.sub hIntP2
  have hAdd12A : IntegrableOn (fun p =>
      (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1)) -
      (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1)) +
      (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) B :=
    hSub12.add hAInt
  have hMulF2 : IntegrableOn (fun p => (2 * (1 + lam⁻¹)) * ((f₁ p) ^ 2 + (f₂ p) ^ 2)) B :=
    hIntF2.const_mul _
  rw [integral_add hAdd12A hMulF2, integral_add hSub12 hAInt, integral_sub hIntP1 hIntP2,
    hWeak, sub_self, zero_add, integral_const_mul] at hMono
  -- Lower bound LHS by `(min 1 lam / 2) * ∫_{ball p₀ r} (g_t² + g_y²)`:
  have hLower : (min 1 lam / 2) * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤
      ∫ p in B, (min 1 lam / 2) * (η p) ^ 2 * ((g_t p) ^ 2 + (g_y p) ^ 2) := by
    rw [← integral_const_mul]
    have hSub : Metric.ball p₀ r ⊆ B := Metric.ball_subset_ball hrR.le
    have hEqOn : Set.EqOn (fun p => (min 1 lam / 2) * ((g_t p) ^ 2 + (g_y p) ^ 2))
        (fun p => (min 1 lam / 2) * (η p) ^ 2 * ((g_t p) ^ 2 + (g_y p) ^ 2)) (Metric.ball p₀ r) := fun p hp => by
      dsimp only [η]
      rw [cubicCutoff2D_eq_one p₀ (Metric.ball_subset_closedBall hp), one_pow, mul_one]
    rw [setIntegral_congr_fun measurableSet_ball hEqOn]
    exact setIntegral_mono_set hIntLHS (Eventually.of_forall fun p => by positivity) (Eventually.of_forall fun _ hp => hSub hp)
  -- Upper bound gradient cutoff term on `B \ ball p₀ r`:
  have hAnnBound : (∫ p in B, (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) ≤
      (180 * max 1 Lam) / (R - r) ^ 2 * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2) := by
    have hEqZero : (∫ p in B, (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) =
        ∫ p in B \ Metric.ball p₀ r, (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2 := by
      rw [← integral_add_compl measurableSet_ball hAInt]
      have hZero : (∫ p in B ∩ Metric.ball p₀ r, (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) * (w p - c) ^ 2) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
        have h0 := (cubicCutoff2D_fderiv_bounds p₀ hr hrR' p).2.2 hp.2
        rw [h0]; simp
      rw [Measure.restrict_restrict measurableSet_ball, Set.inter_comm, hZero, zero_add]
      rw [Measure.restrict_restrict measurableSet_ball.compl, Set.diff_eq, Set.inter_comm]
    rw [hEqZero, ← integral_const_mul]
    refine setIntegral_mono_on (hAInt.mono_set diff_subset) ((hIntW2.mono_set diff_subset).const_mul _)
      (measurableSet_ball.diff measurableSet_ball) fun p _ => ?_
    have hD1 := (cubicCutoff2D_fderiv_bounds p₀ hr hrR' p).1
    have hD2 := (cubicCutoff2D_fderiv_bounds p₀ hr hrR' p).2.1
    have hR'Diff : R' - r = (R - r) / 2 := by dsimp only [R']; ring
    have hSq : (fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2 ≤ 18 / (R - r) ^ 2 := by
      have h1 : (fderiv ℝ η p (1, 0)) ^ 2 ≤ (3 / (R - r)) ^ 2 := by
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [hR'Diff] at hD1; convert hD1 using 1; field_simp [(sub_pos.mpr hrR).ne']
      have h2 : (fderiv ℝ η p (0, 1)) ^ 2 ≤ (3 / (R - r)) ^ 2 := by
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [hR'Diff] at hD2; convert hD2 using 1; field_simp [(sub_pos.mpr hrR).ne']
      have hEq18 : (3 / (R - r)) ^ 2 + (3 / (R - r)) ^ 2 = 18 / (R - r) ^ 2 := by rw [div_pow]; ring
      linarith only [h1, h2, hEq18]
    have hMul : (10 * max 1 Lam) * ((fderiv ℝ η p (1, 0)) ^ 2 + (fderiv ℝ η p (0, 1)) ^ 2) ≤
        (180 * max 1 Lam) / (R - r) ^ 2 := by
      have hM1 := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 10 * max 1 Lam)
      exact hM1.trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hMul (sq_nonneg _)
  have hCombined : (min 1 lam / 2) * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤
      (180 * max 1 Lam) / (R - r) ^ 2 * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2) +
      (2 * (1 + lam⁻¹)) * (∫ p in B, ((f₁ p) ^ 2 + (f₂ p) ^ 2)) := by
    linarith only [hLower, hMono, hAnnBound]
  have hDiv := mul_le_mul_of_nonneg_left hCombined (by positivity : 0 ≤ 2 / min 1 lam)
  have hL : (2 / min 1 lam) * ((min 1 lam / 2) * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2))) =
      ∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2) := by
    field_simp [hMinPos.ne']
  have hR : (2 / min 1 lam) * ((180 * max 1 Lam) / (R - r) ^ 2 * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2) +
      (2 * (1 + lam⁻¹)) * (∫ p in B, ((f₁ p) ^ 2 + (f₂ p) ^ 2))) =
      (360 * max 1 Lam / min 1 lam) / (R - r) ^ 2 * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2) +
      (4 * (1 + lam⁻¹) / min 1 lam) * (∫ p in B, ((f₁ p) ^ 2 + (f₂ p) ^ 2)) := by
    field_simp [hMinPos.ne']; ring
  linarith only [hDiv, hL, hR]

set_option maxHeartbeats 800000 in
/-- **Split-Plane 2D Rectangle Poincaré Inequality**:
for any function `w` continuous on `Ω ⊇ [a₁, a₂] × [b₁, b₂]`, `C¹` on `Ω \ {t = 0}` with bounded
gradient `|∇w| ≤ M_w` and `g_t = w_t, g_y = w_y` on `Ω \ {t = 0}`:
`∫_R (w - avg)² ≤ (a₂ - a₁)² ∫_R g_t² + (b₂ - b₁)² ∫_R g_y²`! -/
theorem splitPlane_rect_poincare_2d {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a₁ a₂ b₁ b₂ M_w : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) (hMw : 0 ≤ M_w)
    (hClosSub : Icc a₁ a₂ ×ˢ Icc b₁ b₂ ⊆ Ω)
    {w g_t g_y : ℝ × ℝ → ℝ}
    (hwCont : ContinuousOn w Ω)
    (hwCD1 : ContDiffOn ℝ 1 w (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hwGradBd : ∀ p ∈ Ω, p.1 ≠ 0 → |fderiv ℝ w p (1, 0)| ≤ M_w ∧ |fderiv ℝ w p (0, 1)| ≤ M_w)
    (hgtEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_t p = fderiv ℝ w p (1, 0))
    (hgyEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_y p = fderiv ℝ w p (0, 1)) :
    let R : Set (ℝ × ℝ) := Ioo a₁ a₂ ×ˢ Ioo b₁ b₂
    let avg : ℝ := (volume.real R)⁻¹ * ∫ p in R, w p
    (∫ p in R, (w p - avg) ^ 2) ≤
      max ((a₂ - a₁) ^ 2) ((b₂ - b₁) ^ 2) * (∫ p in R, ((g_t p) ^ 2 + (g_y p) ^ 2)) := by
  intro R avg
  let S0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0}
  have hS0Open : IsOpen (Ω \ S0) := hΩ.sdiff (isClosed_eq continuous_fst continuous_const)
  have hRSub : R ⊆ Icc a₁ a₂ ×ˢ Icc b₁ b₂ := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hRSubΩ : R ⊆ Ω := hRSub.trans hClosSub
  have hRMeas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hRVol : volume.real R = (a₂ - a₁) * (b₂ - b₁) := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr ha).le, ENNReal.toReal_ofReal (sub_pos.mpr hb).le]
  have hVolPos : 0 < volume.real R := by rw [hRVol]; exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hRFin : volume R ≠ ⊤ := ((measure_mono hRSub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  haveI : IsFiniteMeasure (volume.restrict R) := ⟨by rw [Measure.restrict_apply_univ]; exact hRFin.lt_top⟩
  have hwtCont : ContinuousOn (fun p => fderiv ℝ w p (1, 0)) (Ω \ S0) :=
    (hwCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hwyCont : ContinuousOn (fun p => fderiv ℝ w p (0, 1)) (Ω \ S0) :=
    (hwCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have hIntW : IntegrableOn w R := ((hwCont.mono hClosSub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hRSub
  have hIntW2 : IntegrableOn (fun p => (w p) ^ 2) R :=
    (((hwCont.mono hClosSub).pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hRSub
  have hEqR : R =ᵐ[volume] (R \ S0) := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero, by simp [diff_subset]⟩
  have hIntWt2 : IntegrableOn (fun p => (fderiv ℝ w p (1, 0)) ^ 2) R := by
    have hMeas : AEStronglyMeasurable (fun p => (fderiv ℝ w p (1, 0)) ^ 2) (volume.restrict R) := by
      rw [Measure.restrict_congr_set hEqR]
      exact ((hwtCont.mono (show R \ S0 ⊆ Ω \ S0 from fun p hp => ⟨hRSubΩ hp.1, hp.2⟩)).pow 2).aestronglyMeasurable
        (hRMeas.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
    refine (MemLp.of_bound hMeas (M_w ^ 2) ?_).integrable one_le_two
    filter_upwards [ae_restrict_mem hRMeas, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hwGradBd p (hRSubΩ hp) hp0).1 2
  have hIntWy2 : IntegrableOn (fun p => (fderiv ℝ w p (0, 1)) ^ 2) R := by
    have hMeas : AEStronglyMeasurable (fun p => (fderiv ℝ w p (0, 1)) ^ 2) (volume.restrict R) := by
      rw [Measure.restrict_congr_set hEqR]
      exact ((hwyCont.mono (show R \ S0 ⊆ Ω \ S0 from fun p hp => ⟨hRSubΩ hp.1, hp.2⟩)).pow 2).aestronglyMeasurable
        (hRMeas.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
    refine (MemLp.of_bound hMeas (M_w ^ 2) ?_).integrable one_le_two
    filter_upwards [ae_restrict_mem hRMeas, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hwGradBd p (hRSubΩ hp) hp0).2 2
  -- Replace `g_t² + g_y²` by `w_t² + w_y²` using a.e. equality:
  have hEqG : (∫ p in R, ((g_t p) ^ 2 + (g_y p) ^ 2)) =
      (∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2) + (∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2) := by
    rw [← integral_add hIntWt2 hIntWy2]
    refine setIntegral_congr_ae hRMeas ?_
    filter_upwards [ae_fst_ne_zero] with p hp0 hp
    rw [hgtEq p (hRSubΩ hp) hp0, hgyEq p (hRSubΩ hp) hp0]
  rw [hEqG]
  -- 1D Cauchy–Schwarz for bounded piecewise-continuous `g` on `Ioo c₁ c₂`:
  have hCS1D {c₁ c₂ u v : ℝ} (hc : c₁ < c₂) (hu : u ∈ Ioo c₁ c₂) (hv : v ∈ Ioo c₁ c₂)
      {g : ℝ → ℝ} (hgC : ContinuousOn g (Ioo c₁ c₂ \ ({0} : Set ℝ)))
      (hgBd : ∀ s ∈ Ioo c₁ c₂, s ≠ 0 → |g s| ≤ M_w) :
      (∫ s in u..v, g s) ^ 2 ≤ (c₂ - c₁) * ∫ s in Ioo c₁ c₂, (g s) ^ 2 := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo c₁ c₂)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hEqI : (Ioo c₁ c₂ : Set ℝ) =ᵐ[volume] (Ioo c₁ c₂ \ ({0} : Set ℝ)) := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun s hs => by by_contra h0; exact hs.2 ⟨hs.1, h0⟩) Real.volume_singleton,
        by simp [diff_subset]⟩
    have hgMeas : AEStronglyMeasurable g (volume.restrict (Ioo c₁ c₂)) := by
      rw [Measure.restrict_congr_set hEqI]
      exact hgC.aestronglyMeasurable (measurableSet_Ioo.diff (measurableSet_singleton 0))
    have hNe0 : ∀ᵐ s ∂(volume.restrict (Ioo c₁ c₂)), s ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with s hs _; exact hs
    have hIabs : IntegrableOn (fun s => |g s|) (Ioo c₁ c₂) :=
      (MemLp.of_bound (continuous_abs.comp_aestronglyMeasurable hgMeas) M_w (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hNe0] with s hs hs0
        rw [Real.norm_eq_abs, abs_abs]; exact hgBd s hs hs0)).integrable one_le_two
    have hI2 : IntegrableOn (fun s => (g s) ^ 2) (Ioo c₁ c₂) :=
      (MemLp.of_bound ((continuous_pow 2).comp_aestronglyMeasurable hgMeas) (M_w ^ 2) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hNe0] with s hs hs0
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgBd s hs hs0) 2)).integrable one_le_two
    have hAbsLe : |∫ s in u..v, g s| ≤ ∫ s in Ioo c₁ c₂, |g s| := by
      have h1 : |∫ s in u..v, g s| ≤ ∫ s in min u v..max u v, |g s| := by
        rcases le_total u v with huv | hvu
        · rw [min_eq_left huv, max_eq_right huv]; exact intervalIntegral.abs_integral_le_integral_abs huv
        · rw [min_eq_right hvu, max_eq_left hvu, intervalIntegral.integral_symm, abs_neg]
          exact intervalIntegral.abs_integral_le_integral_abs hvu
      rw [intervalIntegral.integral_of_le min_le_max] at h1
      have hSub : Ioc (min u v) (max u v) ⊆ Ioo c₁ c₂ := fun s hs =>
        ⟨lt_of_lt_of_le (lt_min hu.1 hv.1) hs.1.le |> fun _ => (lt_min hu.1 hv.1).trans hs.1,
         hs.2.trans_lt (max_lt hu.2 hv.2)⟩
      exact h1.trans (setIntegral_mono_set hIabs (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hSub h))
    have hDisc (t : ℝ) : 0 ≤ (c₂ - c₁) * t ^ 2 - 2 * t * (∫ s in Ioo c₁ c₂, |g s|) + (∫ s in Ioo c₁ c₂, (g s) ^ 2) := by
      have hNN : 0 ≤ ∫ s in Ioo c₁ c₂, (t - |g s|) ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
      have hEq : (fun s => (t - |g s|) ^ 2) = fun s => (t ^ 2 - (2 * t) * |g s|) + (g s) ^ 2 :=
        funext fun s => by rw [sub_sq, sq_abs]
      have hIt2 : IntegrableOn (fun _ : ℝ => t ^ 2) (Ioo c₁ c₂) :=
        integrableOn_const (C := t ^ 2) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      have hI2t : IntegrableOn (fun s => (2 * t) * |g s|) (Ioo c₁ c₂) := hIabs.const_mul (2 * t)
      have hIsub : IntegrableOn (fun s => t ^ 2 - (2 * t) * |g s|) (Ioo c₁ c₂) := hIt2.sub hI2t
      rw [hEq, integral_add hIsub hI2, integral_sub hIt2 hI2t,
        integral_const_mul, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hc).le] at hNN
      linarith only [hNN]
    have hSqAbs : (∫ s in Ioo c₁ c₂, |g s|) ^ 2 ≤ (c₂ - c₁) * ∫ s in Ioo c₁ c₂, (g s) ^ 2 := by
      have hD := hDisc ((∫ s in Ioo c₁ c₂, |g s|) / (c₂ - c₁))
      have hcP : 0 < c₂ - c₁ := sub_pos.mpr hc
      have hMul := mul_nonneg hD hcP.le
      have hSimp : ((c₂ - c₁) * ((∫ s in Ioo c₁ c₂, |g s|) / (c₂ - c₁)) ^ 2 -
          2 * ((∫ s in Ioo c₁ c₂, |g s|) / (c₂ - c₁)) * (∫ s in Ioo c₁ c₂, |g s|) +
          (∫ s in Ioo c₁ c₂, (g s) ^ 2)) * (c₂ - c₁) =
          (c₂ - c₁) * (∫ s in Ioo c₁ c₂, (g s) ^ 2) - (∫ s in Ioo c₁ c₂, |g s|) ^ 2 := by
        field_simp [hcP.ne']; ring
      rw [hSimp] at hMul; linarith only [hMul]
    calc (∫ s in u..v, g s) ^ 2 = |∫ s in u..v, g s| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in Ioo c₁ c₂, |g s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
      _ ≤ (c₂ - c₁) * ∫ s in Ioo c₁ c₂, (g s) ^ 2 := hSqAbs
  -- Pairwise estimate for `p ∈ R`, `q ∈ R` with `q.1 ≠ 0`!
  have hPair (p q : ℝ × ℝ) (hp : p ∈ R) (hq : q ∈ R) (hq0 : q.1 ≠ 0) :
      (w p - w q) ^ 2 ≤
        2 * (a₂ - a₁) * (∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) +
        2 * (b₂ - b₁) * (∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) := by
    have hFTCx : w (p.1, p.2) - w (q.1, p.2) = ∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0) := by
      rcases le_total q.1 p.1 with hqp | hpq
      · symm
        refine integral_eq_sub_of_split_zero hqp hMw
          (hwCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs =>
            hClosSub ⟨⟨hq.1.1.le.trans hs.1, hs.2.trans hp.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩)
          (hwtCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs =>
            ⟨hClosSub ⟨⟨hq.1.1.le.trans hs.1.1.le, hs.1.2.le.trans hp.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩, hs.2⟩)
          (fun s hs hs0 => by
            have hMem : (s, p.2) ∈ Ω \ S0 :=
              ⟨hClosSub ⟨⟨hq.1.1.le.trans hs.1.le, hs.2.le.trans hp.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩, hs0⟩
            exact (((hwCD1.contDiffAt (hS0Open.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt s
              ((hasDerivAt_id s).prodMk (hasDerivAt_const s p.2)))
          (fun s hs hs0 => (hwGradBd (s, p.2)
            (hClosSub ⟨⟨hq.1.1.le.trans hs.1.le, hs.2.le.trans hp.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩) hs0).1)
      · rw [intervalIntegral.integral_symm]
        have hRev := integral_eq_sub_of_split_zero hpq hMw
          (hwCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs =>
            hClosSub ⟨⟨hp.1.1.le.trans hs.1, hs.2.trans hq.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩)
          (hwtCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs =>
            ⟨hClosSub ⟨⟨hp.1.1.le.trans hs.1.1.le, hs.1.2.le.trans hq.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩, hs.2⟩)
          (fun s hs hs0 => by
            have hMem : (s, p.2) ∈ Ω \ S0 :=
              ⟨hClosSub ⟨⟨hp.1.1.le.trans hs.1.le, hs.2.le.trans hq.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩, hs0⟩
            exact (((hwCD1.contDiffAt (hS0Open.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt s
              ((hasDerivAt_id s).prodMk (hasDerivAt_const s p.2)))
          (fun s hs hs0 => (hwGradBd (s, p.2)
            (hClosSub ⟨⟨hp.1.1.le.trans hs.1.le, hs.2.le.trans hq.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩) hs0).1)
        dsimp only [Function.comp_apply, id_eq] at hRev
        linarith only [hRev]
    have hFTCy : w (q.1, p.2) - w (q.1, q.2) = ∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1) := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => w (q.1, s)) (f' := fun s => fderiv ℝ w (q.1, s) (0, 1)) (fun s hs => ?_) ?_
      · have hsIcc : s ∈ Icc b₁ b₂ := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hq.2.1.le.trans h1, h2.trans hp.2.2.le⟩
          · exact ⟨hp.2.1.le.trans h1, h2.trans hq.2.2.le⟩
        have hMem : (q.1, s) ∈ Ω \ S0 := ⟨hClosSub ⟨Ioo_subset_Icc_self hq.1, hsIcc⟩, hq0⟩
        exact (((hwCD1.contDiffAt (hS0Open.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_const s q.1).prodMk (hasDerivAt_id s))
      · exact (hwyCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => by
          rw [Set.mem_uIcc] at hs
          refine ⟨hClosSub ⟨Ioo_subset_Icc_self hq.1, ?_⟩, hq0⟩
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hq.2.1.le.trans h1, h2.trans hp.2.2.le⟩
          · exact ⟨hp.2.1.le.trans h1, h2.trans hq.2.2.le⟩).intervalIntegrable
    have hX := hCS1D ha hq.1 hp.1
      (hwtCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs =>
        ⟨hClosSub ⟨Ioo_subset_Icc_self hs.1, Ioo_subset_Icc_self hp.2⟩, hs.2⟩)
      (fun s hs hs0 => (hwGradBd (s, p.2) (hClosSub ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hp.2⟩) hs0).1)
    have hY := hCS1D hb hq.2 hp.2
      (hwyCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs =>
        ⟨hClosSub ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hs.1⟩, hq0⟩)
      (fun s hs _ => (hwGradBd (q.1, s) (hClosSub ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hs⟩) hq0).2)
    have hSp : w p - w q = (w (p.1, p.2) - w (q.1, p.2)) + (w (q.1, p.2) - w (q.1, q.2)) := by
      rw [Prod.mk.eta, Prod.mk.eta]; ring
    rw [hSp, hFTCx, hFTCy]
    have hSq := sq_nonneg ((∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0)) - (∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1)))
    have hX2 : 2 * (∫ s in q.1..p.1, fderiv ℝ w (s, p.2) (1, 0)) ^ 2 ≤
        2 * (a₂ - a₁) * (∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hX zero_le_two
    have hY2 : 2 * (∫ s in q.2..p.2, fderiv ℝ w (q.1, s) (0, 1)) ^ 2 ≤
        2 * (b₂ - b₁) * (∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY zero_le_two
    nlinarith only [hSq, hX2, hY2]
  -- Integrate `hPair p q` over `q ∈ R`, then `p ∈ R`!
  have hVarId : (∫ p in R, ∫ q in R, (w p - w q) ^ 2) = 2 * volume.real R * (∫ p in R, (w p - avg) ^ 2) := by
    have hIn (p : ℝ × ℝ) : (∫ q in R, (w p - w q) ^ 2) =
        volume.real R * (w p) ^ 2 - 2 * w p * (∫ q in R, w q) + (∫ q in R, (w q) ^ 2) := by
      have hEq : (fun q => (w p - w q) ^ 2) = fun q => ((w p) ^ 2 - (2 * w p) * w q) + (w q) ^ 2 := funext fun q => by ring
      have hIc : IntegrableOn (fun _ : ℝ × ℝ => (w p) ^ 2) R := integrableOn_const (C := (w p) ^ 2) (hs := hRFin)
      have hIw : IntegrableOn (fun q => (2 * w p) * w q) R := hIntW.const_mul (2 * w p)
      have hIs : IntegrableOn (fun q => (w p) ^ 2 - (2 * w p) * w q) R := hIc.sub hIw
      rw [hEq, integral_add hIs hIntW2, integral_sub hIc hIw,
        setIntegral_const, smul_eq_mul, integral_const_mul]
    simp_rw [hIn]
    have hIc2 : IntegrableOn (fun _ : ℝ × ℝ => ∫ q in R, (w q) ^ 2) R := integrableOn_const (hs := hRFin)
    have hEqAll : (fun p => volume.real R * (w p) ^ 2 - 2 * w p * (∫ q in R, w q) + (∫ q in R, (w q) ^ 2)) =
        fun p => (volume.real R * (w p) ^ 2 - (2 * ∫ q in R, w q) * w p) + (∫ q in R, (w q) ^ 2) :=
      funext fun p => by ring
    have hA1 : IntegrableOn (fun p => volume.real R * (w p) ^ 2) R := hIntW2.const_mul (volume.real R)
    have hA2 : IntegrableOn (fun p => (2 * ∫ q in R, w q) * w p) R := hIntW.const_mul (2 * ∫ q in R, w q)
    have hA12 : IntegrableOn (fun p => volume.real R * (w p) ^ 2 - (2 * ∫ q in R, w q) * w p) R := hA1.sub hA2
    rw [hEqAll, integral_add hA12 hIc2, integral_sub hA1 hA2, integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul]
    have hExp : (∫ p in R, (w p - avg) ^ 2) = (∫ p in R, (w p) ^ 2) - 2 * avg * (∫ p in R, w p) + volume.real R * avg ^ 2 := by
      have hE : (fun p => (w p - avg) ^ 2) = fun p => ((w p) ^ 2 - (2 * avg) * w p) + avg ^ 2 := funext fun p => by ring
      have hIa : IntegrableOn (fun _ : ℝ × ℝ => avg ^ 2) R := integrableOn_const (C := avg ^ 2) (hs := hRFin)
      have hIaw : IntegrableOn (fun p => (2 * avg) * w p) R := hIntW.const_mul (2 * avg)
      have hIas : IntegrableOn (fun p => (w p) ^ 2 - (2 * avg) * w p) R := hIntW2.sub hIaw
      rw [hE, integral_add hIas hIa, integral_sub hIntW2 hIaw,
        integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [hExp]; dsimp only [avg]; field_simp [hVolPos.ne']; ring
  -- Fubini computations for RHS:
  have hFubProdT : (∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2) =
      ∫ y in Ioo b₁ b₂, ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, y) (1, 0)) ^ 2 := by
    dsimp only [R] at hIntWt2 ⊢; unfold IntegrableOn at hIntWt2
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hIntWt2 ⊢
    exact MeasureTheory.integral_prod_symm _ hIntWt2
  have hFubProdY : (∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2) =
      ∫ x in Ioo a₁ a₂, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (x, s) (0, 1)) ^ 2 := by
    dsimp only [R] at hIntWy2 ⊢; unfold IntegrableOn at hIntWy2
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hIntWy2 ⊢
    exact MeasureTheory.integral_prod _ hIntWy2
  have hIntInnerT : IntegrableOn (fun p : ℝ × ℝ => ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) R := by
    dsimp only [R] at hIntWt2 ⊢; unfold IntegrableOn at hIntWt2 ⊢
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hIntWt2 ⊢
    have hY := hIntWt2.integral_prod_right
    have hConst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo a₁ a₂)) :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    simpa [one_mul] using hConst.mul_prod hY
  have hIntInnerY : IntegrableOn (fun q : ℝ × ℝ => ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) R := by
    dsimp only [R] at hIntWy2 ⊢; unfold IntegrableOn at hIntWy2 ⊢
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hIntWy2 ⊢
    have hX := hIntWy2.integral_prod_left
    have hConst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo b₁ b₂)) :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    simpa [mul_one] using hX.mul_prod hConst
  have hRHS_p (p : ℝ × ℝ) (hp : p ∈ R) :
      (∫ q in R, (w p - w q) ^ 2) ≤
        volume.real R * (2 * (a₂ - a₁) * (∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2)) +
        2 * (b₂ - b₁) * (∫ q in R, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) := by
    have hIntL : IntegrableOn (fun q => (w p - w q) ^ 2) R :=
      (((continuousOn_const.sub (hwCont.mono hClosSub)).pow 2).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hRSub
    have hIntR1 : IntegrableOn (fun _ : ℝ × ℝ => 2 * (a₂ - a₁) * ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) R :=
      integrableOn_const (hs := hRFin)
    have hIntR2 : IntegrableOn (fun q : ℝ × ℝ => 2 * (b₂ - b₁) * ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) R :=
      hIntInnerY.const_mul _
    have hM := integral_mono_ae hIntL (hIntR1.add hIntR2) (by
      filter_upwards [ae_restrict_mem hRMeas, ae_restrict_of_ae ae_fst_ne_zero] with q hq hq0
      exact hPair p q hp hq hq0)
    dsimp only [Pi.add_apply] at hM
    rw [integral_add hIntR1 hIntR2, setIntegral_const, smul_eq_mul, integral_const_mul] at hM
    exact hM
  have hIntP_L : IntegrableOn (fun p => ∫ q in R, (w p - w q) ^ 2) R := by
    have hEq : (fun p => ∫ q in R, (w p - w q) ^ 2) =
        fun p => (volume.real R * (w p) ^ 2 - (2 * ∫ q in R, w q) * w p) + (∫ q in R, (w q) ^ 2) := funext fun p => by
      have hE : (fun q => (w p - w q) ^ 2) = fun q => ((w p) ^ 2 - (2 * w p) * w q) + (w q) ^ 2 := funext fun q => by ring
      have hIc : IntegrableOn (fun _ : ℝ × ℝ => (w p) ^ 2) R := integrableOn_const (C := (w p) ^ 2) (hs := hRFin)
      have hIw : IntegrableOn (fun q => (2 * w p) * w q) R := hIntW.const_mul (2 * w p)
      have hIs : IntegrableOn (fun q => (w p) ^ 2 - (2 * w p) * w q) R := hIc.sub hIw
      rw [hE, integral_add hIs hIntW2, integral_sub hIc hIw,
        setIntegral_const, smul_eq_mul, integral_const_mul]; ring
    rw [hEq]
    exact ((hIntW2.const_mul _).sub (hIntW.const_mul _)).add (integrableOn_const (hs := hRFin))
  have hIntP_R1 : IntegrableOn (fun p => volume.real R * (2 * (a₂ - a₁) * ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2)) R :=
    (hIntInnerT.const_mul _).const_mul _
  have hIntP_R2 : IntegrableOn (fun _ : ℝ × ℝ => 2 * (b₂ - b₁) * ∫ q in R, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) R :=
    integrableOn_const (hs := hRFin)
  have hOuter := setIntegral_mono_on hIntP_L (hIntP_R1.add hIntP_R2) hRMeas hRHS_p
  dsimp only [Pi.add_apply] at hOuter
  rw [hVarId, integral_add hIntP_R1 hIntP_R2, integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at hOuter
  have hValT : (∫ p in R, ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) =
      (a₂ - a₁) * ∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2 := by
    rw [hFubProdT]
    have h1 := hIntInnerT
    dsimp only [R] at h1 ⊢; unfold IntegrableOn at h1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    calc (∫ p in Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2)
        = ∫ p, (∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, p.2) (1, 0)) ^ 2) ∂((volume.restrict (Ioo a₁ a₂)).prod (volume.restrict (Ioo b₁ b₂))) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      _ = ∫ y in Ioo b₁ b₂, ∫ _x in Ioo a₁ a₂, ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, y) (1, 0)) ^ 2 :=
          MeasureTheory.integral_prod_symm _ h1
      _ = (a₂ - a₁) * ∫ y in Ioo b₁ b₂, ∫ s in Ioo a₁ a₂, (fderiv ℝ w (s, y) (1, 0)) ^ 2 := by
          simp_rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr ha).le, integral_const_mul]
  have hValY : (∫ q in R, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) =
      (b₂ - b₁) * ∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2 := by
    rw [hFubProdY]
    have h1 := hIntInnerY
    dsimp only [R] at h1 ⊢; unfold IntegrableOn at h1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    calc (∫ q in Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2)
        = ∫ q, (∫ s in Ioo b₁ b₂, (fderiv ℝ w (q.1, s) (0, 1)) ^ 2) ∂((volume.restrict (Ioo a₁ a₂)).prod (volume.restrict (Ioo b₁ b₂))) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      _ = ∫ x in Ioo a₁ a₂, ∫ _y in Ioo b₁ b₂, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (x, s) (0, 1)) ^ 2 :=
          MeasureTheory.integral_prod _ h1
      _ = (b₂ - b₁) * ∫ x in Ioo a₁ a₂, ∫ s in Ioo b₁ b₂, (fderiv ℝ w (x, s) (0, 1)) ^ 2 := by
          simp_rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hb).le, integral_const_mul]
  rw [hValT, hValY] at hOuter
  have hFinal : 2 * volume.real R * (∫ p in R, (w p - avg) ^ 2) ≤
      2 * volume.real R * ((a₂ - a₁) ^ 2 * (∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2) +
        (b₂ - b₁) ^ 2 * (∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2)) := by
    linarith only [hOuter]
  have hMain := le_of_mul_le_mul_left hFinal (mul_pos two_pos hVolPos)
  have hNNt : 0 ≤ ∫ p in R, (fderiv ℝ w p (1, 0)) ^ 2 := setIntegral_nonneg hRMeas fun _ _ => sq_nonneg _
  have hNNy : 0 ≤ ∫ p in R, (fderiv ℝ w p (0, 1)) ^ 2 := setIntegral_nonneg hRMeas fun _ _ => sq_nonneg _
  have hM1 := mul_le_mul_of_nonneg_right (le_max_left ((a₂ - a₁) ^ 2) ((b₂ - b₁) ^ 2)) hNNt
  have hM2 := mul_le_mul_of_nonneg_right (le_max_right ((a₂ - a₁) ^ 2) ((b₂ - b₁) ^ 2)) hNNy
  linarith only [hMain, hM1, hM2]

private lemma strip_poincare_shift {A S : Set (ℝ × ℝ)}
    {s E_A avgB c_S M_d : ℝ} {w : ℝ × ℝ → ℝ}
    (hS : S ⊆ A) (hSM : MeasurableSet S)
    (hFinSub : ∀ T ⊆ A, volume T ≠ ⊤)
    (hIntSub : ∀ T ⊆ A, ∀ c : ℝ, IntegrableOn (fun p => (w p - c) ^ 2) T)
    (hVol : volume.real S = 4 * s ^ 2)
    (hP : (∫ p in S, (w p - c_S) ^ 2) ≤ 32 * s ^ 2 * E_A)
    (hD : (avgB - c_S) ^ 2 ≤ M_d * E_A) :
    (∫ p in S, (w p - avgB) ^ 2) ≤ (64 + 8 * M_d) * s ^ 2 * E_A := by
  have hFin : volume S ≠ ⊤ := hFinSub S hS
  have h1 : (∫ p in S, (w p - avgB) ^ 2) ≤ 2 * (∫ p in S, (w p - c_S) ^ 2) + 2 * (4 * s ^ 2) * (avgB - c_S) ^ 2 := by
    have hConst : 2 * (4 * s ^ 2) * (avgB - c_S) ^ 2 = ∫ _p in S, 2 * (avgB - c_S) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, hVol]; ring
    have hI1 : IntegrableOn (fun p => 2 * (w p - c_S) ^ 2) S := (hIntSub S hS c_S).const_mul 2
    have hI2 : IntegrableOn (fun _ : ℝ × ℝ => 2 * (avgB - c_S) ^ 2) S :=
      integrableOn_const (C := 2 * (avgB - c_S) ^ 2) (hs := hFin)
    rw [hConst, ← integral_const_mul, ← integral_add hI1 hI2]
    exact setIntegral_mono_on (hIntSub S hS avgB) (hI1.add hI2) hSM fun p _ => by
      nlinarith only [sq_nonneg ((w p - c_S) + (avgB - c_S))]
  have h2 : 2 * (4 * s ^ 2) * (avgB - c_S) ^ 2 ≤ (8 * M_d) * s ^ 2 * E_A := by
    have hM := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 8 * s ^ 2)
    linarith only [hM, show 2 * (4 * s ^ 2) * (avgB - c_S) ^ 2 = 8 * s ^ 2 * (avgB - c_S) ^ 2 by ring,
      show 8 * s ^ 2 * (M_d * E_A) = (8 * M_d) * s ^ 2 * E_A by ring]
  exact (h1.trans (add_le_add (mul_le_mul_of_nonneg_left hP zero_le_two) h2)).trans_eq (by ring)

private lemma setIntegral_sq_union_le {S₁ S₂ : Set (ℝ × ℝ)} {avgB : ℝ} {w : ℝ × ℝ → ℝ}
    (hM1 : MeasurableSet S₁) (hM2 : MeasurableSet S₂)
    (hI1 : IntegrableOn (fun p => (w p - avgB) ^ 2) S₁)
    (hI2 : IntegrableOn (fun p => (w p - avgB) ^ 2) S₂) :
    (∫ p in S₁ ∪ S₂, (w p - avgB) ^ 2) ≤ (∫ p in S₁, (w p - avgB) ^ 2) + (∫ p in S₂, (w p - avgB) ^ 2) := by
  have hU : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₁) := Set.union_diff_self.symm
  rw [hU, setIntegral_union disjoint_sdiff_self_right (hM2.diff hM1) hI1 (hI2.mono_set diff_subset)]
  have hMono : (∫ p in S₂ \ S₁, (w p - avgB) ^ 2) ≤ ∫ p in S₂, (w p - avgB) ^ 2 :=
    setIntegral_mono_set (s := S₂ \ S₁) (t := S₂) hI2 (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (diff_subset (s := S₂) (t := S₁)))
  exact add_le_add_right hMono (∫ p in S₁, (w p - avgB) ^ 2)

private lemma sqAnnulus_poincare_glue {A R_B R_L R_T R_R : Set (ℝ × ℝ)}
    {s E_A avgB avgL avgT avgR : ℝ} (_hs : 0 < s) (_hNN : 0 ≤ E_A) {w : ℝ × ℝ → ℝ}
    (hMB : MeasurableSet R_B) (hML : MeasurableSet R_L) (hMT : MeasurableSet R_T) (hMR : MeasurableSet R_R)
    (hSubB : R_B ⊆ A) (hSubL : R_L ⊆ A) (hSubT : R_T ⊆ A) (hSubR : R_R ⊆ A)
    (hAE_cov : A ≤ᵐ[volume] (((R_B ∪ R_L) ∪ R_T) ∪ R_R : Set (ℝ × ℝ)))
    (hFinSub : ∀ S ⊆ A, volume S ≠ ⊤)
    (hIntSub : ∀ S ⊆ A, ∀ c : ℝ, IntegrableOn (fun p => (w p - c) ^ 2) S)
    (hVolB : volume.real R_B = 4 * s ^ 2) (hVolL : volume.real R_L = 4 * s ^ 2)
    (hVolT : volume.real R_T = 4 * s ^ 2) (hVolR : volume.real R_R = 4 * s ^ 2)
    (hPB : (∫ p in R_B, (w p - avgB) ^ 2) ≤ 32 * s ^ 2 * E_A)
    (hPL : (∫ p in R_L, (w p - avgL) ^ 2) ≤ 32 * s ^ 2 * E_A)
    (hPT : (∫ p in R_T, (w p - avgT) ^ 2) ≤ 32 * s ^ 2 * E_A)
    (hPR : (∫ p in R_R, (w p - avgR) ^ 2) ≤ 32 * s ^ 2 * E_A)
    (hBL : (avgB - avgL) ^ 2 ≤ 128 * E_A)
    (hLT : (avgL - avgT) ^ 2 ≤ 128 * E_A)
    (hBR : (avgB - avgR) ^ 2 ≤ 128 * E_A) :
    (∫ p in A, (w p - avgB) ^ 2) ≤ 6400 * s ^ 2 * E_A := by
  have hBT : (avgB - avgT) ^ 2 ≤ 512 * E_A := by
    have h1 : (avgB - avgT) ^ 2 ≤ 2 * (avgB - avgL) ^ 2 + 2 * (avgL - avgT) ^ 2 := by
      nlinarith only [sq_nonneg ((avgB - avgL) - (avgL - avgT))]
    linarith only [h1, hBL, hLT]
  have hSB := strip_poincare_shift hSubB hMB hFinSub hIntSub hVolB hPB (by simp : (avgB - avgB) ^ 2 ≤ 0 * E_A)
  have hSL := strip_poincare_shift hSubL hML hFinSub hIntSub hVolL hPL hBL
  have hST := strip_poincare_shift hSubT hMT hFinSub hIntSub hVolT hPT hBT
  have hSR := strip_poincare_shift hSubR hMR hFinSub hIntSub hVolR hPR hBR
  have hSubBL : R_B ∪ R_L ⊆ A := Set.union_subset hSubB hSubL
  have hSubBLT : (R_B ∪ R_L) ∪ R_T ⊆ A := Set.union_subset hSubBL hSubT
  have hSubU : ((R_B ∪ R_L) ∪ R_T) ∪ R_R ⊆ A := Set.union_subset hSubBLT hSubR
  have h1 : (∫ p in A, (w p - avgB) ^ 2) ≤ ∫ p in ((R_B ∪ R_L) ∪ R_T) ∪ R_R, (w p - avgB) ^ 2 :=
    setIntegral_mono_set (s := A) (t := ((R_B ∪ R_L) ∪ R_T) ∪ R_R)
      (hIntSub _ hSubU avgB) (Eventually.of_forall fun _ => sq_nonneg _) hAE_cov
  have h2 := setIntegral_sq_union_le ((hMB.union hML).union hMT) hMR (hIntSub _ hSubBLT avgB) (hIntSub _ hSubR avgB)
  have h3 := setIntegral_sq_union_le (hMB.union hML) hMT (hIntSub _ hSubBL avgB) (hIntSub _ hSubT avgB)
  have h4 := setIntegral_sq_union_le hMB hML (hIntSub _ hSubB avgB) (hIntSub _ hSubL avgB)
  have hTotal : (64 + 8 * 0) * s ^ 2 * E_A + (64 + 8 * 128) * s ^ 2 * E_A +
      (64 + 8 * 512) * s ^ 2 * E_A + (64 + 8 * 128) * s ^ 2 * E_A = 6400 * s ^ 2 * E_A := by
    ring
  have h34 : (∫ p in (R_B ∪ R_L) ∪ R_T, (w p - avgB) ^ 2) ≤
      (∫ p in R_B, (w p - avgB) ^ 2) + (∫ p in R_L, (w p - avgB) ^ 2) + (∫ p in R_T, (w p - avgB) ^ 2) :=
    h3.trans (add_le_add_left h4 (∫ p in R_T, (w p - avgB) ^ 2))
  have hSum : (∫ p in A, (w p - avgB) ^ 2) ≤
      (∫ p in R_B, (w p - avgB) ^ 2) + (∫ p in R_L, (w p - avgB) ^ 2) +
      (∫ p in R_T, (w p - avgB) ^ 2) + (∫ p in R_R, (w p - avgB) ^ 2) :=
    h1.trans (h2.trans (add_le_add_left h34 (∫ p in R_R, (w p - avgB) ^ 2)))
  exact (hSum.trans (add_le_add (add_le_add (add_le_add hSB hSL) hST) hSR)).trans_eq hTotal

set_option maxHeartbeats 400000 in
/-- **Split-Plane 2D Square-Annulus Poincaré Inequality**:
`∫_{ball p₀ (2s) \ ball p₀ s} (w - c_ann)² ≤ 6400 * s² * ∫_{ball p₀ (2s) \ ball p₀ s} (g_t² + g_y²)`! -/
theorem splitPlane_sqAnnulus_poincare_2d {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {s M_w : ℝ} (hs : 0 < s) (hMw : 0 ≤ M_w)
    (hClosSub : Metric.closedBall p₀ (2 * s) ⊆ Ω)
    {w g_t g_y : ℝ × ℝ → ℝ}
    (hwCont : ContinuousOn w Ω)
    (hwCD1 : ContDiffOn ℝ 1 w (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hwGradBd : ∀ p ∈ Ω, p.1 ≠ 0 → |fderiv ℝ w p (1, 0)| ≤ M_w ∧ |fderiv ℝ w p (0, 1)| ≤ M_w)
    (hgtEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_t p = fderiv ℝ w p (1, 0))
    (hgyEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_y p = fderiv ℝ w p (0, 1)) :
    let A : Set (ℝ × ℝ) := Metric.ball p₀ (2 * s) \ Metric.ball p₀ s
    ∃ c : ℝ, (∫ p in A, (w p - c) ^ 2) ≤ 6400 * s ^ 2 * (∫ p in A, ((g_t p) ^ 2 + (g_y p) ^ 2)) := by
  intro A
  let R_B : Set (ℝ × ℝ) := Ioo (p₀.1 - 2 * s) (p₀.1 + 2 * s) ×ˢ Ioo (p₀.2 - 2 * s) (p₀.2 - s)
  let R_L : Set (ℝ × ℝ) := Ioo (p₀.1 - 2 * s) (p₀.1 - s) ×ˢ Ioo (p₀.2 - 2 * s) (p₀.2 + 2 * s)
  let R_T : Set (ℝ × ℝ) := Ioo (p₀.1 - 2 * s) (p₀.1 + 2 * s) ×ˢ Ioo (p₀.2 + s) (p₀.2 + 2 * s)
  let R_R : Set (ℝ × ℝ) := Ioo (p₀.1 + s) (p₀.1 + 2 * s) ×ˢ Ioo (p₀.2 - 2 * s) (p₀.2 + 2 * s)
  have hSubA : ∀ S ∈ ({R_B, R_L, R_T, R_R} : Set (Set (ℝ × ℝ))), S ⊆ A := by
    intro S hS p hp
    rw [Set.mem_diff, Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases hS with rfl | rfl | rfl | rfl
    · exact ⟨max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩),
        not_lt.mpr ((le_max_right _ _).trans' (by rw [abs_of_neg (by linarith [hp.2.2])]; linarith [hp.2.2]))⟩
    · exact ⟨max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩),
        not_lt.mpr ((le_max_left _ _).trans' (by rw [abs_of_neg (by linarith [hp.1.2])]; linarith [hp.1.2]))⟩
    · exact ⟨max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩),
        not_lt.mpr ((le_max_right _ _).trans' (by rw [abs_of_pos (by linarith [hp.2.1])]; linarith [hp.2.1]))⟩
    · exact ⟨max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩),
        not_lt.mpr ((le_max_left _ _).trans' (by rw [abs_of_pos (by linarith [hp.1.1])]; linarith [hp.1.1]))⟩
  have hClosRect {a₁ a₂ b₁ b₂ : ℝ} (h1 : p₀.1 - 2 * s ≤ a₁) (h2 : a₂ ≤ p₀.1 + 2 * s)
      (h3 : p₀.2 - 2 * s ≤ b₁) (h4 : b₂ ≤ p₀.2 + 2 * s) : Icc a₁ a₂ ×ˢ Icc b₁ b₂ ⊆ Ω := fun p hp =>
    hClosSub (by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
  let G : ℝ × ℝ → ℝ := fun p => (g_t p) ^ 2 + (g_y p) ^ 2
  have hGInt : IntegrableOn G A := by
    let S0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0}
    have hS0Open : IsOpen (Ω \ S0) := hΩ.sdiff (isClosed_eq continuous_fst continuous_const)
    have hAMeas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    haveI : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono diff_subset).trans_lt MeasureTheory.measure_ball_lt_top⟩
    have hEqA : A =ᵐ[volume] (A \ S0) := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero, by simp [diff_subset]⟩
    have hASubΩ : A ⊆ Ω := diff_subset.trans (Metric.ball_subset_closedBall.trans hClosSub)
    have hMeas : AEStronglyMeasurable G (volume.restrict A) := by
      have hC1 : ContinuousOn (fun p => (fderiv ℝ w p (1, 0)) ^ 2 + (fderiv ℝ w p (0, 1)) ^ 2) (Ω \ S0) :=
        (((hwCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).pow 2).add
          (((hwCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).pow 2)
      have hM1 : AEStronglyMeasurable (fun p => (fderiv ℝ w p (1, 0)) ^ 2 + (fderiv ℝ w p (0, 1)) ^ 2) (volume.restrict A) := by
        rw [Measure.restrict_congr_set hEqA]
        exact (hC1.mono (show A \ S0 ⊆ Ω \ S0 from fun p hp => ⟨hASubΩ hp.1, hp.2⟩)).aestronglyMeasurable
          (hAMeas.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
      refine hM1.congr ?_
      filter_upwards [ae_restrict_mem hAMeas, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
      dsimp only [G]; rw [hgtEq p (hASubΩ hp) hp0, hgyEq p (hASubΩ hp) hp0]
    refine (MemLp.of_bound hMeas (2 * M_w ^ 2) ?_).integrable one_le_two
    filter_upwards [ae_restrict_mem hAMeas, ae_restrict_of_ae ae_fst_ne_zero] with p hp hp0
    dsimp only [G]; rw [Real.norm_eq_abs, hgtEq p (hASubΩ hp) hp0, hgyEq p (hASubΩ hp) hp0,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 : (fderiv ℝ w p (1, 0)) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwGradBd p (hASubΩ hp) hp0).1 2
    have h2 : (fderiv ℝ w p (0, 1)) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwGradBd p (hASubΩ hp) hp0).2 2
    linarith only [h1, h2]
  obtain ⟨E_A, hEA_eq, hNN⟩ : ∃ E : ℝ, E = (∫ p in A, G p) ∧ 0 ≤ E :=
    ⟨∫ p in A, G p, rfl, setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun _ _ => by dsimp only [G]; positivity⟩
  obtain ⟨avgB, hPB⟩ : ∃ c : ℝ, (∫ p in R_B, (w p - c) ^ 2) ≤ 32 * s ^ 2 * E_A := by
    have h1 := splitPlane_rect_poincare_2d hΩ (by linarith only [hs] : p₀.1 - 2 * s < p₀.1 + 2 * s)
      (by linarith only [hs] : p₀.2 - 2 * s < p₀.2 - s) hMw (hClosRect le_rfl le_rfl le_rfl (by linarith only [hs]))
      hwCont hwCD1 hwGradBd hgtEq hgyEq
    have hM : max (((p₀.1 + 2 * s) - (p₀.1 - 2 * s)) ^ 2) (((p₀.2 - s) - (p₀.2 - 2 * s)) ^ 2) = 16 * s ^ 2 := by
      rw [show (p₀.1 + 2 * s) - (p₀.1 - 2 * s) = 4 * s by ring, show (p₀.2 - s) - (p₀.2 - 2 * s) = s by ring,
        max_eq_left (by nlinarith only [sq_nonneg s])]; ring
    dsimp only at h1; rw [hM] at h1
    have hMono := setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_B (Or.inl rfl) h)
    refine ⟨(volume.real R_B)⁻¹ * ∫ p in R_B, w p, ?_⟩
    rw [hEA_eq]
    calc (∫ p in R_B, (w p - (volume.real R_B)⁻¹ * ∫ p in R_B, w p) ^ 2)
        ≤ 16 * s ^ 2 * (∫ p in R_B, G p) := h1
      _ ≤ 16 * s ^ 2 * (∫ p in A, G p) := mul_le_mul_of_nonneg_left hMono (by positivity)
      _ ≤ 32 * s ^ 2 * (∫ p in A, G p) := by rw [← hEA_eq]; nlinarith only [sq_nonneg s, hNN]
  obtain ⟨avgL, hPL⟩ : ∃ c : ℝ, (∫ p in R_L, (w p - c) ^ 2) ≤ 32 * s ^ 2 * E_A := by
    have h1 := splitPlane_rect_poincare_2d hΩ (by linarith only [hs] : p₀.1 - 2 * s < p₀.1 - s)
      (by linarith only [hs] : p₀.2 - 2 * s < p₀.2 + 2 * s) hMw (hClosRect le_rfl (by linarith only [hs]) le_rfl le_rfl)
      hwCont hwCD1 hwGradBd hgtEq hgyEq
    have hM : max (((p₀.1 - s) - (p₀.1 - 2 * s)) ^ 2) (((p₀.2 + 2 * s) - (p₀.2 - 2 * s)) ^ 2) = 16 * s ^ 2 := by
      rw [show (p₀.1 - s) - (p₀.1 - 2 * s) = s by ring, show (p₀.2 + 2 * s) - (p₀.2 - 2 * s) = 4 * s by ring,
        max_eq_right (by nlinarith only [sq_nonneg s])]; ring
    dsimp only at h1; rw [hM] at h1
    have hMono := setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_L (Or.inr (Or.inl rfl)) h)
    refine ⟨(volume.real R_L)⁻¹ * ∫ p in R_L, w p, ?_⟩
    rw [hEA_eq]
    calc (∫ p in R_L, (w p - (volume.real R_L)⁻¹ * ∫ p in R_L, w p) ^ 2)
        ≤ 16 * s ^ 2 * (∫ p in R_L, G p) := h1
      _ ≤ 16 * s ^ 2 * (∫ p in A, G p) := mul_le_mul_of_nonneg_left hMono (by positivity)
      _ ≤ 32 * s ^ 2 * (∫ p in A, G p) := by rw [← hEA_eq]; nlinarith only [sq_nonneg s, hNN]
  obtain ⟨avgT, hPT⟩ : ∃ c : ℝ, (∫ p in R_T, (w p - c) ^ 2) ≤ 32 * s ^ 2 * E_A := by
    have h1 := splitPlane_rect_poincare_2d hΩ (by linarith only [hs] : p₀.1 - 2 * s < p₀.1 + 2 * s)
      (by linarith only [hs] : p₀.2 + s < p₀.2 + 2 * s) hMw (hClosRect le_rfl le_rfl (by linarith only [hs]) le_rfl)
      hwCont hwCD1 hwGradBd hgtEq hgyEq
    have hM : max (((p₀.1 + 2 * s) - (p₀.1 - 2 * s)) ^ 2) (((p₀.2 + 2 * s) - (p₀.2 + s)) ^ 2) = 16 * s ^ 2 := by
      rw [show (p₀.1 + 2 * s) - (p₀.1 - 2 * s) = 4 * s by ring, show (p₀.2 + 2 * s) - (p₀.2 + s) = s by ring,
        max_eq_left (by nlinarith only [sq_nonneg s])]; ring
    dsimp only at h1; rw [hM] at h1
    have hMono := setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_T (Or.inr (Or.inr (Or.inl rfl))) h)
    refine ⟨(volume.real R_T)⁻¹ * ∫ p in R_T, w p, ?_⟩
    rw [hEA_eq]
    calc (∫ p in R_T, (w p - (volume.real R_T)⁻¹ * ∫ p in R_T, w p) ^ 2)
        ≤ 16 * s ^ 2 * (∫ p in R_T, G p) := h1
      _ ≤ 16 * s ^ 2 * (∫ p in A, G p) := mul_le_mul_of_nonneg_left hMono (by positivity)
      _ ≤ 32 * s ^ 2 * (∫ p in A, G p) := by rw [← hEA_eq]; nlinarith only [sq_nonneg s, hNN]
  obtain ⟨avgR, hPR⟩ : ∃ c : ℝ, (∫ p in R_R, (w p - c) ^ 2) ≤ 32 * s ^ 2 * E_A := by
    have h1 := splitPlane_rect_poincare_2d hΩ (by linarith only [hs] : p₀.1 + s < p₀.1 + 2 * s)
      (by linarith only [hs] : p₀.2 - 2 * s < p₀.2 + 2 * s) hMw (hClosRect (by linarith only [hs]) le_rfl le_rfl le_rfl)
      hwCont hwCD1 hwGradBd hgtEq hgyEq
    have hM : max (((p₀.1 + 2 * s) - (p₀.1 + s)) ^ 2) (((p₀.2 + 2 * s) - (p₀.2 - 2 * s)) ^ 2) = 16 * s ^ 2 := by
      rw [show (p₀.1 + 2 * s) - (p₀.1 + s) = s by ring, show (p₀.2 + 2 * s) - (p₀.2 - 2 * s) = 4 * s by ring,
        max_eq_right (by nlinarith only [sq_nonneg s])]; ring
    dsimp only at h1; rw [hM] at h1
    have hMono := setIntegral_mono_set hGInt (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
      (Eventually.of_forall fun _ h => hSubA R_R (Or.inr (Or.inr (Or.inr rfl))) h)
    refine ⟨(volume.real R_R)⁻¹ * ∫ p in R_R, w p, ?_⟩
    rw [hEA_eq]
    calc (∫ p in R_R, (w p - (volume.real R_R)⁻¹ * ∫ p in R_R, w p) ^ 2)
        ≤ 16 * s ^ 2 * (∫ p in R_R, G p) := h1
      _ ≤ 16 * s ^ 2 * (∫ p in A, G p) := mul_le_mul_of_nonneg_left hMono (by positivity)
      _ ≤ 32 * s ^ 2 * (∫ p in A, G p) := by rw [← hEA_eq]; nlinarith only [sq_nonneg s, hNN]
  have hIntSub (S : Set (ℝ × ℝ)) (hS : S ⊆ A) (c : ℝ) : IntegrableOn (fun p => (w p - c) ^ 2) S :=
    ((((hwCont.mono hClosSub).sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall p₀ (2 * s))).mono_set (hS.trans (diff_subset.trans Metric.ball_subset_closedBall))
  have hOverlap {S₁ S₂ Q : Set (ℝ × ℝ)} {c₁ c₂ : ℝ} (hS₁ : S₁ ⊆ A) (hS₂ : S₂ ⊆ A)
      (hQ1 : Q ⊆ S₁) (hQ2 : Q ⊆ S₂) (hQM : MeasurableSet Q) (hQVol : volume.real Q = s ^ 2)
      (hI1 : (∫ p in S₁, (w p - c₁) ^ 2) ≤ 32 * s ^ 2 * E_A)
      (hI2 : (∫ p in S₂, (w p - c₂) ^ 2) ≤ 32 * s ^ 2 * E_A) :
      (c₁ - c₂) ^ 2 ≤ 128 * E_A := by
    have hFin : volume Q ≠ ⊤ := ((measure_mono (hQ1.trans (hS₁.trans (diff_subset.trans Metric.ball_subset_closedBall)))).trans_lt
      (isCompact_closedBall p₀ (2 * s)).measure_lt_top).ne
    have h1 : s ^ 2 * (c₁ - c₂) ^ 2 = ∫ _p in Q, (c₁ - c₂) ^ 2 := by rw [setIntegral_const, smul_eq_mul, hQVol]
    have h2 : (∫ _p in Q, (c₁ - c₂) ^ 2) ≤ 2 * (∫ p in Q, (w p - c₁) ^ 2) + 2 * (∫ p in Q, (w p - c₂) ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hIntSub Q (hQ1.trans hS₁) c₁).const_mul 2) ((hIntSub Q (hQ2.trans hS₂) c₂).const_mul 2)]
      refine setIntegral_mono_on (integrableOn_const (hs := hFin))
        (((hIntSub Q (hQ1.trans hS₁) c₁).const_mul 2).add ((hIntSub Q (hQ2.trans hS₂) c₂).const_mul 2)) hQM fun p _ => ?_
      nlinarith only [sq_nonneg ((w p - c₁) + (w p - c₂))]
    have h3 : (∫ p in Q, (w p - c₁) ^ 2) ≤ 32 * s ^ 2 * E_A :=
      (setIntegral_mono_set (hIntSub S₁ hS₁ c₁) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => hQ1 h)).trans hI1
    have h4 : (∫ p in Q, (w p - c₂) ^ 2) ≤ 32 * s ^ 2 * E_A :=
      (setIntegral_mono_set (hIntSub S₂ hS₂ c₂) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => hQ2 h)).trans hI2
    exact le_of_mul_le_mul_left (by linarith only [h1, h2, h3, h4] : s ^ 2 * (c₁ - c₂) ^ 2 ≤ s ^ 2 * (128 * E_A)) (sq_pos_of_pos hs)
  have hVolSq (a b : ℝ) : volume.real (Ioo a (a + s) ×ˢ Ioo b (b + s)) = s ^ 2 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      show a + s - a = s by ring, show b + s - b = s by ring, ← ENNReal.ofReal_mul hs.le,
      ENNReal.toReal_ofReal (mul_pos hs hs).le, sq]
  have hBL : (avgB - avgL) ^ 2 ≤ 128 * E_A := by
    let Q := Ioo (p₀.1 - 2 * s) (p₀.1 - 2 * s + s) ×ˢ Ioo (p₀.2 - 2 * s) (p₀.2 - 2 * s + s)
    exact hOverlap (Q := Q) (hSubA R_B (Or.inl rfl)) (hSubA R_L (Or.inr (Or.inl rfl)))
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (measurableSet_Ioo.prod measurableSet_Ioo) (hVolSq _ _) hPB hPL
  have hLT : (avgL - avgT) ^ 2 ≤ 128 * E_A := by
    let Q := Ioo (p₀.1 - 2 * s) (p₀.1 - 2 * s + s) ×ˢ Ioo (p₀.2 + s) (p₀.2 + s + s)
    exact hOverlap (Q := Q) (hSubA R_L (Or.inr (Or.inl rfl))) (hSubA R_T (Or.inr (Or.inr (Or.inl rfl))))
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (measurableSet_Ioo.prod measurableSet_Ioo) (hVolSq _ _) hPL hPT
  have hBR : (avgB - avgR) ^ 2 ≤ 128 * E_A := by
    let Q := Ioo (p₀.1 + s) (p₀.1 + s + s) ×ˢ Ioo (p₀.2 - 2 * s) (p₀.2 - 2 * s + s)
    exact hOverlap (Q := Q) (hSubA R_B (Or.inl rfl)) (hSubA R_R (Or.inr (Or.inr (Or.inr rfl))))
      (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩)
      (measurableSet_Ioo.prod measurableSet_Ioo) (hVolSq _ _) hPB hPR
  refine ⟨avgB, ?_⟩
  have hVol4 (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ < a₂) (hb : b₁ < b₂) (hEq : (a₂ - a₁) * (b₂ - b₁) = 4 * s ^ 2) :
      volume.real (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂) = 4 * s ^ 2 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (sub_pos.mpr ha).le, hEq, ENNReal.toReal_ofReal (by positivity)]
  have hAE_cov : A ≤ᵐ[volume] (((R_B ∪ R_L) ∪ R_T) ∪ R_R : Set (ℝ × ℝ)) := by
    have hNull (c : ℝ) : volume ({p : ℝ × ℝ | p.1 = c} : Set (ℝ × ℝ)) = 0 ∧
        volume ({p : ℝ × ℝ | p.2 = c} : Set (ℝ × ℝ)) = 0 := by
      constructor
      · have hE : ({p : ℝ × ℝ | p.1 = c} : Set (ℝ × ℝ)) = ({c} : Set ℝ) ×ˢ Set.univ := by ext ⟨t, y⟩; simp
        rw [hE, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      · have hE : ({p : ℝ × ℝ | p.2 = c} : Set (ℝ × ℝ)) = Set.univ ×ˢ ({c} : Set ℝ) := by ext ⟨t, y⟩; simp
        rw [hE, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hDiffSub : A \ (((R_B ∪ R_L) ∪ R_T) ∪ R_R) ⊆
        {p : ℝ × ℝ | p.1 = p₀.1 - s} ∪ {p : ℝ × ℝ | p.1 = p₀.1 + s} ∪
        {p : ℝ × ℝ | p.2 = p₀.2 - s} ∪ {p : ℝ × ℝ | p.2 = p₀.2 + s} := by
      intro p ⟨hpA, hpNot⟩
      rw [Set.mem_diff, Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        max_lt_iff, abs_lt, abs_lt, not_lt, le_max_iff, le_abs, le_abs] at hpA
      rcases hpA with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hOut⟩
      by_contra hNotLine
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hNotLine
      rcases hNotLine with ⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩
      apply hpNot
      rcases hOut with (hR | hL) | (hT | hB)
      · exact Or.inr ⟨⟨lt_of_le_of_ne (by linarith) (Ne.symm hn2), by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith, lt_of_le_of_ne (by linarith) hn1⟩, ⟨by linarith, by linarith⟩⟩))
      · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨lt_of_le_of_ne (by linarith) (Ne.symm hn4), by linarith⟩⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, lt_of_le_of_ne (by linarith) hn3⟩⟩))
    rw [MeasureTheory.ae_le_set]
    refine measure_mono_null hDiffSub ?_
    exact measure_union_null (measure_union_null (measure_union_null (hNull _).1 (hNull _).1) (hNull _).2) (hNull _).2
  change (∫ p in A, (w p - avgB) ^ 2) ≤ 6400 * s ^ 2 * ∫ p in A, G p
  rw [← hEA_eq]
  exact sqAnnulus_poincare_glue hs hNN
    (measurableSet_Ioo.prod measurableSet_Ioo) (measurableSet_Ioo.prod measurableSet_Ioo)
    (measurableSet_Ioo.prod measurableSet_Ioo) (measurableSet_Ioo.prod measurableSet_Ioo)
    (hSubA R_B (Or.inl rfl)) (hSubA R_L (Or.inr (Or.inl rfl)))
    (hSubA R_T (Or.inr (Or.inr (Or.inl rfl)))) (hSubA R_R (Or.inr (Or.inr (Or.inr rfl))))
    hAE_cov
    (fun S hS => ((measure_mono (hS.trans (diff_subset.trans Metric.ball_subset_closedBall))).trans_lt
      (isCompact_closedBall p₀ (2 * s)).measure_lt_top).ne)
    hIntSub
    (hVol4 _ _ _ _ (by linarith) (by linarith) (by ring))
    (hVol4 _ _ _ _ (by linarith) (by linarith) (by ring))
    (hVol4 _ _ _ _ (by linarith) (by linarith) (by ring))
    (hVol4 _ _ _ _ (by linarith) (by linarith) (by ring))
    hPB hPL hPT hPR hBL hLT hBR

/-- Widman Hölder exponent for split-plane solutions (with Caccioppoli factor `360`). -/
def splitWidmanExp (lam Lam : ℝ) : ℝ :=
  let K_c : ℝ := (360 * max 1 Lam / min 1 lam) * 6400
  let θ : ℝ := K_c / (1 + K_c)
  Real.log θ⁻¹ / (2 * Real.log 2)

/-- Widman Hölder constant for split-plane solutions. -/
def splitWidmanConst (lam Lam : ℝ) : ℝ :=
  let α : ℝ := splitWidmanExp lam Lam
  ((6 * (2 : ℝ) ^ α) / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt (8 * (2 : ℝ) ^ (2 * α))

/-- Explicit RHS energy contribution constant `B_f` for inhomogeneous split-plane Widman. -/
def splitWidmanRhsCoeff (lam Lam M_f : ℝ) : ℝ :=
  let K_c : ℝ := (360 * max 1 Lam / min 1 lam) * 6400
  ((4 * (1 + lam⁻¹) / min 1 lam) * 32 * M_f ^ 2) / (1 + K_c)

set_option maxHeartbeats 800000 in
/-- **Inhomogeneous Split-Plane Widman Hole-Filling (`splitPlane_inhomogeneous_widman_holder`)**:
for any split-plane `C¹` weak solution `w` of `div(diag(1, a) ∇w) = div(f₁, f₂)` with
`lam ≤ a ≤ Lam`, `|f₁|, |f₂| ≤ M_f`, and local Dirichlet energy `≤ E_tot`, we obtain a uniform
`C^{0, α}` Hölder estimate depending ONLY on `(lam, Lam, E_tot, M_f, R_pad)` — completely
independent of the Lipschitz gradient bound `M_w`! -/
theorem splitPlane_inhomogeneous_widman_holder {Ω U : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam Lam R_pad E_tot M_f M_w : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hRpad : 0 < R_pad)
    (hE : 0 ≤ E_tot) (hMf : 0 ≤ M_f) (hMw : 0 ≤ M_w)
    (hPadSub : ∀ p ∈ U, Metric.closedBall p R_pad ⊆ Ω)
    {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ}
    (haCont : ContinuousOn a (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hf₁Cont : ContinuousOn f₁ (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hf₂Cont : ContinuousOn f₂ (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (haGe : ∀ p ∈ Ω, p.1 ≠ 0 → lam ≤ a p)
    (haLe : ∀ p ∈ Ω, p.1 ≠ 0 → a p ≤ Lam)
    (hf₁Bd : ∀ p ∈ Ω, p.1 ≠ 0 → |f₁ p| ≤ M_f)
    (hf₂Bd : ∀ p ∈ Ω, p.1 ≠ 0 → |f₂ p| ≤ M_f)
    (hwCont : ContinuousOn w Ω)
    (hwCD1 : ContDiffOn ℝ 1 w (Ω \ {p : ℝ × ℝ | p.1 = 0}))
    (hwGradBd : ∀ p ∈ Ω, p.1 ≠ 0 → |fderiv ℝ w p (1, 0)| ≤ M_w ∧ |fderiv ℝ w p (0, 1)| ≤ M_w)
    (hgtEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_t p = fderiv ℝ w p (1, 0))
    (hgyEq : ∀ p ∈ Ω, p.1 ≠ 0 → g_y p = fderiv ℝ w p (0, 1))
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y)
    (hEnergy : ∀ p ∈ U, (∫ q in Metric.ball p R_pad, ((g_t q) ^ 2 + (g_y q) ^ 2)) ≤ E_tot) :
    let α : ℝ := splitWidmanExp lam Lam
    let C : ℝ := splitWidmanConst lam Lam
    let B_f : ℝ := splitWidmanRhsCoeff lam Lam M_f
    0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧ 0 ≤ B_f ∧
    ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ R_pad / 2 →
      |w p - w q| ≤ C * Real.sqrt (E_tot + B_f * R_pad ^ 2) * (dist p q / R_pad) ^ α := by
  intro α C B_f
  let K_c : ℝ := (360 * max 1 Lam / min 1 lam) * 6400
  let θ : ℝ := K_c / (1 + K_c)
  let β : ℝ := 2 * α
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMinLe1 : min 1 lam ≤ 1 := min_le_left 1 lam
  have hMaxGe1 : 1 ≤ max 1 Lam := le_max_left 1 Lam
  have hKcGe1 : 1 ≤ K_c := by
    dsimp only [K_c]
    have h1 : (360 : ℝ) ≤ 360 * max 1 Lam / min 1 lam := by rw [le_div_iff₀ hMinPos]; nlinarith only [hMaxGe1, hMinLe1]
    linarith only [h1]
  have hKcPos : 0 < K_c := zero_lt_one.trans_le hKcGe1
  have hθPos : 0 < θ := div_pos hKcPos (by linarith only [hKcPos])
  have hθLt1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith only [hKcPos])
  have hθGeHalf : 1 / 2 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ two_pos (by linarith only [hKcPos])]; linarith only [hKcGe1]
  have hθInvGt1 : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθPos, hθLt1⟩
  have hθInvLe2 : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθPos two_pos]; norm_num; exact hθGeHalf
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hαPos : 0 < α := div_pos (Real.log_pos hθInvGt1) (by positivity)
  have hαLeHalf : α ≤ 1 / 2 := by
    dsimp only [α, splitWidmanExp]
    have hL : Real.log θ⁻¹ ≤ Real.log 2 := Real.log_le_log (inv_pos.mpr hθPos) hθInvLe2
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hL]
  have hβPos : 0 < β := by dsimp only [β]; linarith only [hαPos]
  have hTwoPowβ : (2 : ℝ) ^ (-β) = θ := by
    rw [Real.rpow_def_of_pos two_pos]
    have hArg : Real.log 2 * -β = Real.log θ := by
      have hαEq : α = Real.log θ⁻¹ / (2 * Real.log 2) := rfl
      change Real.log 2 * -(2 * α) = Real.log θ
      rw [hαEq, Real.log_inv]; field_simp [hLog2Pos.ne']
    rw [hArg, Real.exp_log hθPos]
  have hqrLt1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hαPos])
  have hCNN : 0 ≤ C := by
    dsimp only [C, splitWidmanConst]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg two_pos.le _))
      (sub_pos.mpr hqrLt1).le) (Real.sqrt_nonneg _)
  have hBfNN : 0 ≤ B_f := by dsimp only [B_f, splitWidmanRhsCoeff]; positivity
  let E_eff : ℝ := E_tot + B_f * R_pad ^ 2
  have hEeffNN : 0 ≤ E_eff := add_nonneg hE (mul_nonneg hBfNN (sq_nonneg _))
  let K : ℝ := 8 * (2 : ℝ) ^ β * R_pad ^ (-β) * E_eff
  have hKNN : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg two_pos.le _))
    (Real.rpow_nonneg hRpad.le _)) hEeffNN
  -- Per-point Campanato bound on `Metric.ball p r` for all `p ∈ U`, `0 < r ≤ R_pad`!
  have hCamp (p : ℝ × ℝ) (hp : p ∈ U) (r : ℝ) (hr : 0 < r) (hrLe : r ≤ R_pad) :
      (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2) ≤ K * r ^ (2 + β) := by
    let G (q : ℝ × ℝ) : ℝ := (g_t q) ^ 2 + (g_y q) ^ 2
    let E (s : ℝ) : ℝ := ∫ q in Metric.ball p s, G q
    have hGIntPad : IntegrableOn G (Metric.ball p R_pad) := by
      let S0 : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 = 0}
      have hS0Open : IsOpen (Ω \ S0) := hΩ.sdiff (isClosed_eq continuous_fst continuous_const)
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball p R_pad)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
      have hSubΩ : Metric.ball p R_pad ⊆ Ω := Metric.ball_subset_closedBall.trans (hPadSub p hp)
      have hEqB : Metric.ball p R_pad =ᵐ[volume] (Metric.ball p R_pad \ S0) := by
        rw [ae_eq_set]
        exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero, by simp [diff_subset]⟩
      have hMeas : AEStronglyMeasurable G (volume.restrict (Metric.ball p R_pad)) := by
        have hC1 : ContinuousOn (fun q => (fderiv ℝ w q (1, 0)) ^ 2 + (fderiv ℝ w q (0, 1)) ^ 2) (Ω \ S0) :=
          (((hwCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).pow 2).add
            (((hwCD1.continuousOn_fderiv_of_isOpen hS0Open le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).pow 2)
        have hM1 : AEStronglyMeasurable (fun q => (fderiv ℝ w q (1, 0)) ^ 2 + (fderiv ℝ w q (0, 1)) ^ 2) (volume.restrict (Metric.ball p R_pad)) := by
          rw [Measure.restrict_congr_set hEqB]
          exact (hC1.mono (show Metric.ball p R_pad \ S0 ⊆ Ω \ S0 from fun q hq => ⟨hSubΩ hq.1, hq.2⟩)).aestronglyMeasurable
            (measurableSet_ball.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
        refine hM1.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with q hq hq0
        dsimp only [G]; rw [hgtEq q (hSubΩ hq) hq0, hgyEq q (hSubΩ hq) hq0]
      refine (MemLp.of_bound hMeas (2 * M_w ^ 2) ?_).integrable one_le_two
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with q hq hq0
      dsimp only [G]; rw [Real.norm_eq_abs, hgtEq q (hSubΩ hq) hq0, hgyEq q (hSubΩ hq) hq0,
        abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 : (fderiv ℝ w q (1, 0)) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwGradBd q (hSubΩ hq) hq0).1 2
      have h2 : (fderiv ℝ w q (0, 1)) ^ 2 ≤ M_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwGradBd q (hSubΩ hq) hq0).2 2
      linarith only [h1, h2]
    have hEMono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ R_pad) : E s₁ ≤ E s₂ :=
      setIntegral_mono_set (hGIntPad.mono_set (Metric.ball_subset_ball hs₂))
        (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball hs h)
    -- Step 1: Inhomogeneous one-step hole filling `E(s) ≤ θ * E(2s) + B_f * s²`!
    have hHole (s : ℝ) (hs : 0 < s) (h2s : 2 * s ≤ R_pad) : E s ≤ θ * E (2 * s) + B_f * s ^ 2 := by
      have hClos2 : Metric.closedBall p (2 * s) ⊆ Ω := (Metric.closedBall_subset_closedBall h2s).trans (hPadSub p hp)
      obtain ⟨c, hcPoin⟩ := splitPlane_sqAnnulus_poincare_2d hΩ hs hMw hClos2 hwCont hwCD1 hwGradBd hgtEq hgyEq
      have hCacc := splitPlane_caccioppoli_ball hΩ hs (by linarith only [hs] : s < 2 * s) hlam hLam hMf hMw hClos2
        haCont hf₁Cont hf₂Cont haGe haLe hf₁Bd hf₂Bd hwCont hwCD1 hwGradBd hgtEq hgyEq hPDE c
      rw [show 2 * s - s = s by ring] at hCacc
      have hFInt : (∫ q in Metric.ball p (2 * s), ((f₁ q) ^ 2 + (f₂ q) ^ 2)) ≤ 32 * M_f ^ 2 * s ^ 2 := by
        let S0 : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 = 0}
        have hSub2 : Metric.ball p (2 * s) ⊆ Ω := Metric.ball_subset_closedBall.trans hClos2
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball p (2 * s))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
        have hEqB : Metric.ball p (2 * s) =ᵐ[volume] (Metric.ball p (2 * s) \ S0) := by
          rw [ae_eq_set]
          exact ⟨measure_mono_null (fun q hq => by by_contra h; exact hq.2 ⟨hq.1, h⟩) volume_verticalLine_zero, by simp [diff_subset]⟩
        have hMeas : AEStronglyMeasurable (fun q => (f₁ q) ^ 2 + (f₂ q) ^ 2) (volume.restrict (Metric.ball p (2 * s))) := by
          rw [Measure.restrict_congr_set hEqB]
          exact (((hf₁Cont.mono (show Metric.ball p (2 * s) \ S0 ⊆ Ω \ S0 from fun q hq => ⟨hSub2 hq.1, hq.2⟩)).pow 2).add
            ((hf₂Cont.mono (show Metric.ball p (2 * s) \ S0 ⊆ Ω \ S0 from fun q hq => ⟨hSub2 hq.1, hq.2⟩)).pow 2)).aestronglyMeasurable
              (measurableSet_ball.diff (isClosed_eq continuous_fst continuous_const).measurableSet)
        have hI : IntegrableOn (fun q => (f₁ q) ^ 2 + (f₂ q) ^ 2) (Metric.ball p (2 * s)) :=
          (MemLp.of_bound hMeas (2 * M_f ^ 2) (by
            filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with q hq hq0
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
            have h1 : (f₁ q) ^ 2 ≤ M_f ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf₁Bd q (hSub2 hq) hq0) 2
            have h2 : (f₂ q) ^ 2 ≤ M_f ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf₂Bd q (hSub2 hq) hq0) 2
            linarith only [h1, h2])).integrable one_le_two
        have hMono := integral_mono_ae hI (integrableOn_const (C := 2 * M_f ^ 2) (hs := MeasureTheory.measure_ball_lt_top.ne)) (by
          filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae_fst_ne_zero] with q hq hq0
          have h1 : (f₁ q) ^ 2 ≤ M_f ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf₁Bd q (hSub2 hq) hq0) 2
          have h2 : (f₂ q) ^ 2 ≤ M_f ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf₂Bd q (hSub2 hq) hq0) 2
          linarith only [h1, h2])
        rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p (by linarith only [hs])] at hMono
        linarith only [hMono]
      have hSplit : E (2 * s) = E s + ∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q := by
        dsimp only [E]
        have hU1 := setIntegral_union (disjoint_sdiff_self_right : Disjoint (Metric.ball p s) (Metric.ball p (2 * s) \ Metric.ball p s))
          (measurableSet_ball.diff measurableSet_ball)
          (hGIntPad.mono_set (Metric.ball_subset_ball (by linarith only [hs, h2s])))
          (hGIntPad.mono_set (diff_subset.trans (Metric.ball_subset_ball h2s)))
        rw [Set.union_diff_cancel (Metric.ball_subset_ball (by linarith only [hs]))] at hU1
        exact hU1
      have hAnn : E s ≤ K_c * (E (2 * s) - E s) + ((4 * (1 + lam⁻¹) / min 1 lam) * 32 * M_f ^ 2) * s ^ 2 := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_left hcPoin (by positivity : 0 ≤ (360 * max 1 Lam / min 1 lam) / s ^ 2))
          (mul_le_mul_of_nonneg_left hFInt (by positivity : 0 ≤ 4 * (1 + lam⁻¹) / min 1 lam))
        have hSimp1 : (360 * max 1 Lam / min 1 lam) / s ^ 2 * (6400 * s ^ 2 * ∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q) =
            K_c * (E (2 * s) - E s) := by
          dsimp only [K_c]
          rw [show (∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q) = E (2 * s) - E s by linarith only [hSplit]]
          field_simp [hs.ne']
        have hSimp2 : (4 * (1 + lam⁻¹) / min 1 lam) * (32 * M_f ^ 2 * s ^ 2) =
            ((4 * (1 + lam⁻¹) / min 1 lam) * 32 * M_f ^ 2) * s ^ 2 := by ring
        linarith only [hCacc, h1, hSimp1, hSimp2]
      have hComb : (1 + K_c) * E s ≤ K_c * E (2 * s) + ((4 * (1 + lam⁻¹) / min 1 lam) * 32 * M_f ^ 2) * s ^ 2 := by
        linarith only [hAnn]
      have hDiv := div_le_div_of_nonneg_right hComb (by linarith only [hKcPos] : 0 ≤ 1 + K_c)
      rw [mul_div_cancel_left₀ _ (by linarith only [hKcPos] : (1 + K_c) ≠ 0), add_div] at hDiv
      refine hDiv.trans_eq ?_
      dsimp only [θ, B_f, splitWidmanRhsCoeff]; ring
    -- Step 2: Exact 5-line inhomogeneous dyadic induction!
    -- `E(R_pad / 2^k) ≤ θ^k * E(R_pad) + (θ^k - (1/4)^k) * B_f * R_pad²`!
    have hDyadic (k : ℕ) : E (R_pad / (2 : ℝ) ^ k) ≤ θ ^ k * E R_pad + (θ ^ k - (1 / 4 : ℝ) ^ k) * B_f * R_pad ^ 2 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have hStep := hHole (R_pad / (2 : ℝ) ^ (k + 1)) (div_pos hRpad hPowPos) (by
          rw [pow_succ, show 2 * (R_pad / ((2 : ℝ) ^ k * 2)) = R_pad / (2 : ℝ) ^ k by field_simp]
          exact div_le_self hRpad.le (one_le_pow₀ one_le_two))
        rw [pow_succ, show 2 * (R_pad / ((2 : ℝ) ^ k * 2)) = R_pad / (2 : ℝ) ^ k by field_simp] at hStep
        have hSqPow : (R_pad / ((2 : ℝ) ^ k * 2)) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k * R_pad ^ 2 := by
          rw [div_pow, mul_pow, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
            one_div_pow]; ring
        rw [hSqPow] at hStep
        have hMul := mul_le_mul_of_nonneg_left ih hθPos.le
        have hKey : (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k ≤ (θ - 1 / 4) * (1 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith only [hθGeHalf]) (by positivity)
        have hTerm := mul_le_mul_of_nonneg_right hKey (mul_nonneg hBfNN (sq_nonneg R_pad))
        have hExp : θ ^ (k + 1) = θ * θ ^ k := pow_succ' θ k
        have hExp4 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := pow_succ' (1 / 4 : ℝ) k
        have hAlg1 : θ * (θ ^ k * E R_pad + (θ ^ k - (1 / 4 : ℝ) ^ k) * B_f * R_pad ^ 2) +
            (θ - 1 / 4) * (1 / 4 : ℝ) ^ k * (B_f * R_pad ^ 2) =
            (θ * θ ^ k) * E R_pad + (θ * θ ^ k - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) * B_f * R_pad ^ 2 := by ring
        have hAlg2 : B_f * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k * R_pad ^ 2) =
            (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k * (B_f * R_pad ^ 2) := by ring
        rw [pow_succ (2 : ℝ) k, hExp, hExp4]
        linarith only [hStep, hMul, hTerm, hAlg1, hAlg2]
    -- Step 3: Continuous decay `E(r) ≤ 2^β * R_pad^(-β) * E_eff * r^β`!
    have hDecay : E r ≤ (2 : ℝ) ^ β * R_pad ^ (-β) * E_eff * r ^ β := by
      let x : ℝ := Real.log (R_pad / r) / Real.log 2
      have hRatioGe1 : 1 ≤ R_pad / r := (one_le_div hr).mpr hrLe
      have hxNN : 0 ≤ x := div_nonneg (Real.log_nonneg hRatioGe1) hLog2Pos.le
      let k : ℕ := Nat.floor x
      have hkLe : (k : ℝ) ≤ x := Nat.floor_le hxNN
      have hxLt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2kLe : (2 : ℝ) ^ k ≤ R_pad / r := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
        exact (Real.exp_le_exp.mpr (by have := (le_div_iff₀ hLog2Pos).mp hkLe; linarith only [this])).trans_eq
          (Real.exp_log (div_pos hRpad hr))
      have h2k1Gt : R_pad / r < (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
        exact (Real.exp_log (div_pos hRpad hr)).symm.trans_lt (Real.exp_lt_exp.mpr (by
          have := (div_lt_iff₀ hLog2Pos).mp hxLt; push_cast; linarith only [this]))
      have hrLeDyad : r ≤ R_pad / (2 : ℝ) ^ k :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr (by have := (le_div_iff₀ hr).mp h2kLe; linarith only [this])
      have hDyadLeRpad : R_pad / (2 : ℝ) ^ k ≤ R_pad := div_le_self hRpad.le (one_le_pow₀ one_le_two)
      have hθkEq : θ ^ k = ((2 : ℝ) ^ k) ^ (-β) := by
        rw [← hTwoPowβ, ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) k, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hInv2kLe : ((2 : ℝ) ^ k)⁻¹ ≤ 2 * (r / R_pad) := by
        have h1 : R_pad / (2 : ℝ) ^ (k + 1) < r := (div_lt_iff₀ (by positivity)).mpr (by
          have := (div_lt_iff₀ hr).mp h2k1Gt; linarith only [this])
        rw [pow_succ] at h1
        have h2 : R_pad / (2 : ℝ) ^ k < 2 * r :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr (by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k * 2)).mp h1; linarith only [this])
        have h3 : ((2 : ℝ) ^ k)⁻¹ < 2 * (r / R_pad) := by
          rw [inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
          have h4 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h2
          rw [show 2 * (r / R_pad) * (2 : ℝ) ^ k = (2 * r * (2 : ℝ) ^ k) / R_pad by ring, lt_div_iff₀ hRpad]
          linarith only [h4]
        exact h3.le
      have hθkLe : θ ^ k ≤ (2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β := by
        rw [hθkEq, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        have h1 : (((2 : ℝ) ^ k)⁻¹) ^ β ≤ (2 * (r / R_pad)) ^ β := Real.rpow_le_rpow (by positivity) hInv2kLe hβPos.le
        have h2 : (2 * (r / R_pad)) ^ β = (2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β := by
          rw [Real.mul_rpow zero_le_two (div_nonneg hr.le hRpad.le), Real.div_rpow hr.le hRpad.le,
            div_eq_mul_inv, ← Real.rpow_neg hRpad.le]; ring
        exact h1.trans_eq h2
      have hDyadEff : E (R_pad / (2 : ℝ) ^ k) ≤ θ ^ k * E_eff := by
        have h1 := hDyadic k
        have h2 : θ ^ k * E R_pad ≤ θ ^ k * E_tot := mul_le_mul_of_nonneg_left (hEnergy p hp) (pow_nonneg hθPos.le k)
        have h3 : (θ ^ k - (1 / 4 : ℝ) ^ k) * B_f * R_pad ^ 2 ≤ θ ^ k * B_f * R_pad ^ 2 := by
          have h4 : 0 ≤ (1 / 4 : ℝ) ^ k * B_f * R_pad ^ 2 := by positivity
          linarith only [h4]
        dsimp only [E_eff]; linarith only [h1, h2, h3]
      calc E r ≤ E (R_pad / (2 : ℝ) ^ k) := hEMono hrLeDyad hDyadLeRpad
        _ ≤ θ ^ k * E_eff := hDyadEff
        _ ≤ ((2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β) * E_eff := mul_le_mul_of_nonneg_right hθkLe hEeffNN
        _ = (2 : ℝ) ^ β * R_pad ^ (-β) * E_eff * r ^ β := by ring
    -- Step 4: Apply `splitPlane_rect_poincare_2d` on `Metric.ball p r`!
    have hBallEq : Metric.ball p r = Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r) := by
      ext q; simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, Set.mem_prod, Set.mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hClosEq : Icc (p.1 - r) (p.1 + r) ×ˢ Icc (p.2 - r) (p.2 + r) ⊆ Ω := fun q hq =>
      hPadSub p hp (Metric.closedBall_subset_closedBall hrLe (by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
        exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩))
    have hPoin := splitPlane_rect_poincare_2d hΩ (a₁ := p.1 - r) (a₂ := p.1 + r) (b₁ := p.2 - r) (b₂ := p.2 + r)
      (by linarith only [hr]) (by linarith only [hr]) hMw hClosEq hwCont hwCD1 hwGradBd hgtEq hgyEq
    dsimp only at hPoin
    rw [← hBallEq, volume_real_sqBall p hr, show (p.1 + r) - (p.1 - r) = 2 * r by ring,
      show (p.2 + r) - (p.2 - r) = 2 * r by ring, max_self] at hPoin
    have hAvgEq : (4 * r ^ 2)⁻¹ * (∫ q in Metric.ball p r, w q) = sqBallAvg w p r := rfl
    rw [hAvgEq] at hPoin
    have hEnNN : 0 ≤ E r := setIntegral_nonneg measurableSet_ball fun _ _ => by dsimp only [G]; positivity
    have hPoin' : (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2) ≤ 8 * r ^ 2 * E r := by
      have h4 : (2 * r) ^ 2 * E r = 4 * r ^ 2 * E r := by ring
      rw [h4] at hPoin; nlinarith only [hPoin, sq_nonneg r, hEnNN]
    have hPowSplit : r ^ (2 + β) = r ^ 2 * r ^ β := by rw [Real.rpow_add hr, Real.rpow_two]
    calc (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2)
        ≤ 8 * r ^ 2 * E r := hPoin'
      _ ≤ 8 * r ^ 2 * ((2 : ℝ) ^ β * R_pad ^ (-β) * E_eff * r ^ β) := mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ = K * (r ^ 2 * r ^ β) := by dsimp only [K]; ring
      _ = K * r ^ (2 + β) := by rw [← hPowSplit]
  -- Step 5: Apply `campanato_holder_embedding` and identify `w_rep = w` on `U` by continuity!
  have hwLp : ∀ p ∈ U, MemLp w 2 (volume.restrict (Metric.ball p R_pad)) := fun p hp => by
    have hCont := hwCont.mono (hPadSub p hp)
    obtain ⟨M, hM⟩ := ((isCompact_closedBall p R_pad).image_of_continuousOn hCont.norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p R_pad)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    refine MemLp.of_bound ((hCont.aestronglyMeasurable measurableSet_closedBall).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)) (max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
    exact (hM ⟨q, Metric.ball_subset_closedBall hq, rfl⟩).trans (le_max_left M 0)
  obtain ⟨w_rep, hRepCont, _, hRepHold, hRepAE⟩ := campanato_holder_embedding hU hRpad hβPos hKNN hwLp hCamp
  have hUsubΩ : U ⊆ Ω := fun p hp => hPadSub p hp (Metric.mem_closedBall_self hRpad.le)
  have hRepEq : ∀ p ∈ U, w p = w_rep p := fun p hp => by
    by_contra hNe
    have hDiffPos : 0 < |w p - w_rep p| := abs_pos.mpr (sub_ne_zero.mpr hNe)
    have hDiffCont : ContinuousOn (fun q => w q - w_rep q) U := (hwCont.mono hUsubΩ).sub hRepCont
    obtain ⟨δ₁, hδ₁Pos, hBallU⟩ := Metric.isOpen_iff.mp hU p hp
    obtain ⟨δ₂, hδ₂Pos, hClose⟩ := Metric.continuousWithinAt_iff.mp (hDiffCont p hp) (|w p - w_rep p| / 2) (half_pos hDiffPos)
    let δ : ℝ := min δ₁ δ₂
    have hδPos : 0 < δ := lt_min hδ₁Pos hδ₂Pos
    have hSubNull : Metric.ball p δ ⊆ {q | ¬w q = w_rep q} ∩ U := fun q hq => by
      have hqU : q ∈ U := hBallU (Metric.ball_subset_ball (min_le_left _ _) hq)
      have hqClose : |(w q - w_rep q) - (w p - w_rep p)| < |w p - w_rep p| / 2 := by
        simpa only [Real.dist_eq] using hClose hqU (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
      have hNeQ : w q ≠ w_rep q := by
        intro hEq; rw [hEq, sub_self, zero_sub, abs_neg] at hqClose; linarith only [hqClose, hDiffPos]
      exact ⟨hNeQ, hqU⟩
    have hZero : volume (Metric.ball p δ) = 0 := by
      have hAE : ∀ᵐ q ∂volume.restrict U, w q = w_rep q := hRepAE
      rw [ae_iff, Measure.restrict_apply' hU.measurableSet] at hAE
      exact measure_mono_null hSubNull hAE
    have hVolReal0 : volume.real (Metric.ball p δ) = 0 := by rw [Measure.real, hZero, ENNReal.toReal_zero]
    rw [volume_real_sqBall p hδPos] at hVolReal0
    linarith only [hVolReal0, show (0 : ℝ) < 4 * δ ^ 2 by positivity]
  refine ⟨hαPos, hαLeHalf, hCNN, hBfNN, fun p hp q hq hDist => ?_⟩
  rw [hRepEq p hp, hRepEq q hq]
  have h1 := hRepHold p hp q hq hDist
  have hβHalf : β / 2 = α := by dsimp only [β]; ring
  rw [hβHalf] at h1
  refine h1.trans_eq ?_
  have hSqrtK : Real.sqrt K = Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * R_pad ^ (-α) * Real.sqrt E_eff := by
    have hEq1 : K = (8 * (2 : ℝ) ^ (2 * α)) * (R_pad ^ (-α)) ^ 2 * E_eff := by
      dsimp only [K, β]
      rw [← Real.rpow_natCast (R_pad ^ (-α)) 2, ← Real.rpow_mul hRpad.le]
      have hExp : -(2 * α) = -α * ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [hExp]
    rw [hEq1, Real.sqrt_mul (mul_nonneg (by positivity) (sq_nonneg _)),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hRpad.le _)]
  dsimp only [C, splitWidmanConst, E_eff]
  change ((6 * (2 : ℝ) ^ α) / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt K * dist p q ^ α =
    ((6 * (2 : ℝ) ^ α) / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) *
      Real.sqrt (E_tot + B_f * R_pad ^ 2) * (dist p q / R_pad) ^ α
  rw [hSqrtK, Real.div_rpow dist_nonneg hRpad.le, div_eq_mul_inv (dist p q ^ α), ← Real.rpow_neg hRpad.le]
  ring

/-! ### Part 3: Pure Tangential (`e = (0, 1)`) Difference-Quotient Schauder Upgrade -/

private lemma tangential_vertFTC {Ω : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {R h : ℝ}
    (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {g g_y : ℝ × ℝ → ℝ} (hgyCont : ContinuousOn g_y Ω)
    (hgDeriv : ∀ p ∈ Ω, HasDerivAt (fun s => g (p.1, s)) (g_y p) p.2)
    (hh0 : h ≠ 0) (hhSmall : |h| < R / 4) {p : ℝ × ℝ} (hp : p ∈ Metric.ball p₀ (3 * R / 4)) :
    let e : ℝ × ℝ := (0, 1)
    (g (p + h • e) - g p) / h = ∫ s in (0 : ℝ)..1, g_y (p + (s * h) • e) := by
  intro e
  have hSegIn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p + (s * h) • e ∈ Ω := by
    refine hClosSub ?_
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp
    have hDist : dist (p + (s * h) • e) p = |s * h| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
    have hSH : |s * h| ≤ |h| := by
      rw [abs_mul, abs_of_nonneg hs.1]; exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)).trans_eq (one_mul _)
    exact le_of_lt (calc dist (p + (s * h) • e) p₀ ≤ dist (p + (s * h) • e) p + dist p p₀ := dist_triangle _ _ _
      _ < |h| + 3 * R / 4 := by linarith only [hDist, hSH, hp]
      _ ≤ R := by linarith only [hhSmall])
  have hDer (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun τ => g (p + (τ * h) • e)) (h * g_y (p + (s * h) • e)) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hMem := hSegIn s hs
    have h1 := hgDeriv (p + (s * h) • e) hMem
    have hPt1 : (p + (s * h) • e).1 = p.1 := by simp [e]
    have hPt2 : (p + (s * h) • e).2 = p.2 + s * h := by simp [e]
    rw [hPt1, hPt2] at h1
    have h2 : HasDerivAt (fun τ : ℝ => p.2 + τ * h) h s := by
      simpa using ((hasDerivAt_id s).mul_const h).const_add p.2
    have hC : HasDerivAt ((fun y => g (p.1, y)) ∘ (fun τ => p.2 + τ * h)) (g_y (p + (s * h) • e) * h) s :=
      h1.comp s h2
    have hFunEq : ((fun y => g (p.1, y)) ∘ (fun τ => p.2 + τ * h)) = (fun τ => g (p + (τ * h) • e)) := by
      funext τ; dsimp only [Function.comp_apply]; apply congr_arg g; ext <;> simp [e]
    rw [hFunEq, mul_comm] at hC
    exact hC
  have hCont : ContinuousOn (fun s => h * g_y (p + (s * h) • e)) (Icc 0 1) :=
    continuousOn_const.mul (hgyCont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn hSegIn)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hDer
    (hCont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul, one_mul, zero_mul, zero_smul, add_zero] at hFTC
  have hQ := congr_arg (· / h) hFTC
  rw [mul_div_cancel_left₀ _ hh0] at hQ; exact hQ.symm

private lemma tangential_diffQuotient_bounds {Ω : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {R α M_g H_g h : ℝ}
    (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {g g_y : ℝ × ℝ → ℝ} (hgyCont : ContinuousOn g_y Ω)
    (hgDeriv : ∀ p ∈ Ω, HasDerivAt (fun s => g (p.1, s)) (g_y p) p.2)
    (hgyBd : ∀ p ∈ Ω, |g_y p| ≤ M_g) (hgyHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |g_y p - g_y q| ≤ H_g * dist p q ^ α)
    (hh0 : h ≠ 0) (hhSmall : |h| < R / 4) :
    let e : ℝ × ℝ := (0, 1)
    let B3 : Set (ℝ × ℝ) := Metric.ball p₀ (3 * R / 4)
    (∀ p ∈ B3, |(g (p + h • e) - g p) / h| ≤ M_g) ∧
    (∀ p ∈ B3, ∀ q ∈ B3, |(g (p + h • e) - g p) / h - (g (q + h • e) - g q) / h| ≤ H_g * dist p q ^ α) := by
  intro e B3
  have hSegIn {p : ℝ × ℝ} (hp : p ∈ B3) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p + (s * h) • e ∈ Ω := by
    refine hClosSub ?_; rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp
    have hDist : dist (p + (s * h) • e) p = |s * h| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
    have hSH : |s * h| ≤ |h| := by rw [abs_mul, abs_of_nonneg hs.1]; exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)).trans_eq (one_mul _)
    exact le_of_lt (calc dist (p + (s * h) • e) p₀ ≤ dist (p + (s * h) • e) p + dist p p₀ := dist_triangle _ _ _
      _ < |h| + 3 * R / 4 := by linarith only [hDist, hSH, hp]
      _ ≤ R := by linarith only [hhSmall])
  constructor
  · intro p hp
    rw [tangential_vertFTC hClosSub hgyCont hgDeriv hh0 hhSmall hp]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hI : IntervalIntegrable (fun s => g_y (p + (s * h) • e)) volume 0 1 :=
      (hgyCont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn (hSegIn hp)).intervalIntegrable_of_Icc zero_le_one
    have hM := intervalIntegral.integral_mono_on zero_le_one hI.abs (intervalIntegrable_const (μ := volume) (c := M_g))
      fun s hs => hgyBd _ (hSegIn hp s hs)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hM
  · intro p hp q hq
    rw [tangential_vertFTC hClosSub hgyCont hgDeriv hh0 hhSmall hp,
      tangential_vertFTC hClosSub hgyCont hgDeriv hh0 hhSmall hq]
    have hIp : IntervalIntegrable (fun s => g_y (p + (s * h) • e)) volume 0 1 :=
      (hgyCont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn (hSegIn hp)).intervalIntegrable_of_Icc zero_le_one
    have hIq : IntervalIntegrable (fun s => g_y (q + (s * h) • e)) volume 0 1 :=
      (hgyCont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn (hSegIn hq)).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub hIp hIq]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hMono := intervalIntegral.integral_mono_on zero_le_one (hIp.sub hIq).abs
      (intervalIntegrable_const (μ := volume) (c := H_g * dist p q ^ α)) fun s hs => by
        have hD : dist (p + (s * h) • e) (q + (s * h) • e) = dist p q := dist_add_right _ _ _
        simpa only [hD] using hgyHold _ (hSegIn hp s hs) _ (hSegIn hq s hs)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hMono

set_option maxHeartbeats 1600000 in
private lemma tangential_diffQuotient_weakPDE {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {R h : ℝ} (hR : 0 < R) (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    (hh0 : h ≠ 0) (hhSmall : |h| < R / 4)
    {a f₂ w : ℝ × ℝ → ℝ} (haCont : ContinuousOn a Ω) (hf₂Cont : ContinuousOn f₂ Ω)
    (hwCD1 : ContDiffOn ℝ 1 w Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a (fun _ => 0) f₂ w
      (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1))) :
    let e : ℝ × ℝ := (0, 1)
    let B3 : Set (ℝ × ℝ) := Metric.ball p₀ (3 * R / 4)
    let v_h : ℝ × ℝ → ℝ := fun p => (w (p + h • e) - w p) / h
    let a_h : ℝ × ℝ → ℝ := fun p => a (p + h • e)
    let f₂_h : ℝ × ℝ → ℝ := fun p => (f₂ (p + h • e) - f₂ p) / h - ((a (p + h • e) - a p) / h) * fderiv ℝ w p (0, 1)
    ContDiffOn ℝ 1 v_h B3 ∧
    (∀ p ∈ B3, ∀ v : ℝ × ℝ, fderiv ℝ v_h p v = (fderiv ℝ w (p + h • e) v - fderiv ℝ w p v) / h) ∧
    IsWeakDivEllipticRHS B3 a_h (fun _ => 0) f₂_h v_h
      (fun p => fderiv ℝ v_h p (1, 0)) (fun p => fderiv ℝ v_h p (0, 1)) := by
  intro e B3 v_h a_h f₂_h
  have hShiftIn (p : ℝ × ℝ) (hp : p ∈ B3) : p + h • e ∈ Ω := by
    refine hClosSub ?_; rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp
    have hDist : dist (p + h • e) p = |h| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
    exact le_of_lt (calc dist (p + h • e) p₀ ≤ dist (p + h • e) p + dist p p₀ := dist_triangle _ _ _
      _ < |h| + 3 * R / 4 := by linarith only [hDist, hp]
      _ ≤ R := by linarith only [hhSmall])
  have hB3SubΩ : B3 ⊆ Ω := (Metric.ball_subset_ball (by linarith only [hR])).trans (Metric.ball_subset_closedBall.trans hClosSub)
  have hvhCD1 : ContDiffOn ℝ 1 v_h B3 :=
    ((hwCD1.comp (contDiffOn_id.add contDiffOn_const) hShiftIn).sub (hwCD1.mono hB3SubΩ)).div_const h
  have hvhFderiv (p : ℝ × ℝ) (hp : p ∈ B3) (v : ℝ × ℝ) :
      fderiv ℝ v_h p v = (fderiv ℝ w (p + h • e) v - fderiv ℝ w p v) / h := by
    have h1 := ((hwCD1.contDiffAt (hΩ.mem_nhds (hShiftIn p hp))).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := ((hwCD1.contDiffAt (hΩ.mem_nhds (hB3SubΩ hp))).differentiableAt one_ne_zero).hasFDerivAt
    have hS : HasFDerivAt (fun q => q + h • e) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
      convert (hasFDerivAt_id (𝕜 := ℝ) p).add (hasFDerivAt_const (h • e) p) using 1
      · rfl
      · simp
    have hC := (((h1.comp p hS).sub h2).mul_const h⁻¹).fderiv
    have hFunEq : v_h = (fun y => ((w ∘ fun q => q + h • e) - w) y * h⁻¹) := by
      funext q; dsimp only [v_h, Function.comp_apply, Pi.sub_apply]; rw [div_eq_mul_inv]
    rw [hFunEq, hC]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨hvhCD1, hvhFderiv, ?_⟩
  have hMemLpOfCont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g B3) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ B3) :
      MemLp g 2 (volume.restrict K) := by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg.mono hKS).norm).bddAbove
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine MemLp.of_bound ((hg.mono hKS).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    exact (hM ⟨q, hq, rfl⟩).trans (le_max_left M 0)
  have hvtC : ContinuousOn (fun p => fderiv ℝ v_h p (1, 0)) B3 :=
    (hvhCD1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have hvyC : ContinuousOn (fun p => fderiv ℝ v_h p (0, 1)) B3 :=
    (hvhCD1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have hIntComp {g φ : ℝ × ℝ → ℝ} (hg : ContinuousOn g Ω) (hφC : Continuous φ) (hφComp : HasCompactSupport φ)
      (hφSub : tsupport φ ⊆ Ω) : Integrable (fun p => g p * φ p) volume := by
    have hOn : IntegrableOn (fun p => g p * φ p) (tsupport φ) :=
      ((hg.mono hφSub).mul hφC.continuousOn).integrableOn_compact hφComp.isCompact
    refine ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hShiftTest {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ B3) :
      let ψ_s : ℝ × ℝ → ℝ := fun p => ψ (p - h • e)
      ContDiff ℝ (⊤ : ℕ∞) ψ_s ∧ HasCompactSupport ψ_s ∧ tsupport ψ_s ⊆ Ω ∧
      ∀ p v, fderiv ℝ ψ_s p v = fderiv ℝ ψ (p - h • e) v := by
    intro ψ_s
    have hImgComp : IsCompact ((fun p => p + h • e) '' tsupport ψ) :=
      hComp.isCompact.image (continuous_id.add continuous_const)
    have hSuppImg : tsupport ψ_s ⊆ (fun p => p + h • e) '' tsupport ψ :=
      closure_minimal (fun p hp => ⟨p - h • e, subset_tsupport ψ hp, sub_add_cancel p (h • e)⟩) hImgComp.isClosed
    refine ⟨hψ.comp (contDiff_id.sub contDiff_const), hImgComp.of_isClosed_subset (isClosed_tsupport _) hSuppImg,
      fun p hp => by rcases hSuppImg hp with ⟨q, hq, rfl⟩; exact hShiftIn q (hSub hq), fun p v => ?_⟩
    have hd1 := (hψ.differentiable (by simp) (p - h • e)).hasFDerivAt
    have hd2 : HasFDerivAt (fun q => q - h • e) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
      convert (hasFDerivAt_id (𝕜 := ℝ) p).sub (hasFDerivAt_const (h • e) p) using 1
      · rfl
      · simp
    change fderiv ℝ (ψ ∘ fun q => q - h • e) p v = _
    rw [(hd1.comp p hd2).fderiv]; simp
  have hWeakDir (v : ℝ × ℝ) (hV : v = (1, 0) ∨ v = (0, 1)) {ψ : ℝ × ℝ → ℝ}
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ B3) :
      (∫ p : ℝ × ℝ, fderiv ℝ v_h p v * ψ p) = -(∫ p : ℝ × ℝ, v_h p * fderiv ℝ ψ p v) := by
    obtain ⟨hψsCD, hψsComp, hψsSub, hψsFD⟩ := hShiftTest hψ hComp hSub
    have hW1 : (∫ p, fderiv ℝ w p v * ψ p) = -(∫ p, w p * fderiv ℝ ψ p v) := by
      rcases hV with rfl | rfl
      · exact hPDE.weak_dt ψ hψ hComp (hSub.trans hB3SubΩ)
      · exact hPDE.weak_dy ψ hψ hComp (hSub.trans hB3SubΩ)
    have hW2 : (∫ p, fderiv ℝ w p v * ψ (p - h • e)) = -(∫ p, w p * fderiv ℝ (fun q => ψ (q - h • e)) p v) := by
      rcases hV with rfl | rfl
      · exact hPDE.weak_dt _ hψsCD hψsComp hψsSub
      · exact hPDE.weak_dy _ hψsCD hψsComp hψsSub
    have hShift1 : (∫ p, fderiv ℝ w (p + h • e) v * ψ p) = ∫ p, fderiv ℝ w p v * ψ (p - h • e) := by
      simpa [add_sub_cancel_right] using MeasureTheory.integral_add_right_eq_self
        (fun p : ℝ × ℝ => fderiv ℝ w p v * ψ (p - h • e)) (h • e) (μ := volume)
    have hShift2 : (∫ p, w (p + h • e) * fderiv ℝ ψ p v) = ∫ p, w p * fderiv ℝ (fun q => ψ (q - h • e)) p v := by
      have h1 := MeasureTheory.integral_add_right_eq_self
        (fun p : ℝ × ℝ => w p * fderiv ℝ ψ (p - h • e) v) (h • e) (μ := volume)
      simp only [add_sub_cancel_right] at h1
      exact h1.trans (congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψsFD]))
    have hwtCΩ : ContinuousOn (fun p => fderiv ℝ w p v) Ω :=
      (hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := v))
    have hI1 : Integrable (fun p => fderiv ℝ w (p + h • e) v * ψ p) volume := by
      have h1 := (hIntComp hwtCΩ (hψsCD.continuous) hψsComp hψsSub).comp_add_right (h • e)
      simpa [add_sub_cancel_right] using h1
    have hI2 : Integrable (fun p => fderiv ℝ w p v * ψ p) volume :=
      hIntComp hwtCΩ hψ.continuous hComp (hSub.trans hB3SubΩ)
    have hψvC : Continuous (fun p => fderiv ℝ ψ p v) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψvComp : HasCompactSupport (fun p => fderiv ℝ ψ p v) :=
      (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero
    have hψvSub : tsupport (fun p => fderiv ℝ ψ p v) ⊆ B3 :=
      (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans
        ((tsupport_fderiv_subset ℝ).trans hSub)
    have hψsvC : Continuous (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p v) :=
      (hψsCD.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψsvComp : HasCompactSupport (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p v) :=
      (hψsComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero
    have hψsvSub : tsupport (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p v) ⊆ Ω :=
      (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans
        ((tsupport_fderiv_subset ℝ).trans hψsSub)
    have hJ1 : Integrable (fun p => w (p + h • e) * fderiv ℝ ψ p v) volume := by
      have h1 := (hIntComp hwCD1.continuousOn hψsvC hψsvComp hψsvSub).comp_add_right (h • e)
      simpa [hψsFD, add_sub_cancel_right] using h1
    have hJ2 : Integrable (fun p => w p * fderiv ℝ ψ p v) volume :=
      hIntComp hwCD1.continuousOn hψvC hψvComp (hψvSub.trans hB3SubΩ)
    have hL : (∫ p, fderiv ℝ v_h p v * ψ p) = h⁻¹ * ((∫ p, fderiv ℝ w (p + h • e) v * ψ p) - ∫ p, fderiv ℝ w p v * ψ p) := by
      rw [← integral_sub hI1 hI2, ← integral_const_mul]
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      by_cases hp : p ∈ B3
      · rw [hvhFderiv p hp v]; ring
      · have h0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun hT => hp (hSub hT)
        simp [h0]
    have hR : (∫ p, v_h p * fderiv ℝ ψ p v) = h⁻¹ * ((∫ p, w (p + h • e) * fderiv ℝ ψ p v) - ∫ p, w p * fderiv ℝ ψ p v) := by
      rw [← integral_sub hJ1 hJ2, ← integral_const_mul]
      refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
      dsimp only [v_h]; ring
    rw [hL, hR, hShift1, hShift2, hW1, hW2]; ring
  exact {
    w_memLp := hMemLpOfCont hvhCD1.continuousOn
    gt_memLp := hMemLpOfCont hvtC
    gy_memLp := hMemLpOfCont hvyC
    weak_dt := fun ψ h1 h2 h3 => hWeakDir (1, 0) (Or.inl rfl) h1 h2 h3
    weak_dy := fun ψ h1 h2 h3 => hWeakDir (0, 1) (Or.inr rfl) h1 h2 h3
    weak_pde := fun ψ hψ hComp hSub => by
      obtain ⟨hψsCD, hψsComp, hψsSub, hψsFD⟩ := hShiftTest hψ hComp hSub
      have hP1 := hPDE.weak_pde ψ hψ hComp (hSub.trans hB3SubΩ)
      have hP2 := hPDE.weak_pde _ hψsCD hψsComp hψsSub
      simp only [zero_mul, zero_add] at hP1 hP2 ⊢
      have hwtCΩ : ContinuousOn (fun p => fderiv ℝ w p (1, 0)) Ω :=
        (hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
      have hwyCΩ : ContinuousOn (fun p => fderiv ℝ w p (0, 1)) Ω :=
        (hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
      have hψtC : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψyC : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψtComp : HasCompactSupport (fun p => fderiv ℝ ψ p (1, 0)) := (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (1, 0)).map_zero
      have hψyComp : HasCompactSupport (fun p => fderiv ℝ ψ p (0, 1)) := (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (0, 1)).map_zero
      have hψtSub : tsupport (fun p => fderiv ℝ ψ p (1, 0)) ⊆ B3 :=
        (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans ((tsupport_fderiv_subset ℝ).trans hSub)
      have hψySub : tsupport (fun p => fderiv ℝ ψ p (0, 1)) ⊆ B3 :=
        (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans ((tsupport_fderiv_subset ℝ).trans hSub)
      have hψstC : Continuous (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p (1, 0)) := (hψsCD.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψsyC : Continuous (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p (0, 1)) := (hψsCD.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψstComp : HasCompactSupport (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p (1, 0)) := (hψsComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (1, 0)).map_zero
      have hψsyComp : HasCompactSupport (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p (0, 1)) := (hψsComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (0, 1)).map_zero
      have hψstSub : tsupport (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p (1, 0)) ⊆ Ω :=
        (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans ((tsupport_fderiv_subset ℝ).trans hψsSub)
      have hψsySub : tsupport (fun p => fderiv ℝ (fun q => ψ (q - h • e)) p (0, 1)) ⊆ Ω :=
        (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans ((tsupport_fderiv_subset ℝ).trans hψsSub)
      have hIt1 := hIntComp hwtCΩ hψtC hψtComp (hψtSub.trans hB3SubΩ)
      have hIy1 : Integrable (fun p => a p * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1)) volume :=
        hIntComp (haCont.mul hwyCΩ) hψyC hψyComp (hψySub.trans hB3SubΩ)
      have hIf1 := hIntComp hf₂Cont hψyC hψyComp (hψySub.trans hB3SubΩ)
      have hIt2 : Integrable (fun p => fderiv ℝ w (p + h • e) (1, 0) * fderiv ℝ ψ p (1, 0)) volume := by
        simpa [hψsFD, add_sub_cancel_right] using (hIntComp hwtCΩ hψstC hψstComp hψstSub).comp_add_right (h • e)
      have hIy2 : Integrable (fun p => a (p + h • e) * fderiv ℝ w (p + h • e) (0, 1) * fderiv ℝ ψ p (0, 1)) volume := by
        simpa [hψsFD, add_sub_cancel_right] using (hIntComp (haCont.mul hwyCΩ) hψsyC hψsyComp hψsySub).comp_add_right (h • e)
      have hIf2 : Integrable (fun p => f₂ (p + h • e) * fderiv ℝ ψ p (0, 1)) volume := by
        simpa [hψsFD, add_sub_cancel_right] using (hIntComp hf₂Cont hψsyC hψsyComp hψsySub).comp_add_right (h • e)
      have hIay : Integrable (fun p => a (p + h • e) * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1)) volume := by
        have haS : ContinuousOn (fun p => a (p + h • e)) B3 := haCont.comp (continuousOn_id.add continuousOn_const) hShiftIn
        have hOn : IntegrableOn (fun p => a (p + h • e) * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1)) (tsupport (fun p => fderiv ℝ ψ p (0, 1))) :=
          (((haS.mono hψySub).mul (hwyCΩ.mono (hψySub.trans hB3SubΩ))).mul hψyC.continuousOn).integrableOn_compact hψyComp.isCompact
        refine ((integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ tsupport (fun q => fderiv ℝ ψ q (0, 1))
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]; dsimp only
          have h0 : fderiv ℝ ψ p (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) hp
          rw [h0, mul_zero]
      have hShiftP2 : (∫ p, fderiv ℝ w (p + h • e) (1, 0) * fderiv ℝ ψ p (1, 0)) +
          (∫ p, a (p + h • e) * fderiv ℝ w (p + h • e) (0, 1) * fderiv ℝ ψ p (0, 1)) =
          ∫ p, f₂ (p + h • e) * fderiv ℝ ψ p (0, 1) := by
        have hIy : Integrable (fun p => a p * fderiv ℝ w p (0, 1) *
            fderiv ℝ (fun q => ψ (q - h • e)) p (0, 1)) volume :=
          hIntComp (haCont.mul hwyCΩ) hψsyC hψsyComp hψsySub
        rw [integral_add (hIntComp hwtCΩ hψstC hψstComp hψstSub) hIy] at hP2
        have s1 : (∫ p, fderiv ℝ w (p + h • e) (1, 0) * fderiv ℝ ψ p (1, 0)) =
            ∫ p, fderiv ℝ w p (1, 0) * fderiv ℝ (fun q => ψ (q - h • e)) p (1, 0) := by
          have h1 := MeasureTheory.integral_add_right_eq_self (fun p => fderiv ℝ w p (1, 0) * fderiv ℝ ψ (p - h • e) (1, 0)) (h • e) (μ := volume)
          simp only [add_sub_cancel_right] at h1
          exact h1.trans (congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψsFD]))
        have s2 : (∫ p, a (p + h • e) * fderiv ℝ w (p + h • e) (0, 1) * fderiv ℝ ψ p (0, 1)) =
            ∫ p, a p * fderiv ℝ w p (0, 1) * fderiv ℝ (fun q => ψ (q - h • e)) p (0, 1) := by
          have h1 := MeasureTheory.integral_add_right_eq_self (fun p => a p * fderiv ℝ w p (0, 1) * fderiv ℝ ψ (p - h • e) (0, 1)) (h • e) (μ := volume)
          simp only [add_sub_cancel_right] at h1
          exact h1.trans (congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψsFD]))
        have s3 : (∫ p, f₂ (p + h • e) * fderiv ℝ ψ p (0, 1)) =
            ∫ p, f₂ p * fderiv ℝ (fun q => ψ (q - h • e)) p (0, 1) := by
          have h1 := MeasureTheory.integral_add_right_eq_self (fun p => f₂ p * fderiv ℝ ψ (p - h • e) (0, 1)) (h • e) (μ := volume)
          simp only [add_sub_cancel_right] at h1
          exact h1.trans (congr_arg (MeasureTheory.integral volume) (funext fun p => by rw [hψsFD]))
        rw [s1, s2, s3]; exact hP2
      rw [integral_add hIt1 hIy1] at hP1
      have hLHS : (∫ p, (fderiv ℝ v_h p (1, 0) * fderiv ℝ ψ p (1, 0) + a_h p * fderiv ℝ v_h p (0, 1) * fderiv ℝ ψ p (0, 1))) =
          h⁻¹ * ((∫ p, fderiv ℝ w (p + h • e) (1, 0) * fderiv ℝ ψ p (1, 0)) - ∫ p, fderiv ℝ w p (1, 0) * fderiv ℝ ψ p (1, 0)) +
          h⁻¹ * ((∫ p, a (p + h • e) * fderiv ℝ w (p + h • e) (0, 1) * fderiv ℝ ψ p (0, 1)) -
            ∫ p, a (p + h • e) * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1)) := by
        have hSubT : Integrable (fun p => h⁻¹ * (fderiv ℝ w (p + h • e) (1, 0) * fderiv ℝ ψ p (1, 0) -
            fderiv ℝ w p (1, 0) * fderiv ℝ ψ p (1, 0))) volume := (hIt2.sub hIt1).const_mul h⁻¹
        have hSubY : Integrable (fun p => h⁻¹ * (a (p + h • e) * fderiv ℝ w (p + h • e) (0, 1) * fderiv ℝ ψ p (0, 1) -
            a (p + h • e) * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1))) volume := (hIy2.sub hIay).const_mul h⁻¹
        rw [← integral_sub hIt2 hIt1, ← integral_const_mul, ← integral_sub hIy2 hIay, ← integral_const_mul,
          ← integral_add hSubT hSubY]
        refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
        by_cases hp : p ∈ B3
        · rw [hvhFderiv p hp (1, 0), hvhFderiv p hp (0, 1)]; dsimp only [a_h]; ring
        · have h0t : fderiv ℝ ψ p (1, 0) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (1, 0)) fun hT => hp (hψtSub hT)
          have h0y : fderiv ℝ ψ p (0, 1) = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q (0, 1)) fun hT => hp (hψySub hT)
          simp [h0t, h0y]
      have hRHS : (∫ p, f₂_h p * fderiv ℝ ψ p (0, 1)) =
          h⁻¹ * ((∫ p, f₂ (p + h • e) * fderiv ℝ ψ p (0, 1)) - ∫ p, f₂ p * fderiv ℝ ψ p (0, 1)) -
          h⁻¹ * ((∫ p, a (p + h • e) * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1)) -
            ∫ p, a p * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1)) := by
        have hSubF : Integrable (fun p => h⁻¹ * (f₂ (p + h • e) * fderiv ℝ ψ p (0, 1) -
            f₂ p * fderiv ℝ ψ p (0, 1))) volume := (hIf2.sub hIf1).const_mul h⁻¹
        have hSubA : Integrable (fun p => h⁻¹ * (a (p + h • e) * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1) -
            a p * fderiv ℝ w p (0, 1) * fderiv ℝ ψ p (0, 1))) volume := (hIay.sub hIy1).const_mul h⁻¹
        rw [← integral_sub hIf2 hIf1, ← integral_const_mul, ← integral_sub hIay hIy1, ← integral_const_mul,
          ← integral_sub hSubF hSubA]
        refine congr_arg (MeasureTheory.integral volume) (funext fun p => ?_)
        dsimp only [f₂_h]; ring
      rw [hLHS, hRHS]
      linear_combination h⁻¹ * (hShiftP2 - hP1)
  }

set_option maxHeartbeats 400000 in
/-- **Tangential (`e = (0, 1)`) Difference-Quotient Schauder Upgrade**:
for a `C^{1, α}` solution `w` of `div(diag(1, a) ∇w) = ∂_y f₂` on `Ω ⊇ closedBall p₀ R`, assuming
ONLY that `a` and `f₂` are `C^{0, α}` on `Ω` and admit `C^{0, α}` **tangential `y`-derivatives**
`a_y, f₂_y` (NO `t`-differentiability of `a` or `f₂` required!), `w_y := fun p => fderiv ℝ w p (0, 1)`
is `ContDiffOn ℝ 1` on `Metric.ball p₀ (R / 2)` with uniform `C^{0, α/2}` bounds on `w_{yt}, w_{yy}`! -/
theorem tangential_diffQuotient_schauder_step {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {R lam Lam α M_a H_a0 H_a M_f H_f M_w H_w : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hαPos : 0 < α) (hαLt : α < 2)
    (hMa : 0 ≤ M_a) (hHa0 : 0 ≤ H_a0) (hHa : 0 ≤ H_a) (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f)
    (hMw : 0 ≤ M_w) (hHw : 0 ≤ H_w)
    (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {a a_y f₂ f₂_y w : ℝ × ℝ → ℝ}
    (haCont : ContinuousOn a Ω) (hf₂Cont : ContinuousOn f₂ Ω)
    (hayCont : ContinuousOn a_y Ω) (hf₂yCont : ContinuousOn f₂_y Ω)
    (hwCD1 : ContDiffOn ℝ 1 w Ω)
    (haGe : ∀ p ∈ Ω, lam ≤ a p) (haLe : ∀ p ∈ Ω, a p ≤ Lam)
    (haHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |a p - a q| ≤ H_a0 * dist p q ^ α)
    (haDerivY : ∀ p ∈ Ω, HasDerivAt (fun s => a (p.1, s)) (a_y p) p.2)
    (hayBd : ∀ p ∈ Ω, |a_y p| ≤ M_a)
    (hayHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |a_y p - a_y q| ≤ H_a * dist p q ^ α)
    (hf₂DerivY : ∀ p ∈ Ω, HasDerivAt (fun s => f₂ (p.1, s)) (f₂_y p) p.2)
    (hf₂yBd : ∀ p ∈ Ω, |f₂_y p| ≤ M_f)
    (hf₂yHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |f₂_y p - f₂_y q| ≤ H_f * dist p q ^ α)
    (hwDerBd : ∀ p ∈ Ω, |fderiv ℝ w p (1, 0)| ≤ M_w ∧ |fderiv ℝ w p (0, 1)| ≤ M_w)
    (hwDerHold : ∀ p ∈ Ω, ∀ q ∈ Ω,
      |fderiv ℝ w p (1, 0) - fderiv ℝ w q (1, 0)| ≤ H_w * dist p q ^ α ∧
      |fderiv ℝ w p (0, 1) - fderiv ℝ w q (0, 1)| ≤ H_w * dist p q ^ α)
    (hPDE : IsWeakDivEllipticRHS Ω a (fun _ => 0) f₂ w
      (fun p => fderiv ℝ w p (1, 0)) (fun p => fderiv ℝ w p (0, 1))) :
    let H_rhs : ℝ := H_f + M_a * H_w + H_a * M_w
    let E_dq : ℝ :=
      (80 * max 1 Lam / min 1 lam) * 16 * M_w ^ 2 +
      (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * R ^ 2 * (M_a * M_w + M_f) ^ 2)
    let C_S : ℝ := schauderConst lam Lam α H_a0 H_rhs (R / 8) E_dq
    let w_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ w p (0, 1)
    0 ≤ C_S ∧
    ContDiffOn ℝ 1 w_y (Metric.ball p₀ (R / 2)) ∧
    (∀ p ∈ Metric.ball p₀ (R / 2), |fderiv ℝ w_y p (1, 0)| ≤ C_S ∧ |fderiv ℝ w_y p (0, 1)| ≤ C_S) ∧
    (∀ p ∈ Metric.ball p₀ (R / 2), ∀ q ∈ Metric.ball p₀ (R / 2),
      |fderiv ℝ w_y p (1, 0) - fderiv ℝ w_y q (1, 0)| ≤ C_S * dist p q ^ (α / 2) ∧
      |fderiv ℝ w_y p (0, 1) - fderiv ℝ w_y q (0, 1)| ≤ C_S * dist p q ^ (α / 2)) := by
  intro H_rhs E_dq C_S w_y
  let e : ℝ × ℝ := (0, 1)
  let U : Set (ℝ × ℝ) := Metric.ball p₀ (R / 2)
  let B3 : Set (ℝ × ℝ) := Metric.ball p₀ (3 * R / 4)
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hHrhsNN : 0 ≤ H_rhs := by dsimp only [H_rhs]; positivity
  have hEdqNN : 0 ≤ E_dq := by dsimp only [E_dq]; positivity
  -- For every `0 < |h| < R / 4`, `v_h(p) := (w(p + h•e) - w p) / h` satisfies Schauder on `U = ball p₀ (R/2)`!
  have hStepH {h : ℝ} (hh0 : h ≠ 0) (hhSmall : |h| < R / 4) :
      let v_h (p : ℝ × ℝ) : ℝ := (w (p + h • e) - w p) / h
      0 ≤ C_S ∧
      (∀ p ∈ U, |fderiv ℝ v_h p (1, 0)| ≤ C_S ∧ |fderiv ℝ v_h p (0, 1)| ≤ C_S) ∧
      (∀ p ∈ U, ∀ q ∈ U,
        |fderiv ℝ v_h p (1, 0) - fderiv ℝ v_h q (1, 0)| ≤ C_S * dist p q ^ (α / 2) ∧
        |fderiv ℝ v_h p (0, 1) - fderiv ℝ v_h q (0, 1)| ≤ C_S * dist p q ^ (α / 2)) := by
    intro v_h
    let a_h (p : ℝ × ℝ) : ℝ := a (p + h • e)
    let f₂_h (p : ℝ × ℝ) : ℝ := (f₂ (p + h • e) - f₂ p) / h - ((a (p + h • e) - a p) / h) * fderiv ℝ w p (0, 1)
    have hShiftIn (p : ℝ × ℝ) (hp : p ∈ B3) : p + h • e ∈ Ω := by
      refine hClosSub ?_; rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp
      have hDist : dist (p + h • e) p = |h| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
      exact le_of_lt (calc dist (p + h • e) p₀ ≤ dist (p + h • e) p + dist p p₀ := dist_triangle _ _ _
        _ < |h| + 3 * R / 4 := by linarith only [hDist, hp]
        _ ≤ R := by linarith only [hhSmall])
    have hB3SubΩ : B3 ⊆ Ω := (Metric.ball_subset_ball (by linarith only [hR])).trans (Metric.ball_subset_closedBall.trans hClosSub)
    obtain ⟨hvhCD1, _hvhFderiv, hPDE_h⟩ := tangential_diffQuotient_weakPDE hΩ hR hClosSub hh0 hhSmall haCont hf₂Cont hwCD1 hPDE
    obtain ⟨haDiffBd, haDiffHold⟩ := tangential_diffQuotient_bounds hClosSub hayCont haDerivY hayBd hayHold hh0 hhSmall
    obtain ⟨hfDiffBd, hfDiffHold⟩ := tangential_diffQuotient_bounds hClosSub hf₂yCont hf₂DerivY hf₂yBd hf₂yHold hh0 hhSmall
    have hvhBd (p : ℝ × ℝ) (hp : p ∈ B3) : |v_h p| ≤ M_w := by
      have hwyCont : ContinuousOn w_y Ω := (hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
      have hwDerivY : ∀ q ∈ Ω, HasDerivAt (fun s => w (q.1, s)) (w_y q) q.2 := fun q hq =>
        (((hwCD1.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
      exact (tangential_diffQuotient_bounds hClosSub hwyCont hwDerivY (fun q hq => (hwDerBd q hq).2)
        (fun q hq q' hq' => (hwDerHold q hq q' hq').2) hh0 hhSmall).1 p hp
    have hf₂hBd (p : ℝ × ℝ) (hp : p ∈ B3) : |f₂_h p| ≤ M_a * M_w + M_f := by
      dsimp only [f₂_h]
      have hT := abs_sub ((f₂ (p + h • e) - f₂ p) / h) (((a (p + h • e) - a p) / h) * fderiv ℝ w p (0, 1))
      rw [abs_mul] at hT
      have hP := mul_le_mul (haDiffBd p hp) (hwDerBd p (hB3SubΩ hp)).2 (abs_nonneg _) hMa
      linarith only [hT, hP, hfDiffBd p hp]
    have hf₂hHold (p : ℝ × ℝ) (hp : p ∈ B3) (q : ℝ × ℝ) (hq : q ∈ B3) :
        |f₂_h p - f₂_h q| ≤ H_rhs * dist p q ^ α := by
      dsimp only [f₂_h]
      have hEq : ((f₂ (p + h • e) - f₂ p) / h - ((a (p + h • e) - a p) / h) * fderiv ℝ w p (0, 1)) -
          ((f₂ (q + h • e) - f₂ q) / h - ((a (q + h • e) - a q) / h) * fderiv ℝ w q (0, 1)) =
          ((f₂ (p + h • e) - f₂ p) / h - (f₂ (q + h • e) - f₂ q) / h) -
          (((a (p + h • e) - a p) / h) * (fderiv ℝ w p (0, 1) - fderiv ℝ w q (0, 1)) +
            (((a (p + h • e) - a p) / h) - ((a (q + h • e) - a q) / h)) * fderiv ℝ w q (0, 1)) := by ring
      rw [hEq]
      have hT1 := abs_sub ((f₂ (p + h • e) - f₂ p) / h - (f₂ (q + h • e) - f₂ q) / h)
        (((a (p + h • e) - a p) / h) * (fderiv ℝ w p (0, 1) - fderiv ℝ w q (0, 1)) +
          (((a (p + h • e) - a p) / h) - ((a (q + h • e) - a q) / h)) * fderiv ℝ w q (0, 1))
      have hT2 := abs_add_le (((a (p + h • e) - a p) / h) * (fderiv ℝ w p (0, 1) - fderiv ℝ w q (0, 1)))
        ((((a (p + h • e) - a p) / h) - ((a (q + h • e) - a q) / h)) * fderiv ℝ w q (0, 1))
      rw [abs_mul, abs_mul] at hT2
      have hA := mul_le_mul (haDiffBd p hp) (hwDerHold p (hB3SubΩ hp) q (hB3SubΩ hq)).2 (abs_nonneg _) hMa
      have hB := mul_le_mul (haDiffHold p hp q hq) (hwDerBd q (hB3SubΩ hq)).2 (abs_nonneg _) (mul_nonneg hHa (Real.rpow_nonneg dist_nonneg _))
      have hF := hfDiffHold p hp q hq
      dsimp only [H_rhs]; linarith only [hT1, hT2, hA, hB, hF]
    have ha_hCont : ContinuousOn a_h B3 := haCont.comp (continuousOn_id.add continuousOn_const) hShiftIn
    have hf₂hCont : ContinuousOn f₂_h B3 :=
      (((hf₂Cont.comp (continuousOn_id.add continuousOn_const) hShiftIn).sub (hf₂Cont.mono hB3SubΩ)).div_const h).sub
        ((((haCont.comp (continuousOn_id.add continuousOn_const) hShiftIn).sub (haCont.mono hB3SubΩ)).div_const h).mul
          ((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))) |>.mono hB3SubΩ))
    -- Caccioppoli energy bound on `ball q (R/8)` for every `q ∈ U` (`closedBall q (R/4) ⊆ B3`)!
    have hEnergyH (q : ℝ × ℝ) (hq : q ∈ U) :
        (∫ p in Metric.ball q (R / 8), ((fderiv ℝ v_h p (1, 0)) ^ 2 + (fderiv ℝ v_h p (0, 1)) ^ 2)) ≤ E_dq := by
      have hSub2 : Metric.closedBall q (R / 4) ⊆ B3 := fun x hx => by
        rw [Metric.mem_ball] at hq ⊢; rw [Metric.mem_closedBall] at hx
        calc dist x p₀ ≤ dist x q + dist q p₀ := dist_triangle _ _ _
          _ < R / 4 + R / 2 := add_lt_add_of_le_of_lt hx hq
          _ = 3 * R / 4 := by ring
      have hCacc := continuum_caccioppoli_ball Metric.isOpen_ball (by positivity : 0 < R / 8)
        (by linarith only [hR] : R / 8 < R / 4) hlam hLam hSub2 ha_hCont continuousOn_const hf₂hCont
        (fun x hx => haGe _ (hShiftIn x hx)) (fun x hx => haLe _ (hShiftIn x hx))
        hvhCD1 (fun _ _ => rfl) (fun _ _ => rfl) hPDE_h 0
      have hIntW : (∫ x in Metric.ball q (R / 4) \ Metric.ball q (R / 8), (v_h x - 0) ^ 2) ≤ (R ^ 2 / 4) * M_w ^ 2 := by
        have hI : IntegrableOn (fun x => (v_h x - 0) ^ 2) (Metric.ball q (R / 4)) :=
          (((hvhCD1.continuousOn.mono hSub2).sub continuousOn_const).pow 2 |>.integrableOn_compact
            (isCompact_closedBall q (R / 4))).mono_set Metric.ball_subset_closedBall
        have h1 : (∫ x in Metric.ball q (R / 4) \ Metric.ball q (R / 8), (v_h x - 0) ^ 2) ≤
            ∫ x in Metric.ball q (R / 4), (v_h x - 0) ^ 2 :=
          setIntegral_mono_set hI (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall (diff_subset (s := Metric.ball q (R / 4)) (t := Metric.ball q (R / 8))))
        have h2 := setIntegral_mono_on hI (integrableOn_const (C := M_w ^ 2) (hs := MeasureTheory.measure_ball_lt_top.ne))
          measurableSet_ball fun x hx => by
            rw [sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvhBd x (hSub2 (Metric.ball_subset_closedBall hx))) 2
        rw [setIntegral_const, smul_eq_mul, volume_real_sqBall q (by positivity)] at h2
        calc (∫ x in Metric.ball q (R / 4) \ Metric.ball q (R / 8), (v_h x - 0) ^ 2)
            ≤ 4 * (R / 4) ^ 2 * M_w ^ 2 := h1.trans h2
          _ = (R ^ 2 / 4) * M_w ^ 2 := by ring
      have hIntF : (∫ x in Metric.ball q (R / 4), ((0 : ℝ) ^ 2 + (f₂_h x) ^ 2)) ≤
          (1 / 4 : ℝ) * R ^ 2 * (M_a * M_w + M_f) ^ 2 := by
        have hI : IntegrableOn (fun x => (0 : ℝ) ^ 2 + (f₂_h x) ^ 2) (Metric.ball q (R / 4)) :=
          ((continuousOn_const.add ((hf₂hCont.mono hSub2).pow 2)).integrableOn_compact
            (isCompact_closedBall q (R / 4))).mono_set Metric.ball_subset_closedBall
        have h2 := setIntegral_mono_on hI (integrableOn_const (C := (M_a * M_w + M_f) ^ 2) (hs := MeasureTheory.measure_ball_lt_top.ne))
          measurableSet_ball fun x hx => by
            rw [zero_pow two_ne_zero, zero_add, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hf₂hBd x (hSub2 (Metric.ball_subset_closedBall hx))) 2
        rw [setIntegral_const, smul_eq_mul, volume_real_sqBall q (by positivity)] at h2
        exact h2.trans_eq (by ring)
      have hT1 : (80 * max 1 Lam / min 1 lam) / (R / 4 - R / 8) ^ 2 * (∫ x in Metric.ball q (R / 4) \ Metric.ball q (R / 8), (v_h x - 0) ^ 2) ≤
          (80 * max 1 Lam / min 1 lam) * 16 * M_w ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hIntW (by positivity)).trans_eq ?_
        field_simp [hR.ne']; ring
      have hT2 : (4 * (1 + lam⁻¹) / min 1 lam) * (∫ x in Metric.ball q (R / 4), ((0 : ℝ) ^ 2 + (f₂_h x) ^ 2)) ≤
          (4 * (1 + lam⁻¹) / min 1 lam) * ((1 / 4 : ℝ) * R ^ 2 * (M_a * M_w + M_f) ^ 2) :=
        mul_le_mul_of_nonneg_left hIntF (by positivity)
      dsimp only [E_dq]; linarith only [hCacc, hT1, hT2]
    -- Apply `schauder_interior_holder_of_weakDivElliptic` on `U ⊂ B3` with `R_pad = R / 8`!
    have hPadU (q : ℝ × ℝ) (hq : q ∈ U) : Metric.closedBall q (R / 8) ⊆ B3 := fun x hx => by
      rw [Metric.mem_ball] at hq ⊢; rw [Metric.mem_closedBall] at hx
      calc dist x p₀ ≤ dist x q + dist q p₀ := dist_triangle _ _ _
        _ < R / 8 + R / 2 := add_lt_add_of_le_of_lt hx hq
        _ < 3 * R / 4 := by linarith only [hR]
    obtain ⟨hCS, _hCD, _hAEt, _hAEy, hSup, hHold⟩ :=
      schauder_interior_holder_of_weakDivElliptic Metric.isOpen_ball hlam hLam hαPos hαLt hHa0 hHrhsNN
        (by positivity : 0 < R / 8) hEdqNN hPadU
        (fun x hx => haGe _ (hShiftIn x hx)) (fun x hx => haLe _ (hShiftIn x hx))
        (fun x hx y hy => by
          have hD : dist (x + h • e) (y + h • e) = dist x y := dist_add_right _ _ _
          simpa only [hD] using haHold _ (hShiftIn x hx) _ (hShiftIn y hy))
        (fun _ _ _ _ => by rw [sub_self, abs_zero]; positivity) hf₂hHold hvhCD1.continuousOn hPDE_h hEnergyH
    exact ⟨hCS, hSup, hHold⟩
  -- Pass `h_n = R / (8 * (n + 1)) → 0` via Arzelà–Ascoli (`exists_subseq_unif_of_holder_ball`)!
  let h_seq (n : ℕ) : ℝ := R / (8 * ((n + 1 : ℕ) : ℝ))
  have hhPos (n : ℕ) : 0 < h_seq n := by dsimp only [h_seq]; positivity
  have hhSmall (n : ℕ) : |h_seq n| < R / 4 := by
    rw [abs_of_pos (hhPos n)]; dsimp only [h_seq]
    have hGe1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hR, hGe1]
  have hhTend : Tendsto h_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num))
  have hCSNN : 0 ≤ C_S := (hStepH (hhPos 0).ne' (hhSmall 0)).1
  let gt_seq (n : ℕ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (fun q => (w (q + h_seq n • e) - w q) / h_seq n) p (1, 0)
  let gy_seq (n : ℕ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (fun q => (w (q + h_seq n • e) - w q) / h_seq n) p (0, 1)
  obtain ⟨φ₁, g_yt, hφ₁Mono, hgytBd, hgytHold, hgytUnif⟩ :=
    exists_subseq_unif_of_holder_ball (half_pos hR) (half_pos hαPos) hCSNN gt_seq
      (fun n p hp => (hStepH (hhPos n).ne' (hhSmall n)).2.1 p hp |>.1)
      (fun n p hp q hq => (hStepH (hhPos n).ne' (hhSmall n)).2.2 p hp q hq |>.1)
  obtain ⟨φ₂, g_yy, hφ₂Mono, hgyyBd, hgyyHold, hgyyUnif⟩ :=
    exists_subseq_unif_of_holder_ball (half_pos hR) (half_pos hαPos) hCSNN (fun n => gy_seq (φ₁ n))
      (fun n p hp => (hStepH (hhPos (φ₁ n)).ne' (hhSmall (φ₁ n))).2.1 p hp |>.2)
      (fun n p hp q hq => (hStepH (hhPos (φ₁ n)).ne' (hhSmall (φ₁ n))).2.2 p hp q hq |>.2)
  let φ (n : ℕ) : ℕ := φ₁ (φ₂ n)
  have hφMono : StrictMono φ := hφ₁Mono.comp hφ₂Mono
  have hContOfHold {g : ℝ × ℝ → ℝ} (hH : ∀ p ∈ U, ∀ q ∈ U, |g p - g q| ≤ C_S * dist p q ^ (α / 2)) :
      ContinuousOn g U := fun p hp => by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ : ℝ := (ε / (2 * (C_S + 1))) ^ ((α / 2)⁻¹)
    refine ⟨δ, Real.rpow_pos_of_pos (by positivity) _, fun q hq hDist => ?_⟩
    rw [Real.dist_eq]
    have h1 := hH q hq p hp
    have hPow : dist q p ^ (α / 2) < ε / (2 * (C_S + 1)) := by
      have hLt := Real.rpow_lt_rpow dist_nonneg hDist (half_pos hαPos)
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (half_pos hαPos).ne', Real.rpow_one] at hLt
    have h2 : C_S * dist q p ^ (α / 2) ≤ (C_S + 1) * (ε / (2 * (C_S + 1))) := by
      have hA := mul_le_mul_of_nonneg_right (by linarith : C_S ≤ C_S + 1) (Real.rpow_nonneg (dist_nonneg (x := q) (y := p)) (α / 2))
      have hB := mul_le_mul_of_nonneg_left hPow.le (by positivity : 0 ≤ C_S + 1)
      exact hA.trans hB
    have h3 : (C_S + 1) * (ε / (2 * (C_S + 1))) = ε / 2 := by field_simp [(by positivity : (C_S + 1) ≠ 0)]
    linarith only [h1, h2, h3, hε]
  have hgytCont : ContinuousOn g_yt U := hContOfHold hgytHold
  have hgyyCont : ContinuousOn g_yy U := hContOfHold hgyyHold
  have hUsubΩ : U ⊆ Ω := (Metric.ball_subset_ball (by linarith only [hR])).trans (Metric.ball_subset_closedBall.trans hClosSub)
  have hwyCont : ContinuousOn w_y U :=
    ((hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).mono hUsubΩ
  -- Identify `g_yt` and `g_yy` as weak derivatives of `w_y` on `U`!
  have hWeakLim (v : ℝ × ℝ) (hV : v = (1, 0) ∨ v = (0, 1)) (g_lim : ℝ × ℝ → ℝ) (hgCont : ContinuousOn g_lim U)
      (hUnif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ U,
        |fderiv ℝ (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) p v - g_lim p| ≤ ε)
      {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hComp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ U) :
      (∫ p : ℝ × ℝ, g_lim p * ψ p) = -(∫ p : ℝ × ℝ, w_y p * fderiv ℝ ψ p v) := by
    have hEqN (n : ℕ) :
        (∫ p : ℝ × ℝ, fderiv ℝ (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) p v * ψ p) =
        -(∫ p : ℝ × ℝ, ((w (p + h_seq (φ n) • e) - w p) / h_seq (φ n)) * fderiv ℝ ψ p v) := by
      -- Reuse `ibp_ball_dir` on `U` directly via `hvhCD1`!
      have hShiftInN (p : ℝ × ℝ) (hp : p ∈ B3) : p + h_seq (φ n) • e ∈ Ω := by
        refine hClosSub ?_; rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp
        have hD : dist (p + h_seq (φ n) • e) p = |h_seq (φ n)| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
        linarith only [dist_triangle (p + h_seq (φ n) • e) p p₀, hD, hp, hhSmall (φ n)]
      have hvhCD1N : ContDiffOn ℝ 1 (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) B3 :=
        ((hwCD1.comp (contDiffOn_id.add contDiffOn_const) hShiftInN).sub
          (hwCD1.mono ((Metric.ball_subset_ball (by linarith only [hR])).trans (Metric.ball_subset_closedBall.trans hClosSub)))).div_const _
      have hClosU : Metric.closedBall p₀ (R / 2) ⊆ B3 := Metric.closedBall_subset_ball (by linarith only [hR])
      rcases hV with rfl | rfl
      · exact (ibp_ball_dir Metric.isOpen_ball (half_pos hR) hClosU hvhCD1N hψ hComp hSub).1
      · exact (ibp_ball_dir Metric.isOpen_ball (half_pos hR) hClosU hvhCD1N hψ hComp hSub).2
    -- Pass `n → ∞` on LHS (uniform convergence on `tsupport ψ`) and RHS (uniform convergence of `v_{h_n} → w_y` on `tsupport ψ` via `hVertFTC`!)
    have hIntOfCompU {f φ' : ℝ × ℝ → ℝ} (hfC : ContinuousOn f U) (hφ'C : Continuous φ')
        (hφ'Comp : HasCompactSupport φ') (hφ'Sub : tsupport φ' ⊆ U) : Integrable (fun p => f p * φ' p) volume := by
      have hOn : IntegrableOn (fun p => f p * φ' p) (tsupport φ') volume :=
        ((hfC.mono hφ'Sub).mul hφ'C.continuousOn).integrableOn_compact hφ'Comp.isCompact
      refine ((integrable_indicator_iff (isClosed_tsupport φ').measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ tsupport φ'
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    have hLimL : Tendsto (fun n => ∫ p : ℝ × ℝ, fderiv ℝ (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) p v * ψ p)
        atTop (𝓝 (∫ p : ℝ × ℝ, g_lim p * ψ p)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨Mψ, hMψ⟩ := (hComp.isCompact.image_of_continuousOn hψ.continuous.continuousOn.norm).bddAbove
      let Bψ := max Mψ 0
      have hVolFin : volume.real (tsupport ψ) ≥ 0 := MeasureTheory.measureReal_nonneg
      let δ := ε / (2 * (Bψ + 1) * (volume.real (tsupport ψ) + 1))
      obtain ⟨N, hN⟩ := hUnif δ (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have hShiftInN (p : ℝ × ℝ) (hp : p ∈ B3) : p + h_seq (φ n) • e ∈ Ω := by
        refine hClosSub ?_; rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp
        have hD : dist (p + h_seq (φ n) • e) p = |h_seq (φ n)| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
        linarith only [dist_triangle (p + h_seq (φ n) • e) p p₀, hD, hp, hhSmall (φ n)]
      have hvhCD1N : ContDiffOn ℝ 1 (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) B3 :=
        ((hwCD1.comp (contDiffOn_id.add contDiffOn_const) hShiftInN).sub
          (hwCD1.mono ((Metric.ball_subset_ball (by linarith only [hR])).trans (Metric.ball_subset_closedBall.trans hClosSub)))).div_const _
      have hI1 := hIntOfCompU (((hvhCD1N.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
        (continuousOn_const (c := v))).mono (Metric.ball_subset_ball (by linarith only [hR]))) hψ.continuous hComp hSub
      have hI2 := hIntOfCompU hgCont hψ.continuous hComp hSub
      rw [Real.dist_eq, ← integral_sub hI1 hI2, ← Real.norm_eq_abs]
      have hRestr : (∫ p : ℝ × ℝ, (fderiv ℝ (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) p v * ψ p - g_lim p * ψ p)) =
          ∫ p in tsupport ψ, (fderiv ℝ (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) p v - g_lim p) * ψ p := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport (f := ψ) hp, mul_zero, mul_zero, sub_self]]
        exact setIntegral_congr_fun (isClosed_tsupport ψ).measurableSet fun _ _ => by ring
      rw [hRestr]
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      have hIntDiff : IntegrableOn (fun p => (fderiv ℝ (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) p v - g_lim p) * ψ p) (tsupport ψ) :=
        (hI1.sub hI2).integrableOn.congr_fun (fun _ _ => by dsimp only [Pi.sub_apply]; ring) (isClosed_tsupport ψ).measurableSet
      have hMono := setIntegral_mono_on hIntDiff.norm
        (integrableOn_const (C := δ * Bψ) (hs := hComp.isCompact.measure_lt_top.ne)) (isClosed_tsupport ψ).measurableSet fun p hp => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hN n hn p (hSub hp)) ((hMψ ⟨p, hp, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      rw [setIntegral_const, smul_eq_mul] at hMono
      have hBd : volume.real (tsupport ψ) * (δ * Bψ) < ε := by
        have h1 : volume.real (tsupport ψ) * Bψ ≤ (Bψ + 1) * (volume.real (tsupport ψ) + 1) := by
          have : 0 ≤ Bψ := le_max_right _ _; nlinarith only [hVolFin, this]
        have h2 : volume.real (tsupport ψ) * (δ * Bψ) ≤ ((Bψ + 1) * (volume.real (tsupport ψ) + 1)) * δ := by
          have hδP : 0 ≤ δ := by positivity
          have := mul_le_mul_of_nonneg_right h1 hδP; linarith only [this]
        have h3 : ((Bψ + 1) * (volume.real (tsupport ψ) + 1)) * δ = ε / 2 := by
          dsimp only [δ]; field_simp [(by positivity : (Bψ + 1) ≠ 0), (by positivity : (volume.real (tsupport ψ) + 1) ≠ 0)]
        linarith only [h2, h3, hε]
      exact hMono.trans_lt hBd
    have hLimR : Tendsto (fun n => -(∫ p : ℝ × ℝ, ((w (p + h_seq (φ n) • e) - w p) / h_seq (φ n)) * fderiv ℝ ψ p v))
        atTop (𝓝 (-(∫ p : ℝ × ℝ, w_y p * fderiv ℝ ψ p v))) := by
      refine Tendsto.neg ?_
      rw [Metric.tendsto_atTop]; intro ε hε
      have hψvC : Continuous (fun p => fderiv ℝ ψ p v) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψvComp : HasCompactSupport (fun p => fderiv ℝ ψ p v) := (hComp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero
      have hψvSub : tsupport (fun p => fderiv ℝ ψ p v) ⊆ U :=
        (closure_minimal (fun p hp => subset_tsupport _ fun h0 => by apply hp; simp [h0]) (isClosed_tsupport _)).trans ((tsupport_fderiv_subset ℝ).trans hSub)
      obtain ⟨Mψv, hMψv⟩ := (hψvComp.isCompact.image_of_continuousOn hψvC.continuousOn.norm).bddAbove
      let Bψv := max Mψv 0
      have hVolFin : volume.real (tsupport (fun p => fderiv ℝ ψ p v)) ≥ 0 := MeasureTheory.measureReal_nonneg
      -- Uniform convergence `(w(p + h•e) - w p) / h → w_y p` on `U` with rate `H_w * |h|^α`!
      have hRate (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ U) :
          |(w (p + h_seq (φ n) • e) - w p) / h_seq (φ n) - w_y p| ≤ H_w * (h_seq (φ n)) ^ α := by
        have hwyCΩ : ContinuousOn w_y Ω := (hwCD1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
        have hwDY : ∀ q ∈ Ω, HasDerivAt (fun s => w (q.1, s)) (w_y q) q.2 := fun q hq =>
          (((hwCD1.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt q.2
            ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
        have hpB3 : p ∈ B3 := Metric.ball_subset_ball (by linarith only [hR]) hp
        rw [tangential_vertFTC hClosSub hwyCΩ hwDY (hhPos (φ n)).ne' (hhSmall (φ n)) hpB3]
        have hSegIn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p + (s * h_seq (φ n)) • e ∈ Ω := by
          refine hClosSub ?_; rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hpB3
          have hD : dist (p + (s * h_seq (φ n)) • e) p = |s * h_seq (φ n)| := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
          have hSH : |s * h_seq (φ n)| ≤ |h_seq (φ n)| := by
            rw [abs_mul, abs_of_nonneg hs.1]; exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans_eq (one_mul _)
          linarith only [dist_triangle (p + (s * h_seq (φ n)) • e) p p₀, hD, hSH, hpB3, hhSmall (φ n)]
        have hIp : IntervalIntegrable (fun s => w_y (p + (s * h_seq (φ n)) • e)) volume 0 1 :=
          (hwyCΩ.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn hSegIn).intervalIntegrable_of_Icc zero_le_one
        have hConst : w_y p = ∫ _s in (0 : ℝ)..1, w_y p := by simp
        conv_lhs => rw [hConst]
        rw [← intervalIntegral.integral_sub hIp (intervalIntegrable_const (μ := volume) (c := w_y p))]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hMono := intervalIntegral.integral_mono_on zero_le_one (hIp.sub (intervalIntegrable_const (μ := volume) (c := w_y p))).abs
          (intervalIntegrable_const (μ := volume) (c := H_w * (h_seq (φ n)) ^ α)) fun s hs => by
            have hH := (hwDerHold _ (hSegIn s hs) p (hUsubΩ hp)).2
            have hD : dist (p + (s * h_seq (φ n)) • e) p = s * h_seq (φ n) := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg hs.1 (hhPos _).le), show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
            rw [hD] at hH
            have hLe : s * h_seq (φ n) ≤ h_seq (φ n) := (mul_le_mul_of_nonneg_right hs.2 (hhPos _).le).trans_eq (one_mul _)
            exact hH.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hs.1 (hhPos _).le) hLe hαPos.le) hHw)
        simpa using hMono
      have hTendPow : Tendsto (fun n => H_w * (h_seq (φ n)) ^ α) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (h_seq (φ n)) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
          (Real.continuous_rpow_const hαPos.le).continuousAt.tendsto.comp (hhTend.comp hφMono.tendsto_atTop)
        rw [Real.zero_rpow hαPos.ne'] at h1
        simpa using h1.const_mul H_w
      let δ := ε / (2 * (Bψv + 1) * (volume.real (tsupport (fun p => fderiv ℝ ψ p v)) + 1))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hTendPow) δ (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have hShiftInN (p : ℝ × ℝ) (hp : p ∈ B3) : p + h_seq (φ n) • e ∈ Ω := by
        refine hClosSub ?_; rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hp
        have hD : dist (p + h_seq (φ n) • e) p = |h_seq (φ n)| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, Prod.norm_def], mul_one]
        linarith only [dist_triangle (p + h_seq (φ n) • e) p p₀, hD, hp, hhSmall (φ n)]
      have hvhCD1N : ContDiffOn ℝ 1 (fun q => (w (q + h_seq (φ n) • e) - w q) / h_seq (φ n)) B3 :=
        ((hwCD1.comp (contDiffOn_id.add contDiffOn_const) hShiftInN).sub
          (hwCD1.mono ((Metric.ball_subset_ball (by linarith only [hR])).trans (Metric.ball_subset_closedBall.trans hClosSub)))).div_const _
      have hI1 := hIntOfCompU (hvhCD1N.continuousOn.mono (Metric.ball_subset_ball (by linarith only [hR]))) hψvC hψvComp hψvSub
      have hI2 := hIntOfCompU hwyCont hψvC hψvComp hψvSub
      rw [Real.dist_eq, ← integral_sub hI1 hI2, ← Real.norm_eq_abs]
      have hRestr : (∫ p : ℝ × ℝ, (((w (p + h_seq (φ n) • e) - w p) / h_seq (φ n)) * fderiv ℝ ψ p v - w_y p * fderiv ℝ ψ p v)) =
          ∫ p in tsupport (fun q => fderiv ℝ ψ q v), (((w (p + h_seq (φ n) • e) - w p) / h_seq (φ n)) - w_y p) * fderiv ℝ ψ p v := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ ψ p v = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ ψ q v) hp
          rw [h0, mul_zero, mul_zero, sub_self]]
        exact setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun _ _ => by ring
      rw [hRestr]
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      have hSmall : H_w * (h_seq (φ n)) ^ α ≤ δ := by
        have h := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hHw (Real.rpow_nonneg (hhPos _).le _))] at h
        exact h.le
      have hIntDiffR : IntegrableOn (fun p => (((w (p + h_seq (φ n) • e) - w p) / h_seq (φ n)) - w_y p) * fderiv ℝ ψ p v)
          (tsupport (fun q => fderiv ℝ ψ q v)) :=
        (hI1.sub hI2).integrableOn.congr_fun (fun _ _ => by dsimp only [Pi.sub_apply]; ring) (isClosed_tsupport _).measurableSet
      have hMono := setIntegral_mono_on hIntDiffR.norm
        (integrableOn_const (C := δ * Bψv) (hs := hψvComp.isCompact.measure_lt_top.ne)) (isClosed_tsupport _).measurableSet fun p hp => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hRate n p (hψvSub hp)).trans hSmall) ((hMψv ⟨p, hp, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      rw [setIntegral_const, smul_eq_mul] at hMono
      have hBd : volume.real (tsupport (fun p => fderiv ℝ ψ p v)) * (δ * Bψv) < ε := by
        have h1 : volume.real (tsupport (fun p => fderiv ℝ ψ p v)) * Bψv ≤
            (Bψv + 1) * (volume.real (tsupport (fun p => fderiv ℝ ψ p v)) + 1) := by
          have : 0 ≤ Bψv := le_max_right _ _; nlinarith only [hVolFin, this]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ)
        have h3 : ((Bψv + 1) * (volume.real (tsupport (fun p => fderiv ℝ ψ p v)) + 1)) * δ = ε / 2 := by
          dsimp only [δ]; field_simp [(by positivity : (Bψv + 1) ≠ 0), (by positivity : (volume.real (tsupport (fun p => fderiv ℝ ψ p v)) + 1) ≠ 0)]
        linarith only [h2, h3, hε]
      exact hMono.trans_lt hBd
    simp_rw [hEqN] at hLimL
    exact tendsto_nhds_unique hLimL hLimR
  obtain ⟨hwyCD1, hwyFD⟩ := contDiffOn_one_of_weak_continuous_partials Metric.isOpen_ball hwyCont hgytCont hgyyCont
    (fun ψ h1 h2 h3 => hWeakLim (1, 0) (Or.inl rfl) g_yt hgytCont (fun ε hε => by
      obtain ⟨N, hN⟩ := hgytUnif ε hε; exact ⟨N, fun n hn p hp => hN (φ₂ n) (hn.trans (hφ₂Mono.id_le n)) p hp⟩) h1 h2 h3)
    (fun ψ h1 h2 h3 => hWeakLim (0, 1) (Or.inr rfl) g_yy hgyyCont hgyyUnif h1 h2 h3)
  refine ⟨hCSNN, hwyCD1, fun p hp => ?_, fun p hp q hq => ?_⟩
  · rw [(hwyFD p hp).2.1, (hwyFD p hp).2.2]; exact ⟨hgytBd p hp, hgyyBd p hp⟩
  · rw [(hwyFD p hp).2.1, (hwyFD q hq).2.1, (hwyFD p hp).2.2, (hwyFD q hq).2.2]
    exact ⟨hgytHold p hp q hq, hgyyHold p hp q hq⟩

end

end AggarwalHuang


module

public import HalfSpaceKPZ.Probability.SHEParameterLimit
public import HalfSpaceKPZ.Polymer.PolymerOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Continuity in the Robin parameter on the common noise space -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At positive time the Robin heat kernel is continuous in the boundary parameter. -/
theorem continuous_robinHeatKernel_parameter {t : ℝ≥0} (ht : t ≠ 0) (x y : ℝ≥0) :
    Continuous (fun α : ℝ ↦ robinHeatKernel α t x y) := by
  rw [continuous_iff_continuousAt]
  intro α
  let z : ℝ := x + y
  let f (β w : ℝ) := Real.exp (-(β - 1 / 2) * w) * heatKernel t (z + w)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have h₁ : ∀ᶠ β : ℝ in 𝓝 α, α - 1 < β := Ioi_mem_nhds (by linarith)
  have hlim : Tendsto (fun β : ℝ ↦ ∫ w, f β w ∂μ) (𝓝 α) (𝓝 (∫ w, f α w ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (f (α - 1))
    · exact Eventually.of_forall fun β ↦
        (show Continuous (f β) by dsimp [f]; fun_prop).aestronglyMeasurable
    · filter_upwards [h₁] with β hβ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw₀ : 0 ≤ w := hw.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _))]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) hw₀)) (heatKernel_nonneg _ _)
    · exact (integrable_robin_correction ht (α - 1 - 1 / 2) z).integrableOn
    · exact ae_of_all _ fun w ↦ (show Continuous (fun β ↦ f β w) by dsimp [f]; fun_prop).tendsto α
  have hcoef : Tendsto (fun β : ℝ ↦ 2 * (β - 1 / 2)) (𝓝 α) (𝓝 (2 * (α - 1 / 2))) :=
    (show Continuous (fun β : ℝ ↦ 2 * (β - 1 / 2)) by fun_prop).tendsto α
  simpa only [ContinuousAt, robinHeatKernel, f, μ, z] using
    (tendsto_const_nhds (x := neumannHeatKernel t x y)).sub (hcoef.mul hlim)

private noncomputable def robinParameterConstant (T β : ℝ) : ℝ :=
  2 + 2 * |β - 1 / 2| * Real.exp ((β - 1 / 2) ^ 2 * T.toNNReal) * Real.sqrt (Real.pi * T.toNNReal)

private theorem robinParameterConstant_nonneg (T β : ℝ) : 0 ≤ robinParameterConstant T β := by
  unfold robinParameterConstant
  positivity

private theorem continuous_robinParameterConstant (T : ℝ) : Continuous (robinParameterConstant T) := by
  unfold robinParameterConstant
  fun_prop

private noncomputable def robinParameterBound (T β : ℝ) :
    GaussianKernelBound (halfLineChainKernel (robinHeatKernel β)) T :=
  GaussianKernelBound.of_halfLine (C := robinParameterConstant T β) (measurable_robinHeatKernel β)
    (fun _ x y hd ↦ (robinHeatKernel_pos hd.ne' β x y).le)
    (robinParameterConstant_nonneg T β)
    (fun _ x y hd hle ↦ by
      unfold robinParameterConstant
      exact robinHeatKernel_le_mul_full_of_le hd.ne' hle β x y)

private theorem robinParameterBound_constant (T β : ℝ) :
    (robinParameterBound T β).constant = robinParameterConstant T β := by
  rw [robinParameterBound, GaussianKernelBound.of_halfLine_constant]

/-- At fixed endpoints the Robin chaos kernel is continuous in the boundary
parameter in the (L²) norm, on the common white noise space. -/
theorem continuous_robinSHEKernel_parameter (s t : ℝ) (x y : ℝ≥0) (hst : s < t) :
    Continuous (fun α : ℝ ↦ robinSHEKernel α s t x y hst) := by
  rw [continuous_iff_continuousAt]
  intro α
  let T := t - s
  let C := robinParameterConstant T α + 1
  have hC : 0 ≤ C := add_nonneg (robinParameterConstant_nonneg T α) zero_le_one
  have hα : (robinParameterBound T α).constant ≤ C := by
    rw [robinParameterBound_constant]
    exact le_add_of_nonneg_right zero_le_one
  have hU : ∀ᶠ β : ℝ in 𝓝 α, (robinParameterBound T β).constant ≤ C := by
    simp only [robinParameterBound_constant]
    exact ((continuous_robinParameterConstant T).tendsto α).eventually_le_const
      (lt_add_of_pos_right _ zero_lt_one)
  have hp (d u v : ℝ) (hd : 0 < d) :
      Tendsto (fun β ↦ halfLineChainKernel (robinHeatKernel β) d u v) (𝓝 α)
        (𝓝 (halfLineChainKernel (robinHeatKernel α) d u v)) := by
    by_cases h : 0 ≤ u ∧ 0 ≤ v
    · simpa only [halfLineChainKernel, ite_eq_left h] using
        (continuous_robinHeatKernel_parameter (Real.toNNReal_pos.mpr hd).ne' u.toNNReal v.toNNReal).tendsto α
    · simpa only [halfLineChainKernel, ite_eq_right h] using tendsto_const_nhds (x := (0 : ℝ))
  have ht := tendsto_sheChaosKernel_of_pointwise (a := ((x : ℝ), s)) (b := ((y : ℝ), t)) hst
    (robinParameterBound T) (robinParameterBound T α) hC hα hU hp
  have heq (β : ℝ) : sheChaosKernel (a := ((x : ℝ), s)) (b := ((y : ℝ), t))
      (robinParameterBound T β) hst = robinSHEKernel β s t x y hst := by
    rw [robinSHEKernel, sheChaosKernel_congr_bound hst]
  change Tendsto (fun β ↦ robinSHEKernel β s t x y hst) (𝓝 α) (𝓝 (robinSHEKernel α s t x y hst))
  rw [← heq α]
  exact ht.congr heq

private theorem exists_rat_seq_from_right (α : ℝ) :
    ∃ r : ℕ → ℚ, (∀ n, α < (r n : ℝ)) ∧ Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 α) := by
  have hbetween (n : ℕ) : ∃ q : ℚ, α < (q : ℝ) ∧ (q : ℝ) < α + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose r h₁ h₂ using hbetween
  refine ⟨r, h₁, ?_⟩
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ α + 1 / ((n : ℝ) + 1)) atTop (𝓝 α) := by
    simpa only [add_zero] using (hnat.const_div_atTop (1 : ℝ)).const_add α
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ (h₁ n).le) (fun n ↦ (h₂ n).le)

/-- At fixed half-line endpoints there is a single version of all real-parameter
Robin kernels with measurable parameter-noise evaluation, antitone paths and a
common almost-sure Dirichlet limit. -/
theorem exists_measurable_robinSHEKernel_antitone_version (s t : ℝ) (x y : ℝ≥0) (hst : s < t) :
    ∃ R : ℝ → (NoiseTests → ℝ) → ℝ,
      Measurable (fun p : ℝ × (NoiseTests → ℝ) ↦ R p.1 p.2) ∧
      (∀ α, R α =ᵐ[whiteNoiseLaw] ⇑(robinSHEKernel α s t x y hst)) ∧
      (∀ ω, Antitone (fun α ↦ R α ω)) ∧
      ∀ᵐ ω ∂whiteNoiseLaw, Tendsto (fun α ↦ R α ω) atTop (𝓝 (dirichletSHEKernel s t x y hst ω)) := by
  classical
  let X (α : ℝ) := robinSHEKernel α s t x y hst
  let D := dirichletSHEKernel s t x y hst
  let G (ω : NoiseTests → ℝ) :=
    Antitone (fun q : ℚ ↦ X (q : ℝ) ω) ∧ ∀ q : ℚ, D ω ≤ X (q : ℝ) ω
  have hgood : ∀ᵐ ω ∂whiteNoiseLaw, G ω := by
    have hanti : ∀ᵐ ω ∂whiteNoiseLaw, Antitone (fun q : ℚ ↦ X (q : ℝ) ω) := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases h : i ≤ j
      · exact (ae_sheKernel_order s t x y hst (by exact_mod_cast h : (i : ℝ) ≤ (j : ℝ))).mono
          fun _ hh _ ↦ hh.2.2.2
      · exact ae_of_all _ fun _ hi ↦ (h hi).elim
    have hD : ∀ᵐ ω ∂whiteNoiseLaw, ∀ q : ℚ, D ω ≤ X (q : ℝ) ω :=
      ae_all_iff.mpr fun q ↦ (ae_sheKernel_order s t x y hst (le_refl (q : ℝ))).mono
        fun _ h ↦ h.2.2.1
    exact hanti.and hD
  let S (α : ℝ) (ω : NoiseTests → ℝ) : Set ℝ := {v | ∃ q : ℚ, α < (q : ℝ) ∧ X q ω = v}
  let R (α : ℝ) (ω : NoiseTests → ℝ) := if G ω then sSup (S α ω) else D ω
  have hR_eq (α : ℝ) (ω : NoiseTests → ℝ) (hω : G ω) : R α ω = sSup (S α ω) := ite_eq_left hω
  have hS (α : ℝ) (ω : NoiseTests → ℝ) : (S α ω).Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_gt α
    exact ⟨X q ω, q, hq, rfl⟩
  have hB (α : ℝ) (ω : NoiseTests → ℝ) (hω : G ω) : BddAbove (S α ω) := by
    obtain ⟨p, hp⟩ := exists_rat_lt α
    refine ⟨X p ω, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hω.1 (by exact_mod_cast (hp.trans hq).le : p ≤ q)
  have hR_lo (α : ℝ) (ω : NoiseTests → ℝ) (hω : G ω) : D ω ≤ R α ω := by
    obtain ⟨q, hq⟩ := exists_rat_gt α
    rw [hR_eq α ω hω]
    exact (hω.2 q).trans (le_csSup (hB α ω hω) ⟨q, hq, rfl⟩)
  have hqr (α : ℝ) (ω : NoiseTests → ℝ) (hω : G ω) (q : ℚ) (hq : α < (q : ℝ)) :
      X (q : ℝ) ω ≤ R α ω := by
    rw [hR_eq α ω hω]
    exact le_csSup (hB α ω hω) ⟨q, hq, rfl⟩
  have hXm (α : ℝ) : Measurable (⇑(X α)) := (Lp.stronglyMeasurable _).measurable
  have hDm : Measurable (⇑D) := (Lp.stronglyMeasurable _).measurable
  have hGm : MeasurableSet {ω | G ω} := by
    have heq : {ω | G ω} = (⋂ i : ℚ, ⋂ j : ℚ, ⋂ (_ : i ≤ j), {ω | X j ω ≤ X i ω}) ∩
        (⋂ q : ℚ, {ω | D ω ≤ X q ω}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, G, Antitone]
    rw [heq]
    exact (MeasurableSet.iInter fun i : ℚ ↦ MeasurableSet.iInter fun j : ℚ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hXm j) (hXm i)).inter
        (MeasurableSet.iInter fun q : ℚ ↦ measurableSet_le hDm (hXm q))
  have hRm : Measurable (fun u : ℝ × (NoiseTests → ℝ) ↦ R u.1 u.2) := by
    let V (q : ℚ) (u : ℝ × (NoiseTests → ℝ)) := if u.1 < (q : ℝ) then X q u.2 else D u.2
    have hVm : Measurable (fun u ↦ ⨆ q : ℚ, V q u) :=
      Measurable.iSup fun q ↦ ((hXm q).comp measurable_snd).ite
        (measurableSet_lt measurable_fst measurable_const) (hDm.comp measurable_snd)
    have heq : (fun u : ℝ × (NoiseTests → ℝ) ↦ R u.1 u.2) =
        fun u ↦ if G u.2 then ⨆ q : ℚ, V q u else D u.2 := by
      funext u
      by_cases hu : G u.2
      · rw [hR_eq u.1 u.2 hu, ite_eq_left hu]
        have habove (q : ℚ) : V q u ≤ sSup (S u.1 u.2) := by
          by_cases h : u.1 < (q : ℝ)
          · simpa only [V, ite_eq_left h] using le_csSup (hB u.1 u.2 hu) ⟨q, h, rfl⟩
          · simpa only [V, ite_eq_right h, ← hR_eq u.1 u.2 hu] using hR_lo u.1 u.2 hu
        refine le_antisymm (csSup_le (hS u.1 u.2) ?_) (ciSup_le habove)
        rintro _ ⟨q, hq, rfl⟩
        have hb : BddAbove (range (fun q ↦ V q u)) :=
          ⟨sSup (S u.1 u.2), by rintro _ ⟨j, rfl⟩; exact habove j⟩
        simpa only [V, ite_eq_left hq] using le_ciSup hb q
      · simp only [R, ite_eq_right hu]
    rw [heq]
    exact hVm.ite (measurable_snd hGm) (hDm.comp measurable_snd)
  have hR_anti (ω : NoiseTests → ℝ) : Antitone (fun α ↦ R α ω) := by
    intro α β hab
    change R β ω ≤ R α ω
    by_cases hω : G ω
    · rw [hR_eq β ω hω]
      apply csSup_le (hS β ω)
      rintro _ ⟨q, hq, rfl⟩
      exact hqr α ω hω q (hab.trans_lt hq)
    · simp only [R, ite_eq_right hω, le_refl]
  have hpoint (α : ℝ) {r : ℕ → ℚ} (hr : ∀ n, α < (r n : ℝ))
      (hlim : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 α)) (ω : NoiseTests → ℝ) (hω : G ω) :
      Tendsto (fun n ↦ X (r n : ℝ) ω) atTop (𝓝 (R α ω)) := by
    apply tendsto_order.mpr
    constructor
    · intro u hu
      have hu' : u < sSup (S α ω) := by simpa only [hR_eq α ω hω] using hu
      obtain ⟨_, ⟨q, hq, rfl⟩, huq⟩ := exists_lt_of_lt_csSup (hS α ω) hu'
      filter_upwards [hlim.eventually_lt_const hq] with n hn
      exact huq.trans_le (hω.1 (by exact_mod_cast hn.le : r n ≤ q))
    · intro u hu
      exact Eventually.of_forall fun n ↦ (hqr α ω hω (r n) (hr n)).trans_lt hu
  have hversion (α : ℝ) : R α =ᵐ[whiteNoiseLaw] ⇑(X α) := by
    obtain ⟨r, hr, hlim⟩ := exists_rat_seq_from_right α
    have hcont := (continuous_robinSHEKernel_parameter s t x y hst).tendsto α
    have hLp : Tendsto (fun n ↦ X (r n : ℝ)) atTop (𝓝 (X α)) := hcont.comp hlim
    obtain ⟨u, hu, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
    filter_upwards [hgood, hsub] with ω hω hsub
    exact tendsto_nhds_unique ((hpoint α hr hlim ω hω).comp hu.tendsto_atTop) hsub
  refine ⟨R, hRm, hversion, hR_anti, ?_⟩
  have hnat : ∀ᵐ ω ∂whiteNoiseLaw, Tendsto (fun n : ℕ ↦ X (n : ℝ) ω) atTop (𝓝 (D ω)) := by
    exact (ae_robinSHEKernel_antitone_tendsto_dirichlet s t x y hst
      (fun i j h ↦ by exact_mod_cast h) tendsto_natCast_atTop_atTop).mono fun _ h ↦ h.2
  filter_upwards [hgood, hnat] with ω hω hnat
  refine tendsto_order.mpr ⟨fun u hu ↦ Eventually.of_forall fun α ↦ hu.trans_le (hR_lo α ω hω), ?_⟩
  intro u hu
  obtain ⟨n, hn⟩ := (hnat.eventually_lt_const hu).exists
  filter_upwards [eventually_ge_atTop (n : ℝ)] with α hα
  apply lt_of_le_of_lt _ hn
  rw [hR_eq α ω hω]
  apply csSup_le (hS α ω)
  rintro _ ⟨q, hq, rfl⟩
  have hnq : (n : ℚ) ≤ q := by exact_mod_cast hα.trans hq.le
  simpa only [Rat.cast_natCast] using hω.1 hnq

/-- The real-parameter Robin kernels have an antitone version whose
almost-sure limit is the Dirichlet kernel. -/
theorem exists_robinSHEKernel_antitone_version (s t : ℝ) (x y : ℝ≥0) (hst : s < t) :
    ∃ R : ℝ → (NoiseTests → ℝ) → ℝ,
      (∀ α, R α =ᵐ[whiteNoiseLaw] ⇑(robinSHEKernel α s t x y hst)) ∧
      (∀ ω, Antitone (fun α ↦ R α ω)) ∧
      ∀ᵐ ω ∂whiteNoiseLaw, Tendsto (fun α ↦ R α ω) atTop (𝓝 (dirichletSHEKernel s t x y hst ω)) := by
  obtain ⟨R, _, hR⟩ := exists_measurable_robinSHEKernel_antitone_version s t x y hst
  exact ⟨R, hR⟩

end HalfSpaceKPZ.Polymer

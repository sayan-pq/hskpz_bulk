import SixVertexJams.TwoSidedBrownianLaw
import SixVertexJams.BrownianSupMoment

/-!
# Exponential sup moments on compact Brownian windows

A compact window depends on finitely many independent unit samples.
Its sup norm is bounded by the sum of the block sup norms, each of
which has exponential moments of all orders.
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable section

/-- Restrict a continuous path to the symmetric compact window. -/
def windowRestriction (T : ℝ) (f : Probe.ContinuousPath) : C(Icc (-T) T, ℝ) :=
  f.comp ⟨Subtype.val, continuous_subtype_val⟩

def windowNorm (T : ℝ) (f : Probe.ContinuousPath) : ℝ :=
  letI : CompactSpace (Icc (-T) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  ‖windowRestriction T f‖

theorem continuous_windowNorm (T : ℝ) : Continuous (windowNorm T) := by
  letI : CompactSpace (Icc (-T) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact continuous_norm.comp (ContinuousMap.continuous_precomp _)

theorem windowNorm_nonneg (T : ℝ) (f : Probe.ContinuousPath) : 0 ≤ windowNorm T f := by
  letI : CompactSpace (Icc (-T) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact norm_nonneg _

theorem abs_eval_le_windowNorm (T : ℝ) (f : Probe.ContinuousPath) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    |f t| ≤ windowNorm T f := by
  letI : CompactSpace (Icc (-T) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact ContinuousMap.norm_coe_le_norm (windowRestriction T f) ⟨t, ht⟩

private theorem windowNorm_twoSidedSample_le (T : ℝ) (N : ℕ) (hTN : T ≤ (N : ℝ))
    (ω : TwoSidedNoise) :
    windowNorm T (twoSidedSample ω) ≤ ∑ k : Fin N, ∑ b : Bool, ‖pinnedUnitSample (ω (b, k))‖ := by
  letI : CompactSpace (Icc (-T) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  unfold windowNorm
  have hB : 0 ≤ ∑ k : Fin N, ∑ b : Bool, ‖pinnedUnitSample (ω (b, k))‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply (ContinuousMap.norm_le _ hB).2
  intro t
  change |twoSidedSample ω (t : ℝ)| ≤ _
  have ht : |(t : ℝ)| ≤ (N : ℝ) := (abs_le.mpr t.property).trans hTN
  rw [twoSidedSample_apply_eq_approx ω ht, twoSidedApprox_apply]
  rw [← Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ∑ b : Bool, pinnedUnitSample (ω (b, k)) (blockTime b k (t : ℝ)))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  simpa only [Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (pinnedUnitSample (ω (b, k))) (blockTime b k (t : ℝ))

/-- Exponentials of the two-sided Brownian sup norm on any compact
symmetric window are integrable, for every real coefficient. -/
theorem integrable_exp_windowNorm_twoSided (α T : ℝ) :
    Integrable (fun f : Probe.ContinuousPath => Real.exp (α * windowNorm T f)) twoSidedBrownianMeasure := by
  let g : Probe.ContinuousPath → ℝ := fun f => Real.exp (α * windowNorm T f)
  have hG : Continuous g := Real.continuous_exp.comp (continuous_const.mul (continuous_windowNorm T))
  change Integrable g (twoSidedNoiseMeasure.map twoSidedSample)
  rw [integrable_map_measure hG.measurable.aestronglyMeasurable measurable_twoSidedSample.aemeasurable]
  obtain ⟨N, hN⟩ := exists_nat_gt (max T 0)
  have hTN : T ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have hNpos : 0 < N := by exact_mod_cast (le_max_right T 0 |>.trans_lt hN)
  let J := Fin N × Bool
  letI : Nonempty J := ⟨⟨⟨0, hNpos⟩, false⟩⟩
  let F (i : J) (ω : TwoSidedNoise) : UnitPath := pinnedUnitSample (ω (i.2, i.1))
  let Nrm (i : J) (ω : TwoSidedNoise) := ‖F i ω‖
  let G (i : J) (ω : TwoSidedNoise) := Real.exp (|α| * (Fintype.card J : ℝ) * Nrm i ω)
  have hI (i : J) : Integrable (G i) twoSidedNoiseMeasure := by
    have hF : Measurable (F i) := measurable_pinnedUnitSample.comp (measurable_pi_apply _)
    have hv : twoSidedNoiseMeasure.map (fun ω : TwoSidedNoise => ω (i.2, i.1)) = normalProduct :=
      (measurePreserving_eval_infinitePi (fun _ : Bool × ℕ => normalProduct) (i.2, i.1)).map_eq
    have hmap : twoSidedNoiseMeasure.map (F i) = brownianUnitMeasure := by
      change twoSidedNoiseMeasure.map (pinnedUnitSample ∘ fun ω => ω (i.2, i.1)) = _
      rw [← Measure.map_map measurable_pinnedUnitSample (measurable_pi_apply _), hv, pinnedUnitSample_law]
    have h := integrable_exp_norm_brownianUnit (|α| * (Fintype.card J : ℝ))
    rw [← hmap] at h
    exact h.comp_measurable hF
  have hSum : Integrable (fun ω => ∑ i, G i ω) twoSidedNoiseMeasure :=
    integrable_finset_sum Finset.univ (fun i _ => hI i)
  refine hSum.mono' (hG.measurable.comp measurable_twoSidedSample).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  change ‖Real.exp (α * windowNorm T (twoSidedSample ω))‖ ≤ ∑ i, G i ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.univ : Finset J)
    (fun j => Nrm j ω) Finset.univ_nonempty
  have hWnd : windowNorm T (twoSidedSample ω) ≤ ∑ j, Nrm (j : J) ω := by
    rw [Fintype.sum_prod_type]
    exact windowNorm_twoSidedSample_le T N hTN ω
  have hB : (∑ j, Nrm (j : J) ω) ≤ (Fintype.card J : ℝ) * Nrm i ω := by
    calc
      _ ≤ ∑ _ : J, Nrm i ω := Finset.sum_le_sum hm
      _ = _ := by simp [nsmul_eq_mul]
  have hP : α * windowNorm T (twoSidedSample ω) ≤ |α| * (Fintype.card J : ℝ) * Nrm i ω := by
    calc
      _ ≤ |α| * windowNorm T (twoSidedSample ω) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (windowNorm_nonneg _ _)
      _ ≤ |α| * ((Fintype.card J : ℝ) * Nrm i ω) :=
        mul_le_mul_of_nonneg_left (hWnd.trans hB) (abs_nonneg _)
      _ = _ := by ring
  have hs : G i ω ≤ ∑ j, G j ω :=
    Finset.single_le_sum (f := fun j => G j ω) (fun _ _ => (Real.exp_pos _).le) hi
  exact (Real.exp_le_exp.mpr hP).trans hs


theorem truncatedContinuumProbeSup_le_windowNorm (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f B : Probe.ContinuousPath) :
    Probe.truncatedContinuumProbeSup r T f B ≤
      ENNReal.ofReal (Real.exp (|r| * windowNorm T f)) *
        ENNReal.ofReal (Real.exp ((|r| * Real.sqrt 2) * windowNorm T B)) := by
  rw [Probe.truncatedContinuumProbeSup_eq r hT, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add]
  apply iSup_le
  intro t
  unfold Probe.continuumProbeAt
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hf : r * f t ≤ |r| * windowNorm T f := by
    calc
      _ ≤ |r * f t| := le_abs_self _
      _ = |r| * |f t| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_eval_le_windowNorm T f t.property) (abs_nonneg _)
  have hb : (r * Real.sqrt 2) * B t ≤ |r| * Real.sqrt 2 * windowNorm T B := by
    calc
      _ ≤ |(r * Real.sqrt 2) * B t| := le_abs_self _
      _ = (|r| * Real.sqrt 2) * |B t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_eval_le_windowNorm T B t.property)
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hd : 0 ≤ 2 * r ^ 2 * max (-(t : ℝ)) 0 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_max_right _ _)
  linarith only [hf, hb, hd]

/-- The Brownian compact-window version of the continuum probe is finite. -/
theorem truncatedContinuumProbe_twoSided_lt_top (r : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : Probe.ContinuousPath) :
    Probe.truncatedContinuumProbe twoSidedBrownianMeasure r T f < ∞ := by
  let a := |r| * Real.sqrt 2
  let g : Probe.ContinuousPath → ℝ≥0∞ := fun B => ENNReal.ofReal (Real.exp (a * windowNorm T B))
  have hm : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp
      ((continuous_const : Continuous (fun _ : Probe.ContinuousPath => a)).mul
        (continuous_windowNorm T))).measurable
  have hi := (integrable_exp_windowNorm_twoSided a T).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hi
  have hFinite : (∫⁻ B, g B ∂twoSidedBrownianMeasure) < ∞ := by
    simpa only [g, Real.enorm_eq_ofReal (Real.exp_nonneg _)] using hi
  unfold Probe.truncatedContinuumProbe
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  refine (lintegral_mono (truncatedContinuumProbeSup_le_windowNorm r hT f)).trans_lt ?_
  change (∫⁻ B, ENNReal.ofReal (Real.exp (|r| * windowNorm T f)) * g B ∂twoSidedBrownianMeasure) < ∞
  rw [lintegral_const_mul _ hm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFinite

end

end SixVertexJams.Brownian

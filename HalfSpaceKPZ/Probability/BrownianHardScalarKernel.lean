module

public import HalfSpaceKPZ.Probability.BrownianBridgeShrinkingProbe
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeHardLimit
import HalfSpaceKPZ.Probability.BrownianBridgeContinuousBarrier
import HalfSpaceKPZ.Probability.BrownianOneSidedBridgePositivity

/-! # One-curve hard resampling as a conditioned scalar Brownian driver -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The event that the compact resampled curve dips strictly below the threshold. -/
@[expose] def brownianCompactDip (T : ℝ≥0) (r : ℝ) : Set (Fin 1 → C(Iic T,ℝ)) :=
  {f | ∃ u : Iic T, f 0 u < r}

theorem measurableSet_brownianCompactDip (T : ℝ≥0) (r : ℝ) :
    MeasurableSet (brownianCompactDip T r) := by
  classical
  rw [show brownianCompactDip T r = ⋃ u : Iic T, {f | f 0 u < r} by
    ext f; simp [brownianCompactDip]]
  exact (isOpen_iUnion fun u ↦ isOpen_lt
    ((continuous_eval_const u).comp (continuous_apply 0)) continuous_const).measurableSet

theorem ae_scaledBridge_avoidsLower_iff_strict {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) {x y : ℝ} (lower : C(ℝ≥0,ℝ))
    (hx : lower 0 < x) (hy : lower T < y) :
    ∀ᵐ p ∂brownianPathLaw,
      p ∈ (brownianBridgeCrossesLower σ T x y lower)ᶜ ↔
        ∀ u ≤ T, lower u < scaledBrownianBridgePath σ T x y p u := by
  let wall : C(ℝ≥0,ℝ) := σ⁻¹ • lower
  have hWall (u : ℝ≥0) : wall u = lower u / σ := by
    simp [wall, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hx' : wall 0 < x / σ := by rw [hWall]; exact div_lt_div_of_pos_right hx hσ
  have hy' : wall T < y / σ := by rw [hWall]; exact div_lt_div_of_pos_right hy hσ
  filter_upwards [ae_brownianBridge_strictBarrier_iff_weak hT wall hx' hy'] with p hp
  have hBridge (u) : scaledBrownianBridgePath σ T x y p u =
      σ * brownianBridgePath T (x/σ) (y/σ) p u := by simp [scaledBrownianBridgePath, smul_eq_mul]
  have hw (u : ℝ≥0) : wall u ≤ brownianBridgePath T (x/σ) (y/σ) p u ↔
      lower u ≤ scaledBrownianBridgePath σ T x y p u := by
    rw [hWall, hBridge, div_le_iff₀ hσ, mul_comm]
  have hs (u : ℝ≥0) : wall u < brownianBridgePath T (x/σ) (y/σ) p u ↔
      lower u < scaledBrownianBridgePath σ T x y p u := by
    rw [hWall, hBridge, div_lt_iff₀ hσ, mul_comm]
  simp only [brownianBridgeCrossesLower, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
  simpa only [hw, hs] using hp

/-- On a one-curve window the compact hard resampling kernel is the law
of the pinned path driven by Brownian motion conditioned on weak avoidance. -/
theorem brownianHardNearestLowerCompactKernel_scalar_measure {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair 1 × C(Iic T,ℝ))
    (hx : p.2 ⟨0, mem_Iic.mpr zero_le⟩ < p.1.1 0) (hy : p.2 ⟨T, le_rfl⟩ < p.1.2 0)
    {V : Set (Fin 1 → C(Iic T,ℝ))} (mV : MeasurableSet V) :
    brownianHardNearestLowerCompactKernel 0 σ hT p V =
      (brownianPathLaw[| (brownianBridgeCrossesLower σ T (p.1.1 0) (p.1.2 0)
        (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0))ᶜ])
        ((fun w : C(ℝ≥0,ℝ) ↦ fun _ : Fin 1 ↦
          (scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) w).restrict (Iic T)) ⁻¹' V) := by
  let b : BrownianBridgeBandParameters 1 1 0 := brownianCompactOneLowerBandParameters 0 T p
  let L := b.2.2.1 0
  let A := brownianBridgeBandEvent (n := 1) T b.2.2.1 b.2.2.2
  let R := brownianBridgeFamilyReferenceKernel σ hT b
  let ρ := brownianBridgeWindowRestrict (ι := Fin 1) T
  let J (w : C(ℝ≥0,ℝ)) : Fin 1 → C(ℝ≥0,ℝ) :=
    fun _ ↦ scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) w
  let E := (brownianBridgeCrossesLower σ T (p.1.1 0) (p.1.2 0) L)ᶜ
  have hL (u : ℝ≥0) (hu : u ≤ T) : L u = p.2 ⟨u, hu⟩ := by
    change p.2 ⟨min u T, _⟩ = p.2 ⟨u, hu⟩
    congr 1
    exact Subtype.ext (min_eq_left hu)
  have hL0 : L 0 < p.1.1 0 := (hL 0 zero_le).trans_lt hx
  have hLT : L T < p.1.2 0 := (hL T le_rfl).trans_lt hy
  have mJ : Measurable J := Measurable.of_eval fun _ ↦
    (measurable_brownianBridgePath _ _ _).const_smul σ
  have mρ := measurable_brownianBridgeWindowRestrict (ι := Fin 1) T
  have mA : MeasurableSet A :=
    (isOpen_jointBrownianBridgeBandEvent T).measurableSet.preimage
      (measurable_const.prodMk measurable_id : Measurable (Prod.mk b))
  have mE : MeasurableSet E := (measurableSet_brownianBridgeCrossesLower ..).compl
  have hRef : R = brownianPathLaw.map J := by
    let π := Measure.pi (fun _ : Fin 1 ↦ brownianPathLaw)
    let F (w : Fin 1 → C(ℝ≥0,ℝ)) (i : Fin 1) :=
      scaledBrownianBridgePath σ T (b.1 i) (b.2.1 i) (w i)
    have mF : Measurable F := Measurable.of_eval fun i ↦
      ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i)
    have m0 : Measurable (fun w : Fin 1 → C(ℝ≥0,ℝ) ↦ w 0) := measurable_pi_apply 0
    have h0 : π.map (fun w ↦ w 0) = brownianPathLaw := by
      dsimp only [π]
      rw [Measure.pi_map_eval, Finset.prod_eq_one, one_smul]
      exact fun _ _ ↦ measure_univ
    have hF : F = J ∘ (fun w : Fin 1 → C(ℝ≥0,ℝ) ↦ w 0) := by
      funext w i
      rw [Subsingleton.elim i 0]
      rfl
    rw [show R = π.map F from brownianBridgeFamilyReferenceKernel_apply σ hT b,
      hF, ← Measure.map_map mJ m0, h0]
  have hAe : J ⁻¹' A =ᵐ[brownianPathLaw] E := by
    filter_upwards [ae_scaledBridge_avoidsLower_iff_strict hσ hT L hL0 hLT] with w hw
    have hOne :
        J w ∈ A ↔ ∀ u ≤ T, L u < scaledBrownianBridgePath σ T (p.1.1 0) (p.1.2 0) w u := by
      constructor
      · intro h u hu
        exact h.2.1 0 0 u hu
      · intro h
        refine ⟨?_, ?_, fun _ j ↦ Fin.elim0 j⟩
        · intro i j hij
          exact (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim
        · intro i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          exact h
    exact hOne.trans hw.symm
  have hI : brownianPathLaw (J ⁻¹' ρ ⁻¹' V ∩ J ⁻¹' A) =
      brownianPathLaw (J ⁻¹' ρ ⁻¹' V ∩ E) := by
    apply measure_congr
    filter_upwards [hAe] with w hw
    exact and_congr Iff.rfl hw
  have hPos : 0 < R A := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_above hσ hT b
    · intro i j hij
      exact (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim
    · intro i j hij
      exact (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim
    · intro i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact hL0
    · intro i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact hLT
  have hK := brownianHardNearestLowerCompactProbability_eq_map 0 σ hT p
  have hMap := congrArg ProbabilityMeasure.toMeasure hK
  change brownianHardNearestLowerCompactKernel 0 σ hT p =
     (brownianAvoidingBridgeFamilyLaw σ hT b).map ρ at hMap
  rw [hMap, Measure.map_apply mρ mV]
  change (if R A = 0 then R else (R A)⁻¹ • R.restrict A) (ρ ⁻¹' V) =
    brownianPathLaw[ρ ∘ J ⁻¹' V | E]
  rw [ite_eq_right hPos.ne', smul_apply, smul_eq_mul, Measure.restrict_apply (mρ mV), hRef,
    Measure.map_apply mJ mA, Measure.map_apply mJ ((mρ mV).inter mA), cond_apply mE,
    measure_congr hAe, preimage_inter, preimage_comp, inter_comm E, hI]

theorem brownianHardNearestLowerCompactKernel_scalar_dip {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair 1 × C(Iic T,ℝ))
    (hx : p.2 ⟨0, mem_Iic.mpr zero_le⟩ < p.1.1 0) (hy : p.2 ⟨T, le_rfl⟩ < p.1.2 0) (r : ℝ) :
    brownianHardNearestLowerCompactKernel 0 σ hT p (brownianCompactDip T r) =
      brownianPathLaw[brownianBridgeDip σ T (p.1.1 0) (p.1.2 0) r |
        (brownianBridgeCrossesLower σ T (p.1.1 0) (p.1.2 0)
          (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0))ᶜ] := by
  rw [brownianHardNearestLowerCompactKernel_scalar_measure hσ hT p hx hy
    (measurableSet_brownianCompactDip T r)]
  congr 1
  ext w
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, u.property, hu⟩
  · rintro ⟨u, hu, hr⟩
    exact ⟨⟨u, hu⟩, hr⟩

/-- The normalized hard scalar kernel has positive free avoidance mass at strict endpoint data. -/
theorem measure_brownianHardScalarAvoidance_ne_zero {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeEndpointPair 1 × C(Iic T,ℝ))
    (hx : p.2 ⟨0, mem_Iic.mpr zero_le⟩ < p.1.1 0) (hy : p.2 ⟨T, le_rfl⟩ < p.1.2 0) :
    brownianPathLaw ((brownianBridgeCrossesLower σ T (p.1.1 0) (p.1.2 0)
      (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0))ᶜ) ≠ 0 := by
  have h := brownianHardNearestLowerCompactKernel_scalar_measure hσ hT p hx hy
    (V := univ) MeasurableSet.univ
  rw [measure_univ, preimage_univ] at h
  intro h0
  simp [cond_eq_zero_of_meas_eq_zero h0] at h

end HalfSpaceKPZ

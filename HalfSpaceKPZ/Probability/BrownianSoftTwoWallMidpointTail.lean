module

public import HalfSpaceKPZ.Probability.BrownianSoftTwoWallMidpointPotential

/-! # Acceptance-free midpoint tail from the local expected interaction force -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- Each residual section gives a probability law for the midpoint coordinate. -/
theorem isMarkovKernel_brownianTwoWallMidpointCoordinateKernel (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (p : BrownianSoftCompactTwoWallData T) :
    IsMarkovKernel (brownianTwoWallMidpointCoordinateKernel σ T H p) := by
  unfold brownianTwoWallMidpointCoordinateKernel
  exact isMarkovKernel_normalizedWeightedSectionKernel _ (measurable_brownianTwoWallMidpointWeight σ T H p)
    (fun _ ↦ ENNReal.mul_pos (brownianSoftBridgeInteraction_pos ..).ne' (brownianSoftBridgeInteraction_pos ..).ne')
    (fun _ ↦ mul_le_one' (brownianSoftBridgeInteraction_le_one T H hH _ _) (brownianSoftBridgeInteraction_le_one T H hH _ _))

/-- At a fixed residual, deviations from the free midpoint are controlled
by a Gaussian fluctuation and an expected force contribution. -/
theorem brownianTwoWallMidpointCoordinateKernel_abs_le_tail_force (σ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {T : ℝ≥0}
    (hT : 0 < T) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T) (r : C(ℝ≥0,ℝ))
    {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) :
    let K := brownianTwoWallMidpointCoordinateKernel σ T (scaledPrefactorExponentialBridgeHamiltonian κ c) p
    let ψ := brownianTwoWallMidpointForce σ κ T c p r
    let v : ℝ≥0 := T/4
    K r {x | d+2*exp (1/2)*√(v:ℝ)+δ ≤ |x|} ≤
      2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ))))+
        ENNReal.ofReal ((v:ℝ)*(∫ x, |ψ x| ∂K r)/δ) := by
  intro K ψ v
  let _ : IsMarkovKernel K := isMarkovKernel_brownianTwoWallMidpointCoordinateKernel σ T _
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ c) p
  let m := ∫ x, x ∂K r
  obtain ⟨hMean,hTail⟩ := brownianTwoWallMidpointCoordinateKernel_mean_and_tail σ hκ hT c p r
  by_cases h : |m| ≤ δ
  · apply (measure_mono (t := {x | d+2*exp (1/2)*√(v:ℝ) ≤ |x-m|}) ?_).trans
      ((hTail d hd).trans (le_add_of_nonneg_right zero_le))
    intro x hx
    change d+2*exp (1/2)*√(v:ℝ)+δ ≤ |x| at hx
    change d+2*exp (1/2)*√(v:ℝ) ≤ |x-m|
    have he := abs_add_le (x-m) m
    rw [sub_add_cancel] at he
    linarith only [hx,h,he]
  · have hB : 1 ≤ (v:ℝ)*(∫ x, |ψ x| ∂K r)/δ :=
      (le_div_iff₀ hδ).2 (by rw [one_mul]; exact (lt_of_not_ge h).le.trans hMean)
    apply prob_le_one.trans
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal hB).trans (le_add_of_nonneg_left zero_le)

/-- Signed force in the midpoint direction, read from the compact path itself. -/
@[expose] def brownianTwoWallCompactTentForce (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (q : C(Iic T,ℝ)) : ℝ :=
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let Q := scalarBridgeWindowExtend T q
  (c:ℝ)*σ*(bridgeTentEnergy T H (scalarBridgeWindowExtend T p.2.1) Q-
    bridgeTentEnergy T H Q (scalarBridgeWindowExtend T p.2.2))

theorem measurable_brownianTwoWallCompactTentForce (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) : Measurable (brownianTwoWallCompactTentForce σ κ T c p) := by
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let E := scalarBridgeWindowExtend T
  have mE := measurable_scalarBridgeWindowExtend T
  have mI := measurable_bridgeTentEnergy T H
  unfold brownianTwoWallCompactTentForce
  exact ((mI.comp (measurable_const.prodMk mE)).sub (mI.comp (mE.prodMk measurable_const))).const_mul _

private theorem brownianTwoWallCompactTentForce_eq (σ κ : ℝ) (T : ℝ≥0) (c : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) (z : C(ℝ≥0,ℝ) × ℝ) :
    brownianTwoWallCompactTentForce σ κ T c p (brownianTwoWallMidpointPath σ T z) =
      brownianTwoWallMidpointForce σ κ T c p z.1 z.2 := by
  let q := brownianBridgeFromMidpoint σ T z
  have h : EqOn (scalarBridgeWindowExtend T (brownianTwoWallMidpointPath σ T z)) q (Iic T) :=
    (brownianBridgeWindowExtend_restrict_eqOn T (fun _ : Fin 1 ↦ q) 0).symm
  unfold brownianTwoWallCompactTentForce brownianTwoWallMidpointForce
  dsimp only []
  rw [bridgeTentEnergy_eq_of_eqOn _ (fun _ _ ↦ rfl) h,bridgeTentEnergy_eq_of_eqOn _ h (fun _ _ ↦ rfl)]

set_option maxHeartbeats 800000 in
/-- The scalar two-wall bridge has an acceptance-free midpoint tail. The
force term is an expectation under the original compact kernel. -/
theorem brownianSoftCompactTwoWallKernel_midpointDeviation_le_tail_force {σ : ℝ} (hσ : 0 < σ)
    {κ : ℝ} (hκ : 0 ≤ κ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (p : BrownianSoftCompactTwoWallData T)
    {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    let L := brownianSoftCompactTwoWallKernel σ hT H p
    let v : ℝ≥0 := T/4
    let t : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
    L {q | σ*(d+2*exp (1/2)*√(v:ℝ)+δ) ≤ |q t-(p.1.1+p.1.2)/2|} ≤
      2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ))))+
        ENNReal.ofReal ((v:ℝ)/δ)*∫⁻ q, ENNReal.ofReal (|brownianTwoWallCompactTentForce σ κ T c p q|) ∂L := by
  intro H L v t
  let X := C(ℝ≥0,ℝ)
  let Y := C(Iic T,ℝ)
  let G := gaussianReal 0 v
  let ρ := brownianTwoWallMidpointResidualLaw σ T p
  let F := brownianTwoWallMidpointPath σ T
  let W := brownianTwoWallMidpointWeight σ T H p
  let D := (ρ.prod G).withDensity W
  let η := (D univ)⁻¹ • D
  let K := brownianTwoWallMidpointCoordinateKernel σ T H p
  let g (q : Y) := ENNReal.ofReal (|brownianTwoWallCompactTentForce σ κ T c p q|)
  let g' (r : X) (x : ℝ) := ENNReal.ofReal (|brownianTwoWallMidpointForce σ κ T c p r x|)
  let A := 2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ))))
  let B := ENNReal.ofReal ((v:ℝ)/δ)
  let b := d+2*exp (1/2)*√(v:ℝ)+δ
  let E : Set Y := {q | σ*b ≤ |q t-(p.1.1+p.1.2)/2|}
  have hH : ∀ x, 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ c
  have mF := measurable_brownianTwoWallMidpointPath σ T
  have mE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((ContinuousMap.measurable_eval t).sub_const _))
  have mg : Measurable g := (continuous_abs.measurable.comp
    (measurable_brownianTwoWallCompactTentForce σ κ T c p)).ennreal_ofReal
  have hForce (z : X × ℝ) : g (F z) = g' z.1 z.2 := by
    unfold g g' F
    rw [brownianTwoWallCompactTentForce_eq]
  let _ : IsMarkovKernel K := isMarkovKernel_brownianTwoWallMidpointCoordinateKernel σ T H hH p
  have hLaw : L = (η.fst ⊗ₘ K).map F := brownianSoftCompactTwoWallKernel_eq_midpoint_compProd σ hT H hH p
  have hLaw₀ : L = η.map F := brownianSoftCompactTwoWallKernel_eq_midpoint σ hT H p
  let _ : IsMarkovKernel (brownianSoftCompactTwoWallKernel σ hT H) :=
    isMarkovKernel_brownianSoftCompactTwoWallKernel σ hT H hH
  let _ : IsProbabilityMeasure L := inferInstanceAs (IsProbabilityMeasure (brownianSoftCompactTwoWallKernel σ hT H p))
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).1
    (hLaw₀ ▸ (inferInstance : IsProbabilityMeasure L))
  have : IsProbabilityMeasure η.fst := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let a := p.1.1
  let e := p.1.2
  have mRes : MeasurableSet {r : X | r (T/2) = (a/σ+e/σ)/2} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have hRes : ∀ᵐ r ∂ρ, r (T/2) = (a/σ+e/σ)/2 := by
    unfold ρ brownianTwoWallMidpointResidualLaw
    rw [ae_map_iff (measurable_brownianBridgeMidpointResidual T (a/σ) (e/σ)).aemeasurable mRes]
    exact ae_of_all _ (brownianBridgeMidpointResidual_at_midpoint hT (a/σ) (e/σ))
  have hProduct : ∀ᵐ z ∂ρ.prod G, z.1 (T/2) = (a/σ+e/σ)/2 :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst mRes)).2
      (hRes.mono fun _ hr ↦ ae_of_all _ fun _ ↦ hr)
  have hηAbs : η ≪ ρ.prod G :=
    (withDensity_absolutelyContinuous (ρ.prod G) W).smul_left _
  have hηRes : ∀ᵐ r ∂η.fst, r (T/2) = (a/σ+e/σ)/2 :=
    (ae_map_iff measurable_fst.aemeasurable mRes).2 (hηAbs.ae_le hProduct)
  have hEvent (r : X) (hr : r (T/2) = (a/σ+e/σ)/2) :
      Prod.mk r ⁻¹' (F ⁻¹' E) = {x | b ≤ |x|} := by
    ext x
    have hMidEq : σ*((a/σ+e/σ)/2) = (a+e)/2 := by field_simp [hσ.ne']
    have hEval : F (r,x) t = (a+e)/2+σ*x := by
      change σ*(r (T/2)+x*brownianBridgeMidpointTent T (T/2)) = _
      rw [hr,brownianBridgeMidpointTent_at_midpoint hT,mul_one,mul_add,hMidEq]
    change σ*b ≤ |F (r,x) t-(a+e)/2| ↔ _
    rw [hEval,add_sub_cancel_left,abs_mul,abs_of_pos hσ]
    exact mul_le_mul_iff_right₀ hσ
  have hForceBound (r : X) : ENNReal.ofReal ((v:ℝ)*(∫ x, |brownianTwoWallMidpointForce σ κ T c p r x| ∂K r)/δ) ≤
      B*∫⁻ x, g (F (r,x)) ∂K r := by
    rw [show (v:ℝ)*(∫ x, |brownianTwoWallMidpointForce σ κ T c p r x| ∂K r)/δ =
      (v:ℝ)/δ*(∫ x, |brownianTwoWallMidpointForce σ κ T c p r x| ∂K r) by ring,
      ENNReal.ofReal_mul (div_nonneg v.coe_nonneg hδ.le)]
    gcongr
    let f (x : ℝ) := |brownianTwoWallMidpointForce σ κ T c p r x|
    simp_rw [hForce,g']
    change ENNReal.ofReal (∫ x, f x ∂K r) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂K r
    by_cases hi : Integrable f (K r)
    · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _)]
    · rw [integral_undef hi,ENNReal.ofReal_zero]
      exact zero_le
  change L E ≤ A+B*∫⁻ q, g q ∂L
  have mgF : Measurable (fun z : X × ℝ ↦ g (F z)) := mg.comp mF
  rw [hLaw,Measure.map_apply mF mE,Measure.compProd_apply (mF mE),lintegral_map mg mF,Measure.lintegral_compProd mgF]
  have mForce : Measurable (fun r : X ↦ ∫⁻ x, g (F (r,x)) ∂K r) := mgF.lintegral_kernel_prod_right'
  have hInt : (∫⁻ r, A+B*∫⁻ x, g (F (r,x)) ∂K r ∂η.fst) =
      A+B*(∫⁻ r, ∫⁻ x, g (F (r,x)) ∂K r ∂η.fst) := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ mForce]
  rw [← hInt]
  apply lintegral_mono_ae
  filter_upwards [hηRes] with r hr
  rw [hEvent r hr]
  exact (brownianTwoWallMidpointCoordinateKernel_abs_le_tail_force σ hκ hT c p r hd hδ).trans
    (add_le_add le_rfl (hForceBound r))

end HalfSpaceKPZ

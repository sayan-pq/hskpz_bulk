module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeCentralEnergy

/-! # Full-window soft interaction weighted by the midpoint tent -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

/-- Soft interaction integrated against the midpoint tent, whose vanishing
at the pinned endpoints matches central Green increments. -/
@[expose] def bridgeTentEnergy (T : ℝ≥0) (H : C(ℝ,ℝ)) (f g : C(ℝ≥0,ℝ)) : ℝ :=
  ∫ t in Icc (0:ℝ) (T:ℝ), brownianBridgeMidpointTent T t.toNNReal * H (g t.toNNReal-f t.toNNReal)

theorem measurable_bridgeTentEnergy (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (fun z : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦ bridgeTentEnergy T H z.1 z.2) := by
  let X := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  have mG : Measurable (fun z : X × ℝ ↦ z.1.2 z.2.toNNReal) := continuous_eval.measurable.comp
    (measurable_fst.snd.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have mF : Measurable (fun z : X × ℝ ↦ z.1.1 z.2.toNNReal) := continuous_eval.measurable.comp
    (measurable_fst.fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have mU : Measurable (fun z : X × ℝ ↦ brownianBridgeMidpointTent T z.2.toNNReal) :=
    (brownianBridgeMidpointTent T).continuous.measurable.comp (continuous_real_toNNReal.measurable.comp measurable_snd)
  exact (mU.mul (H.continuous.measurable.comp (mG.sub mF))).stronglyMeasurable.integral_prod_right'.measurable

theorem bridgeTentEnergy_nonneg {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (f g : C(ℝ≥0,ℝ)) : 0 ≤ bridgeTentEnergy T H f g :=
  integral_nonneg fun _ ↦ mul_nonneg (brownianBridgeMidpointTent_nonneg hT _) (hH _)

theorem bridgeTentEnergy_eq_of_eqOn {T : ℝ≥0} (H : C(ℝ,ℝ)) {f F g G : C(ℝ≥0,ℝ)}
    (hf : EqOn f F (Iic T)) (hg : EqOn g G (Iic T)) :
    bridgeTentEnergy T H f g = bridgeTentEnergy T H F G := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have h : t.toNNReal ∈ Iic T := (Real.toNNReal_le_iff_le_coe).2 ht.2
  change brownianBridgeMidpointTent T t.toNNReal*H (g t.toNNReal-f t.toNNReal) =
    brownianBridgeMidpointTent T t.toNNReal*H (G t.toNNReal-F t.toNNReal)
  rw [hf h,hg h]

private theorem brownianBridgeMidpointTent_le_one (T t : ℝ≥0) :
    brownianBridgeMidpointTent T t ≤ 1 := by
  change 2*min (((min t T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min t T:ℝ≥0):ℝ)/(T:ℝ)) ≤ 1
  set x := ((min t T:ℝ≥0):ℝ)/(T:ℝ)
  linarith only [min_le_left x (1-x),min_le_right x (1-x)]

/-- A common tent lift gains weight by the full tent-weighted
interaction energy, without a boundary contribution. -/
theorem bridgeSoftInteraction_upwardGain_tentEnergy {T : ℝ≥0} (hT : 0 < T)
    {κ σ : ℝ} (hκ : 0 ≤ κ) (_hσ : 0 ≤ σ) (c : ℝ≥0) (hc : 0 < c)
    (f g : C(ℝ≥0,ℝ)) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    let u := (σ/(c:ℝ)) • brownianBridgeMidpointTent T
    ENNReal.ofReal (exp ((1-exp (-σ))*bridgeTentEnergy T H f g)) *
      brownianSoftBridgeInteraction T H f g ≤ brownianSoftBridgeInteraction T H (f+u) g := by
  intro H u
  let F (t : ℝ) := H (g t.toNNReal-f t.toNNReal)
  let L (t : ℝ) := H (g t.toNNReal-(f+u) t.toNNReal)
  let S := Icc (0:ℝ) (T:ℝ)
  let θ (t : ℝ) := brownianBridgeMidpointTent T t.toNNReal
  let Q := 1-exp (-σ)
  have hcR : (0:ℝ) < c := hc
  have cθ : Continuous θ := (brownianBridgeMidpointTent T).continuous.comp continuous_real_toNNReal
  have cF : Continuous F := by unfold F; fun_prop
  have cL : Continuous L := by unfold L; fun_prop
  have iF : IntegrableOn F S := cF.integrableOn_Icc
  have iL : IntegrableOn L S := cL.integrableOn_Icc
  have hθ (t : ℝ) : 0 ≤ θ t ∧ θ t ≤ 1 :=
    ⟨brownianBridgeMidpointTent_nonneg hT _,brownianBridgeMidpointTent_le_one _ _⟩
  have hDiff (t : ℝ) : F t-L t = F t*(1-exp (-σ*θ t)) := by
    have hEq : (c:ℝ)*(g t.toNNReal-(f+u) t.toNNReal) =
      (c:ℝ)*(g t.toNNReal-f t.toNNReal)+(-σ*θ t) := by
      rw [add_apply]
      change (c:ℝ)*(g t.toNNReal-(f t.toNNReal+(σ/(c:ℝ))*θ t)) = _
      field_simp [hcR.ne']
      ring
    change κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-f t.toNNReal)))-
      κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-(f+u) t.toNNReal))) = _
    rw [hEq,exp_add]
    change _ = κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-f t.toNNReal)))*(1-exp (-σ*θ t))
    ring
  have hQ (t : ℝ) : Q*(θ t*F t) ≤ F t-L t := by
    rw [hDiff,← mul_assoc,mul_comm (Q*θ t)]
    apply mul_le_mul_of_nonneg_left _ (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _)
    have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-σ))
      (sub_nonneg.mpr (hθ t).2) (hθ t).1 (sub_add_cancel 1 (θ t))
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
    change (1-exp (-σ))*θ t ≤ 1-exp (-σ*θ t)
    rw [mul_comm (-σ)]
    linarith only [h]
  have hInt : Q*(∫ t in S,θ t*F t) ≤ (∫ t in S,F t)-(∫ t in S,L t) := by
    rw [← integral_sub iF iL,← integral_const_mul]
    exact setIntegral_mono_on (((cθ.mul cF).const_mul Q).integrableOn_Icc)
      (iF.sub iL) measurableSet_Icc (fun t _ ↦ hQ t)
  change ENNReal.ofReal (exp (Q*(∫ t in S,θ t*F t)))*ENNReal.ofReal (exp (-(∫ t in S,F t))) ≤
    ENNReal.ofReal (exp (-(∫ t in S,L t)))
  rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hInt]))

end HalfSpaceKPZ

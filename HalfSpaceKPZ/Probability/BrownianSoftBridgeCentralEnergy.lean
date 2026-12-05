module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeMidpointReference

/-! # Tail bound for the actual interaction energy of a capped top bridge -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Integrated interaction on the central half of a bridge window. -/
@[expose] def bridgeCentralEnergy (T : ℝ≥0) (H : C(ℝ,ℝ)) (f g : C(ℝ≥0,ℝ)) : ℝ :=
  ∫ t in Icc ((T:ℝ)/4) (3*(T:ℝ)/4), H (g t.toNNReal-f t.toNNReal)

theorem measurable_bridgeCentralEnergy (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (fun z : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦ bridgeCentralEnergy T H z.1 z.2) := by
  let X := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)
  have mG : Measurable (fun z : X × ℝ ↦ z.1.2 z.2.toNNReal) :=
    continuous_eval.measurable.comp (measurable_fst.snd.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have mF : Measurable (fun z : X × ℝ ↦ z.1.1 z.2.toNNReal) :=
    continuous_eval.measurable.comp (measurable_fst.fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  exact (H.continuous.measurable.comp (mG.sub mF)).stronglyMeasurable.integral_prod_right'.measurable

private theorem central_window_subset (T : ℝ≥0) :
    Icc ((T:ℝ)/4) (3*(T:ℝ)/4) ⊆ Icc (0:ℝ) (T:ℝ) := by
  intro t ht
  have h₁ : (T:ℝ)/4 ≤ t := ht.1
  have h₂ : t ≤ 3*(T:ℝ)/4 := ht.2
  exact ⟨by linarith only [h₁,NNReal.coe_nonneg T],by linarith only [h₂,NNReal.coe_nonneg T]⟩

theorem bridgeCentralEnergy_eq_of_eqOn {T : ℝ≥0} (H : C(ℝ,ℝ)) {f F g G : C(ℝ≥0,ℝ)}
    (hf : EqOn f F (Iic T)) (hg : EqOn g G (Iic T)) :
    bridgeCentralEnergy T H f g = bridgeCentralEnergy T H F G := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have h : t.toNNReal ∈ Iic T := (Real.toNNReal_le_iff_le_coe).2 (central_window_subset T ht).2
  change H (g t.toNNReal-f t.toNNReal) = H (G t.toNNReal-F t.toNNReal)
  rw [hf h,hg h]

/-- Raising the upper trace increases soft weight by an exponential in
the actual central interaction energy. -/
theorem bridgeSoftInteraction_upwardGain_centralEnergy {T : ℝ≥0} {κ α : ℝ}
    (hκ : 0 ≤ κ) (_hα : 0 ≤ α) (c : ℝ≥0) (f g u : C(ℝ≥0,ℝ))
    (hU : ∀ s ≤ T, 0 ≤ u s)
    (hUS : ∀ t ∈ Icc ((T:ℝ)/4) (3*(T:ℝ)/4), α ≤ u t.toNNReal) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    ENNReal.ofReal (exp ((1-exp (-(c:ℝ)*α))*bridgeCentralEnergy T H f g)) *
      brownianSoftBridgeInteraction T H f g ≤ brownianSoftBridgeInteraction T H (f+u) g := by
  intro H
  let F (t : ℝ) := H (g t.toNNReal-f t.toNNReal)
  let L (t : ℝ) := H (g t.toNNReal-(f+u) t.toNNReal)
  let S := Icc ((T:ℝ)/4) (3*(T:ℝ)/4)
  let S₀ := Icc (0:ℝ) (T:ℝ)
  let Q := 1-exp (-(c:ℝ)*α)
  have cF : Continuous F := by unfold F; fun_prop
  have cL : Continuous L := by unfold L; fun_prop
  have iF : IntegrableOn F S₀ := cF.integrableOn_Icc
  have iL : IntegrableOn L S₀ := cL.integrableOn_Icc
  have hDiff (t : ℝ) : F t-L t = F t*(1-exp (-(c:ℝ)*u t.toNNReal)) := by
    have hEq : (c:ℝ)*(g t.toNNReal-(f+u) t.toNNReal) =
      (c:ℝ)*(g t.toNNReal-f t.toNNReal)+(-(c:ℝ)*u t.toNNReal) := by rw [add_apply]; ring
    change κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-f t.toNNReal)))-
      κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-(f+u) t.toNNReal))) = _
    rw [hEq,exp_add]
    change _ = κ*((c:ℝ)^2*exp ((c:ℝ)*(g t.toNNReal-f t.toNNReal)))*(1-exp (-(c:ℝ)*u t.toNNReal))
    ring
  have hOne {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1-exp (-(c:ℝ)*x) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c.property) hx))
  have hDNon : ∀ᵐ t ∂volume.restrict S₀, 0 ≤ F t-L t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := (T:ℝ)))] with t ht
    rw [hDiff]
    exact mul_nonneg (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _)
      (hOne (hU _ ((Real.toNNReal_le_iff_le_coe).2 ht.2)))
  have hQ (t : ℝ) (ht : t ∈ S) : Q*F t ≤ F t-L t := by
    rw [hDiff,mul_comm Q]
    apply mul_le_mul_of_nonneg_left _ (scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _)
    exact sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hUS t ht) (neg_nonpos.mpr c.property))) 1
  have hInt : Q*(∫ t in S,F t) ≤ (∫ t in S₀,F t)-(∫ t in S₀,L t) := by
    rw [← integral_sub iF iL,← integral_const_mul]
    calc
      _ ≤ ∫ t in S, F t-L t := setIntegral_mono_on ((cF.const_mul Q).integrableOn_Icc)
        ((iF.sub iL).mono_set (central_window_subset T)) measurableSet_Icc hQ
      _ ≤ ∫ t in S₀, F t-L t :=
        integral_mono_measure (Measure.restrict_mono (central_window_subset T) le_rfl) hDNon (iF.sub iL)
  change ENNReal.ofReal (exp (Q*(∫ t in S,F t)))*ENNReal.ofReal (exp (-(∫ t in S₀,F t))) ≤
    ENNReal.ofReal (exp (-(∫ t in S₀,L t)))
  rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hInt]))

end HalfSpaceKPZ

module

public import HalfSpaceKPZ.Probability.BrownianCompactTube
public import HalfSpaceKPZ.Polymer.DirichletBridgeRestriction
import Mathlib.Probability.HasLaw

/-! # No atom at contact for two ordered Brownian bridges -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private def normalizedClosedBridgeGap {T : ℝ≥0} (x₁ x₂ y₁ y₂ : ℝ)
    (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) : C(Icc (0:ℝ) T,ℝ) :=
  (√2)⁻¹ • (brownianClosedBridge (x₂,0) (y₂,T) p.1 -
    brownianClosedBridge (x₁,0) (y₁,T) p.2)

/-- The gap of two independent Brownian bridge paths, divided by `√2`,
is a standard bridge between the normalized endpoint gaps. -/
theorem map_brownianPathLaw_prod_normalizedClosedBridgeGap (T : ℝ≥0) (x₁ x₂ y₁ y₂ : ℝ) :
    (brownianPathLaw.prod brownianPathLaw).map
      (fun p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦
        (√2)⁻¹ • (brownianClosedBridge (x₂,0) (y₂,T) p.1 -
          brownianClosedBridge (x₁,0) (y₁,T) p.2)) =
      brownianClosedBridgeLaw ((√2)⁻¹*(x₂-x₁),0) ((√2)⁻¹*(y₂-y₁),T) := by
  let μ := brownianPathLaw
  let D (p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (√2)⁻¹ • (p.1-p.2)
  let B := brownianClosedBridge ((√2)⁻¹*(x₂-x₁),0) ((√2)⁻¹*(y₂-y₁),T)
  have mD : Measurable D := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _
  have mB : Measurable B := measurable_brownianClosedBridge _ _
  have he : normalizedClosedBridgeGap (T := T) x₁ x₂ y₁ y₂ = B ∘ D := by
    funext p
    ext t
    simp only [normalizedClosedBridgeGap,B,D,Function.comp_apply,smul_apply,
      smul_eq_mul,sub_apply,brownianClosedBridge,ContinuousMap.coe_mk,
      brownianBridgePath,bridge,centeredBridge]
    ring
  change (μ.prod μ).map (normalizedClosedBridgeGap x₁ x₂ y₁ y₂) = μ.map B
  rw [he,← Measure.map_map mB mD,map_brownianPathLaw_prod_normalized_difference]

private theorem ae_bridgeStrictlyPositive_iff_nonneg (a b : SpaceTime) (hab : a.2 < b.2)
    (ha : 0 < a.1) (hb : 0 < b.1) :
    ∀ᵐ f ∂brownianClosedBridgeLaw a b, (∀ t, 0 < f t) ↔ ∀ t, 0 ≤ f t := by
  have hsub : bridgeStrictlyPositive a b ⊆ bridgeAboveLevel a b 0 := fun _ hp t ↦ (hp t).le
  have he := ae_eq_of_subset_of_measure_ge hsub
    (brownianClosedBridgeLaw_strictlyPositive_eq_nonnegative a b hab ha hb).ge
    (measurableSet_bridgeStrictlyPositive a b hab).nullMeasurableSet (by finiteness)
  exact he

private theorem measurable_normalizedClosedBridgeGap (T : ℝ≥0) (x₁ x₂ y₁ y₂ : ℝ) :
    Measurable (normalizedClosedBridgeGap (T := T) x₁ x₂ y₁ y₂) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp ((measurable_brownianClosedBridge _ _).comp measurable_fst)).sub
      ((ContinuousMap.measurable_eval t).comp ((measurable_brownianClosedBridge _ _).comp measurable_snd))).const_mul _

/-- Two independent bridges with strictly ordered endpoints almost surely
cannot touch without crossing. The first Brownian noise drives the upper line. -/
theorem ae_brownianBridgePair_strict_iff_weak {T : ℝ≥0} (hT : 0 < T)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    ∀ᵐ p ∂(brownianPathLaw.prod brownianPathLaw),
      (∀ t ≤ T, brownianBridgePath T x₁ y₁ p.2 t < brownianBridgePath T x₂ y₂ p.1 t) ↔
      ∀ t ≤ T, brownianBridgePath T x₁ y₁ p.2 t ≤ brownianBridgePath T x₂ y₂ p.1 t := by
  let a : SpaceTime := ((√2)⁻¹*(x₂-x₁),0)
  let b : SpaceTime := ((√2)⁻¹*(y₂-y₁),T)
  have hs : 0 < (√(2:ℝ))⁻¹ := by positivity
  have hab : a.2 < b.2 := by exact_mod_cast hT
  have ha : 0 < a.1 := mul_pos hs (sub_pos.mpr hx)
  have hb : 0 < b.1 := mul_pos hs (sub_pos.mpr hy)
  have h := ae_bridgeStrictlyPositive_iff_nonneg a b hab ha hb
  have hm : (brownianPathLaw.prod brownianPathLaw).map (normalizedClosedBridgeGap (T := T) x₁ x₂ y₁ y₂) =
      brownianClosedBridgeLaw a b := map_brownianPathLaw_prod_normalizedClosedBridgeGap T x₁ x₂ y₁ y₂
  rw [← hm] at h
  filter_upwards [(Measure.tendsto_ae_map
    (measurable_normalizedClosedBridgeGap T x₁ x₂ y₁ y₂).aemeasurable).eventually h] with p hp
  have hval (t : Icc (0:ℝ) T) : normalizedClosedBridgeGap (T := T) x₁ x₂ y₁ y₂ p t =
      (√2)⁻¹*(brownianBridgePath T x₂ y₂ p.1 t.val.toNNReal -
        brownianBridgePath T x₁ y₁ p.2 t.val.toNNReal) := by
    simp [normalizedClosedBridgeGap,brownianClosedBridge]
  have hstrict : (∀ t : Icc (0:ℝ) T, 0 < normalizedClosedBridgeGap (T := T) x₁ x₂ y₁ y₂ p t) ↔
      ∀ t ≤ T, brownianBridgePath T x₁ y₁ p.2 t < brownianBridgePath T x₂ y₂ p.1 t := by
    simp only [hval,mul_pos_iff_of_pos_left hs,sub_pos]
    constructor
    · intro h t ht
      simpa only [Real.toNNReal_coe] using h ⟨t,by exact_mod_cast (show (0:ℝ≥0) ≤ t from zero_le),
        by exact_mod_cast ht⟩
    · intro h t
      exact h t.val.toNNReal (by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal t.property.2)
  have hWeak : (∀ t : Icc (0:ℝ) T, 0 ≤ normalizedClosedBridgeGap (T := T) x₁ x₂ y₁ y₂ p t) ↔
      ∀ t ≤ T, brownianBridgePath T x₁ y₁ p.2 t ≤ brownianBridgePath T x₂ y₂ p.1 t := by
    simp only [hval,mul_nonneg_iff_of_pos_left hs,sub_nonneg]
    constructor
    · intro h t ht
      simpa only [Real.toNNReal_coe] using h ⟨t,by exact_mod_cast (show (0:ℝ≥0) ≤ t from zero_le),
        by exact_mod_cast ht⟩
    · intro h t
      exact h t.val.toNNReal (by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal t.property.2)
  exact hstrict.symm.trans (hp.trans hWeak)

/-- The no-tangency statement for all selected pairs of a finite family of
independent Brownian bridges with strictly ordered endpoints. -/
theorem ae_brownianBridgeFamily_strict_iff_weak {ι : Type*} [Fintype ι] {n : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (x y : ι → ℝ) (l r : Fin n → ι)
    (hx : ∀ a,x (l a) < x (r a)) (hy : ∀ a,y (l a) < y (r a)) :
    ∀ᵐ p ∂(Measure.pi fun _ : ι ↦ brownianPathLaw),
      ∀ a, (∀ t ≤ T, brownianBridgePath T (x (l a)) (y (l a)) (p (l a)) t <
        brownianBridgePath T (x (r a)) (y (r a)) (p (r a)) t) ↔
      ∀ t ≤ T, brownianBridgePath T (x (l a)) (y (l a)) (p (l a)) t ≤
        brownianBridgePath T (x (r a)) (y (r a)) (p (r a)) t := by
  classical
  let μ := Measure.pi fun _ : ι ↦ brownianPathLaw
  have hEval (i : ι) : μ.map (fun p ↦ p i) = brownianPathLaw := by rw [Measure.pi_map_eval]; simp
  have hInd := iIndepFun_pi (μ := fun _ : ι ↦ brownianPathLaw) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  apply ae_all_iff.mpr
  intro a
  have hne : r a ≠ l a := fun e ↦ (hx a).ne (congrArg x e.symm)
  let P (p : ι → C(ℝ≥0,ℝ)) := (p (r a),p (l a))
  have mP : Measurable P := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hm : μ.map P = brownianPathLaw.prod brownianPathLaw := by
    change μ.map (fun p ↦ (p (r a),p (l a))) = _
    rw [(hInd.indepFun hne).map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (measurable_pi_apply _).aemeasurable,hEval,hEval]
  have h := ae_brownianBridgePair_strict_iff_weak hT (hx a) (hy a)
  rw [← hm] at h
  exact (Measure.tendsto_ae_map mP.aemeasurable).eventually h

end HalfSpaceKPZ.Polymer

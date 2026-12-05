module

public import HalfSpaceKPZ.Polymer.IndependentSpatialWindow
import HalfSpaceKPZ.Probability.Limits
import Mathlib.Tactic.Linarith

/-! # Asymptotic independence from jointly coupled independent proxies -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Weak marginal limits combine as a product when every sufficiently
late pair admits a coupled independent approximation at arbitrarily small
distance in probability. -/
theorem tendstoInDistribution_pair_of_approximate_independence
    {Ω Ω₁ Ω₂ E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [Nonempty F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν₁ : Measure Ω₁} [IsProbabilityMeasure ν₁]
    {ν₂ : Measure Ω₂} [IsProbabilityMeasure ν₂]
    {L : ℕ → Ω → E} {R : ℕ → Ω → F} {L₀ : Ω₁ → E} {R₀ : Ω₂ → F}
    (mL : ∀ n, Measurable (L n)) (mR : ∀ n, Measurable (R n))
    (mL₀ : Measurable L₀) (mR₀ : Measurable R₀)
    (hL : TendstoInDistribution L atTop L₀ (fun _ ↦ μ) ν₁)
    (hR : TendstoInDistribution R atTop R₀ (fun _ ↦ μ) ν₂)
    (hApprox : ∀ r > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∃ (A : Ω → E) (B : Ω → F), Measurable A ∧ Measurable B ∧ IndepFun A B μ ∧
        μ.real {ω | r ≤ dist (A ω,B ω) (L n ω,R n ω)} ≤ ε) :
    TendstoInDistribution (fun n ω ↦ (L n ω,R n ω)) atTop
      (fun p : Ω₁ × Ω₂ ↦ (L₀ p.1,R₀ p.2)) (fun _ ↦ μ) (ν₁.prod ν₂) := by
  let X (n : ℕ) (ω : Ω) := (L n ω,R n ω)
  let Y (n : ℕ) (ω : Ω × Ω) := (L n ω.1,R n ω.2)
  have mX n : Measurable (X n) := (mL n).prodMk (mR n)
  have mY n : Measurable (Y n) := ((mL n).comp measurable_fst).prodMk ((mR n).comp measurable_snd)
  have hProd := tendstoInDistribution_prod_sources hL hR mL mL₀ mR mR₀
  refine ⟨fun n ↦ (mX n).aemeasurable,hProd.aemeasurable_limit,?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨M,hM⟩ ⟨K,hK⟩
  have hM₀ : 0 ≤ M := dist_nonneg.trans (hM (Classical.choice inferInstance) (Classical.choice inferInstance))
  have hP := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hProd.tendsto) f ⟨M,hM⟩ ⟨K,hK⟩
  change Tendsto (fun n ↦ ∫ p, f p ∂(μ.prod μ).map (Y n)) atTop
    (𝓝 (∫ p, f p ∂(ν₁.prod ν₂).map (fun w ↦ (L₀ w.1,R₀ w.2)))) at hP
  have hDiff : Tendsto (fun n ↦ (∫ p, f p ∂μ.map (X n)) - ∫ p, f p ∂(μ.prod μ).map (Y n))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r := ε/(8*((K:ℝ)+1))
    let η := ε/(12*(M+1))
    have hr : 0 < r := by unfold r; positivity
    have hη : 0 < η := by unfold η; positivity
    have hSmall : 2*(K:ℝ)*r+3*M*η ≤ ε/2 := by
      have hr' : 2*(K:ℝ)*r ≤ ε/4 := by
        dsimp only [r]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      have hη' : 3*M*η ≤ ε/4 := by
        dsimp only [η]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      linarith only [hr',hη']
    filter_upwards [hApprox r hr η hη] with n hn
    obtain ⟨A,B,mA,mB,hAB,hNear⟩ := hn
    let P (ω : Ω) := (A ω,B ω)
    let Q (ω : Ω × Ω) := (A ω.1,B ω.2)
    have mP : Measurable P := mA.prodMk mB
    have mQ : Measurable Q := (mA.comp measurable_fst).prodMk (mB.comp measurable_snd)
    have hEq : μ.map P = (μ.prod μ).map Q :=
      (hAB.map_prod_eq_prod_map_map mA.aemeasurable mB.aemeasurable).trans
        (Measure.map_prod_map μ μ mA mB)
    let U : Set Ω := {ω | r ≤ dist (A ω) (L n ω)}
    let V : Set Ω := {ω | r ≤ dist (B ω) (R n ω)}
    have hU : μ.real U ≤ η := by
      refine (measureReal_mono (s₁ := U) ?_).trans hNear
      intro ω hω
      change r ≤ dist (A ω,B ω) (L n ω,R n ω)
      rw [Prod.dist_eq]
      exact le_max_of_le_left hω
    have hV : μ.real V ≤ η := by
      refine (measureReal_mono (s₁ := V) ?_).trans hNear
      intro ω hω
      change r ≤ dist (A ω,B ω) (L n ω,R n ω)
      rw [Prod.dist_eq]
      exact le_max_of_le_right hω
    have hNearProd : (μ.prod μ).real {ω | r ≤ dist (Q ω) (Y n ω)} ≤ 2*η := by
      rw [show {ω | r ≤ dist (Q ω) (Y n ω)} = U ×ˢ univ ∪ univ ×ˢ V by
        ext ω
        simp only [U,V,Q,Y,mem_ofPred_eq,Prod.dist_eq,le_max_iff,mem_union,mem_prod,mem_univ,
          and_true,true_and]]
      refine (measureReal_union_le _ _).trans ?_
      simp only [measureReal_prod_prod,probReal_univ,mul_one,one_mul]
      linarith only [hU,hV]
    have hA := (abs_integral_map_sub_le_of_coupling (μ := μ) mP (mX n) hM hK hr).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hNear hM₀))
    have hB := (abs_integral_map_sub_le_of_coupling (μ := μ.prod μ) mQ (mY n) hM hK hr).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hNearProd hM₀))
    rw [← hEq,abs_sub_comm] at hB
    rw [Real.dist_eq,sub_zero]
    exact (abs_sub_le _ (∫ p, f p ∂μ.map P) _).trans_lt (by linarith only [hA,hB,hSmall,hε])
  have hS := hDiff.add hP
  rw [zero_add] at hS
  exact hS.congr (fun n ↦ sub_add_cancel _ _)

end HalfSpaceKPZ.Polymer

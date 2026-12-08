import AggarwalHuang.TopBridgeCouplingLift
import AggarwalHuang.FreeBridgeHeightComparison

/-!
# Quantile brackets from the two boundary-removal couplings

The lower and upper comparisons may use different couplings. Their
marginals determine a joint bracket probability for the original law.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def finiteBridgeLowerQuantileEvent (n r : ℕ) (t : UnitTime) (s : ℝ)
    (γ : ℤ → EReal) (m : ℕ → ℕ) (e : ℝ) : Set (Block n) :=
  {p | ∀ i : Fin (n+1), i.val < r →
    γ ((i.val:ℤ)+1+(m i.val:ℤ))-(e:EReal) ≤ ((s*p i t:ℝ):EReal)}

def finiteBridgeUpperQuantileEvent (n r : ℕ) (t : UnitTime) (s : ℝ)
    (γ : ℤ → EReal) (m : ℕ → ℕ) (e : ℝ) : Set (Block n) :=
  {p | ∀ i : Fin (n+1), i.val < r →
    ((s*p i t:ℝ):EReal) ≤ γ ((i.val:ℤ)+1-(m i.val:ℤ))+(e:EReal)}

def finiteBridgeQuantileEvent (n r : ℕ) (t : UnitTime) (s : ℝ)
    (γ : ℤ → EReal) (m : ℕ → ℕ) (e : ℝ) : Set (Block n) :=
  finiteBridgeLowerQuantileEvent n r t s γ m e ∩
    finiteBridgeUpperQuantileEvent n r t s γ m e

theorem isClosed_finiteBridgeLowerQuantileEvent (n r : ℕ) (t : UnitTime) (s : ℝ)
    (γ : ℤ → EReal) (m : ℕ → ℕ) (e : ℝ) :
    IsClosed (finiteBridgeLowerQuantileEvent n r t s γ m e) := by
  unfold finiteBridgeLowerQuantileEvent
  simp only [setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_coe_real_ereal.comp (by fun_prop))

theorem isClosed_finiteBridgeUpperQuantileEvent (n r : ℕ) (t : UnitTime) (s : ℝ)
    (γ : ℤ → EReal) (m : ℕ → ℕ) (e : ℝ) :
    IsClosed (finiteBridgeUpperQuantileEvent n r t s γ m e) := by
  unfold finiteBridgeUpperQuantileEvent
  simp only [setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (continuous_coe_real_ereal.comp (by fun_prop)) continuous_const

theorem isClosed_finiteBridgeQuantileEvent (n r : ℕ) (t : UnitTime) (s : ℝ)
    (γ : ℤ → EReal) (m : ℕ → ℕ) (e : ℝ) :
    IsClosed (finiteBridgeQuantileEvent n r t s γ m e) :=
  (isClosed_finiteBridgeLowerQuantileEvent ..).inter (isClosed_finiteBridgeUpperQuantileEvent ..)

private theorem marginal_failure_of_coupling {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (π : Measure (X × Y))
    (hL : π.fst=μ) (hR : π.snd=ν)
    {A : Set X} {B : Set Y} {C : Set (X × Y)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hImp : ∀ p ∈ C, p.2 ∈ B → p.1 ∈ A) :
    μ Aᶜ ≤ π Cᶜ+ν Bᶜ := by
  have hSub : Prod.fst ⁻¹' Aᶜ ⊆ Cᶜ ∪ Prod.snd ⁻¹' Bᶜ := by
    intro p hp
    by_cases hC : p ∈ C
    · exact Or.inr fun hP => hp (hImp p hC hP)
    · exact Or.inl hC
  rw [← hL,Measure.fst,Measure.map_apply measurable_fst hA.compl]
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [← Measure.map_apply measurable_snd hB.compl]
  change π Cᶜ+π.snd Bᶜ=π Cᶜ+ν Bᶜ
  rw [hR]

/-- A pathwise free-below-wall coupling and a preliminary near-order
coupling transfer the same free-law rank brackets to the wall law. -/
theorem finiteBridgeQuantile_failure_of_two_couplings
    {n r : ℕ} {μ ν : Measure (Block n)} {t : UnitTime} {s e : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ e) (γ : ℤ → EReal) (m : ℕ → ℕ)
    (π : ProbabilityMeasure (Block n × Block n))
    (hπL : π.toMeasure.fst=μ) (hπR : π.toMeasure.snd=ν)
    (ρ : ProbabilityMeasure (Block n × Block n))
    (hρL : ρ.toMeasure.fst=ν) (hρR : ρ.toMeasure.snd=μ)
    (hρ : ∀ᵐ p ∂ρ.toMeasure, ∀ i : Fin (n+1), ∀ u : UnitTime, p.1 i u ≤ p.2 i u) :
    μ (finiteBridgeQuantileEvent n r t s γ m (s*e))ᶜ ≤
      π.toMeasure (finiteBridgeNearOrder (n+1) r e)ᶜ+
        2*ν (finiteBridgeQuantileEvent n r t s γ m 0)ᶜ := by
  let A := finiteBridgeLowerQuantileEvent n r t s γ m (s*e)
  let B := finiteBridgeUpperQuantileEvent n r t s γ m (s*e)
  let F := finiteBridgeQuantileEvent n r t s γ m 0
  have hF : MeasurableSet F := (isClosed_finiteBridgeQuantileEvent ..).measurableSet
  have hB : MeasurableSet B := (isClosed_finiteBridgeUpperQuantileEvent ..).measurableSet
  have hUpper : μ Bᶜ ≤ π.toMeasure (finiteBridgeNearOrder (n+1) r e)ᶜ+ν Fᶜ := by
    apply marginal_failure_of_coupling π.toMeasure hπL hπR hB hF
    intro p hp hFree i hi
    have hOrd := mul_le_mul_of_nonneg_left (hp i hi t) hs
    have hFree' := hFree.2 i hi
    simp only [EReal.coe_zero,add_zero] at hFree'
    have hAdd := add_le_add_left hFree' ((s*e:ℝ):EReal)
    rw [← EReal.coe_add] at hAdd
    exact (EReal.coe_le_coe_iff.mpr (show s*p.1 i t ≤ s*p.2 i t+s*e by
      nlinarith only [hOrd])).trans hAdd
  have hLower : μ Aᶜ ≤ ν Fᶜ := by
    rw [← hρR,Measure.snd,Measure.map_apply measurable_snd
      (isClosed_finiteBridgeLowerQuantileEvent ..).measurableSet.compl,
      ← hρL,Measure.fst,Measure.map_apply measurable_fst hF.compl]
    apply measure_mono_ae
    filter_upwards [hρ] with p hp
    intro hBad hFree
    apply hBad
    intro i hi
    have hFree' := hFree.1 i hi
    simp only [EReal.coe_zero,sub_zero] at hFree'
    have hShift : γ ((i.val:ℤ)+1+(m i.val:ℤ))-((s*e:ℝ):EReal) ≤
        γ ((i.val:ℤ)+1+(m i.val:ℤ)) := by
      rw [sub_eq_add_neg]
      exact add_le_of_nonpos_right (by
        rw [← EReal.coe_neg]
        exact EReal.coe_zero ▸ EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (mul_nonneg hs he)))
    exact hShift.trans (hFree'.trans (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_left (hp i t) hs)))
  change μ (A ∩ B)ᶜ ≤ _
  rw [compl_inter]
  exact (measure_union_le _ _).trans ((add_le_add hLower hUpper).trans_eq (by ring))

end
end AggarwalHuang

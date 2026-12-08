import AggarwalHuang.TallRectangleInnerExterior
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Improved Hölder regularity and the initial coupling event

The three path events in Definitions 12.7 and 12.8 have closed height
constraints. An exterior event of high conditional probability is
obtained by applying the conditional expectation identity on the
exterior set with large failure probability.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

def tallFirstHolderBound (k i : ℕ) (L D t : ℝ) : ℝ :=
  let r := ((max (i+1) k : ℕ):ℝ)/(k:ℝ)
  L^tallRectangleChi*r^(1/3:ℝ)* |t|+4*Real.sqrt r*Real.sqrt |t|+(k:ℝ)^(-D)

def tallSecondHolderBound (k i : ℕ) (β R D t : ℝ) : ℝ :=
  let r := ((i:ℝ)+1)/(k:ℝ)
  R*(Real.sqrt r* |t| *(Real.log (R/|t|))^2+r^(2*β/3:ℝ)*Real.sqrt |t|+(k:ℝ)^(-D))

def tallImprovedHolderAllowance (k i : ℕ) (L D β R S t : ℝ) : ℝ :=
  if L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ)+1 then
    min (tallFirstHolderBound k i L D t) (tallSecondHolderBound k i β R D t)
  else
    tallFirstHolderBound k i L D t

/-- The IHR event in Definition 12.7. Ranked curves are indexed from zero. -/
def tallImprovedHolderEvent (k n : ℕ) (L D A β R S : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ s ∈ Icc (-A) A, ∀ t ∈ Icc (-A) A,
    |X i (t*onScaleTime k)-X i (s*onScaleTime k)| ≤
      onScaleTime k^2*tallImprovedHolderAllowance k i L D β R S (t-s)}

theorem isClosed_tallImprovedHolderEvent (k n : ℕ) (L D A β R S : ℝ) :
    IsClosed (tallImprovedHolderEvent k n L D A β R S) := by
  unfold tallImprovedHolderEvent
  simp only [setOf_forall]
  repeat' apply isClosed_iInter; intro _
  exact isClosed_le (((continuous_eval_const _).comp (continuous_apply _)).sub
     ((continuous_eval_const _).comp (continuous_apply _))).abs continuous_const

/-- The full path location part of the ICE event. -/
def tallPathLocationEvent (k n : ℕ) (A B : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ s ∈ onScaleInterval k A, X i s ∈ tallRectangleLocation k i B}

theorem isClosed_tallPathLocationEvent (k n : ℕ) (A B : ℝ) :
    IsClosed (tallPathLocationEvent k n A B) := by
  unfold tallPathLocationEvent
  simp only [setOf_forall]
  repeat' apply isClosed_iInter; intro _
  exact isClosed_Icc.preimage ((continuous_eval_const _).comp (continuous_apply _))

/-- The ICE event in Definition 12.8. -/
def tallInitialCouplingEvent (k n : ℕ) (L D A B β R S : ℝ) : Set Ensemble :=
  tallImprovedHolderEvent k n L D A β R S ∩ tallPathLocationEvent k n A B

theorem isClosed_tallInitialCouplingEvent (k n : ℕ) (L D A B β R S : ℝ) :
    IsClosed (tallInitialCouplingEvent k n L D A B β R S) :=
  (isClosed_tallImprovedHolderEvent ..).inter (isClosed_tallPathLocationEvent ..)

theorem tallImprovedHolderEvent_mono_rank {k n n' : ℕ} {L D A β R S : ℝ} (h : n ≤ n') :
    tallImprovedHolderEvent k n' L D A β R S ⊆ tallImprovedHolderEvent k n L D A β R S :=
  fun _ hX i hi => hX i (hi.trans_le h)

theorem tallPathLocationEvent_mono_rank {k n n' : ℕ} {A B : ℝ} (h : n ≤ n') :
    tallPathLocationEvent k n' A B ⊆ tallPathLocationEvent k n A B :=
  fun _ hX i hi => hX i (hi.trans_le h)

/-- Conditional failure probability, using the exterior conditional
expectation of the indicator of failure. -/
def conditionalEventFailure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : MeasurableSpace X) (F : Set X) : X → ℝ :=
  μ[Fᶜ.indicator (fun _ => (1:ℝ))|m]

/-- The quantitative Markov step in Lemma 12.12. -/
theorem exists_exterior_event_of_small_failure {X : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {E F : Set X} (hE : MeasurableSet[m] E) (hF : MeasurableSet F)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hFail : μ (E \ F) ≤ ENNReal.ofReal (ε*δ)) :
    ∃ G : Set X, G ⊆ E ∧ MeasurableSet[m] G ∧ μ (E \ G) ≤ ENNReal.ofReal δ ∧
      ∀ x ∈ G, conditionalEventFailure μ m F x ≤ ε := by
  let f : X → ℝ := @conditionalEventFailure X m₀ μ m F
  let G := E ∩ {x | f x ≤ ε}
  let K := E \ G
  have hf : Measurable[m] f := stronglyMeasurable_condExp.measurable
  have hG : MeasurableSet[m] G := hE.inter (measurableSet_le hf measurable_const)
  have hK : MeasurableSet[m] K := hE.diff hG
  have hBad (x : X) (hx : x ∈ K) : ε ≤ f x :=
    (lt_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)).le
  have hIntF : Integrable (Fᶜ.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const (1:ℝ)).indicator hF.compl
  have hM : ε*μ.real K ≤ μ.real (K \ F) := calc
    ε*μ.real K = ∫ _ in K, ε ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ x in K, f x ∂μ := by
      apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
      exact (ae_restrict_mem (hm _ hK)).mono hBad
    _ = μ.real (K \ F) := by
      dsimp only [f,conditionalEventFailure]
      rw [setIntegral_condExp hm hIntF hK,integral_indicator hF.compl,
        setIntegral_const,smul_eq_mul,mul_one,measureReal_def,measureReal_def,
        Measure.restrict_apply hF.compl,inter_comm]
      rfl
  have hT : μ.real (K \ F) ≤ ε*δ := by
    have hS : K \ F ⊆ E \ F := fun _ hx => ⟨hx.1.1,hx.2⟩
    have h : μ (K \ F) ≤ ENNReal.ofReal (ε*δ) := (measure_mono hS).trans hFail
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mpr h).trans
      (by rw [ENNReal.toReal_ofReal (mul_nonneg hε.le hδ)])
  have hB : μ.real K ≤ δ := le_of_mul_le_mul_left (hM.trans hT) hε
  refine ⟨G,inter_subset_left,hG,?_,fun _ h => h.2⟩
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal hB

/-- Lemma 12.12 in the form used by §12.4, separating the proved
probabilistic step from the two quantitative path estimates. -/
theorem exists_tallInitialCouplingExterior {μ : Measure Ensemble} [IsFiniteMeasure μ]
    {a b : ℝ} {k m n n' : ℕ} (hn : n ≤ n') {L D A B β R S ε δ₁ δ₂ : ℝ}
    {E : Set Ensemble} (hE : MeasurableSet[exteriorSigma 0 m a b] E) (hε : 0 < ε)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hHolder : μ (E \ tallImprovedHolderEvent k n' L D A β R S) ≤ ENNReal.ofReal (ε*δ₁))
    (hLoc : μ (E \ tallPathLocationEvent k n A B) ≤ ENNReal.ofReal (ε*δ₂)) :
    ∃ G : Set Ensemble, G ⊆ E ∧ MeasurableSet[exteriorSigma 0 m a b] G ∧
      μ (E \ G) ≤ ENNReal.ofReal (δ₁+δ₂) ∧
      ∀ x ∈ G, conditionalEventFailure μ (exteriorSigma 0 m a b)
        (tallInitialCouplingEvent k n L D A B β R S) x ≤ ε := by
  apply exists_exterior_event_of_small_failure (exteriorSigma_le 0 m a b) hE
    (isClosed_tallInitialCouplingEvent ..).measurableSet hε (add_nonneg hδ₁ hδ₂)
  have hS : E \ tallInitialCouplingEvent k n L D A B β R S ⊆
      (E \ tallImprovedHolderEvent k n' L D A β R S) ∪ (E \ tallPathLocationEvent k n A B) := by
    intro X hX
    by_cases h : X ∈ tallImprovedHolderEvent k n' L D A β R S
    · right
      exact ⟨hX.1,fun hLoc => hX.2 ⟨tallImprovedHolderEvent_mono_rank hn h,hLoc⟩⟩
    · exact Or.inl ⟨hX.1,h⟩
  refine (measure_mono hS).trans ((measure_union_le (μ := μ) _ _).trans ((add_le_add hHolder hLoc).trans_eq ?_))
  rw [← ENNReal.ofReal_add (mul_nonneg hε.le hδ₁) (mul_nonneg hε.le hδ₂),mul_add]

end
end AggarwalHuang

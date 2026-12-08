import AggarwalHuang.HermiteEdgeCorrelation
import AggarwalHuang.HermiteCorrelationLimit
import AggarwalHuang.FiniteTimeTupleIntegral

/-!
# Correlations on a finite set of soft-edge observation times

Each time assignment reduces to the fixed-assignment factorial
moment identity. The finite-size correlation density vanishes on
assignments that request more ranks than the available labels.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.Airy
open scoped ENNReal

noncomputable section

def hermiteTimeAdmissible {T : Finset ℝ} {k : ℕ} (n : ℕ) (τ : Fin k → T) : Prop :=
  ∀ t : T, (Finset.univ.filter fun i => τ i = t).card ≤ n

theorem hermiteTimeAdmissible_of_le {T : Finset ℝ} {k n : ℕ} (hk : k ≤ n)
    (τ : Fin k → T) : hermiteTimeAdmissible n τ := by
  intro t
  exact (Finset.card_filter_le _ _).trans (by simpa)

def finiteHermiteCorrelationDensity (T : Finset ℝ) (n k : ℕ) (z : Fin k → T × ℝ) : ℝ := by
  classical
  exact if hermiteTimeAdmissible n (fun i => (z i).1)
    then rescaledHermiteCorrelationDensity T n k z else 0

theorem measurable_finiteHermiteCorrelationDensity (T : Finset ℝ) (n k : ℕ) :
    Measurable (finiteHermiteCorrelationDensity T n k) := by
  unfold finiteHermiteCorrelationDensity
  have hS : MeasurableSet {τ : Fin k → T | hermiteTimeAdmissible n τ} :=
    (Set.toFinite _).measurableSet
  exact Measurable.ite (hS.preimage (Measurable.of_eval fun _ => measurable_fst.comp
    (measurable_pi_apply _))) (measurable_rescaledHermiteCorrelationDensity T n k) measurable_const

@[simp]
theorem finiteHermiteCorrelationDensity_eq_of_le (T : Finset ℝ) {n k : ℕ}
    (hk : k ≤ n) (z : Fin k → T × ℝ) :
    finiteHermiteCorrelationDensity T n k z = rescaledHermiteCorrelationDensity T n k z :=
  if_pos (hermiteTimeAdmissible_of_le hk _)

def observeSoftEdgeDysonList {m : ℕ} (n : ℕ) (t : Fin (m+1) → ℝ) (p : BridgeFamily n) :
    Fin (m+1) → Fin n → ℝ :=
  fun i j => hermiteEdgeUnspace n
    (observeStationaryDysonBridgeList (fun i => t i*hermiteEdgeStep n) p i j)

theorem measurable_observeSoftEdgeDysonList {m n : ℕ} (t : Fin (m+1) → ℝ) :
    Measurable (observeSoftEdgeDysonList n t) := by
  unfold observeSoftEdgeDysonList hermiteEdgeUnspace
  have := (continuous_observeStationaryDysonBridgeList (n := n)
    (fun i => t i*hermiteEdgeStep n)).measurable
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => by fun_prop

private def labelEmbedding_equiv_selections (k m n : ℕ) :
    (Fin k ↪ (Fin m × Fin n)) ≃ Σ τ : Fin k → Fin m, HermiteSelections n τ :=
  (Equiv.sigmaFiberEquiv (fun (p : Fin k ↪ (Fin m × Fin n)) i => (p i).1)).symm.trans
    (Equiv.sigmaCongrRight fun τ => Equiv.subtypeEquivRight
      (fun _ => (funext_iff : _ = τ ↔ _)))

def softEdgeTupleMass {T : Finset ℝ} {m n k : ℕ} (e : Fin (m+1) ≃ T)
    (f : (Fin k → T × ℝ) → ℝ≥0∞) (z : Fin (m+1) → Fin n → ℝ) : ℝ≥0∞ :=
  ∑ p : Fin k ↪ (Fin (m+1) × Fin n), f (fun i => (e (p i).1,z (p i).1 (p i).2))

theorem measurable_softEdgeTupleMass {T : Finset ℝ} {m n k : ℕ} (e : Fin (m+1) ≃ T)
    {f : (Fin k → T × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (softEdgeTupleMass (n := n) e f) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    hf.comp (Measurable.of_eval fun _ => measurable_const.prodMk
      ((measurable_pi_apply _).comp (measurable_pi_apply _)))

private theorem softEdgeTupleMass_eq_sum_section {T : Finset ℝ} {m n k : ℕ}
    (e : Fin (m+1) ≃ T) (f : (Fin k → T × ℝ) → ℝ≥0∞) (z : Fin (m+1) → Fin n → ℝ) :
    softEdgeTupleMass e f z = ∑ τ : Fin k → Fin (m+1),
      hermiteSelectionSum τ (fun x => f (fun i => (e (τ i),x i))) z := by
  unfold softEdgeTupleMass hermiteSelectionSum
  let g (p : Σ τ : Fin k → Fin (m+1), HermiteSelections n τ) :=
    f (fun i => (e (p.1 i),z (p.2.val i).1 (p.2.val i).2))
  calc
    _ = ∑ p, g p := by
      apply Fintype.sum_equiv (labelEmbedding_equiv_selections k (m+1) n)
      intro p
      rfl
    _ = _ := Fintype.sum_sigma g

private theorem siteCount_scaled_eq_admissible {T : Finset ℝ} {m n k : ℕ} (hn : 0 < n)
    (e : Fin (m+1) ≃ T) (τ : Fin k → Fin (m+1)) :
    (∀ j, siteCount (fun i => (e (τ i)).val*hermiteEdgeStep n)
      ((e j).val*hermiteEdgeStep n) ≤ n) ↔
        hermiteTimeAdmissible n (e ∘ τ) := by
  have hE (j : Fin (m+1)) : siteCount (fun i => (e (τ i)).val*hermiteEdgeStep n)
      ((e j).val*hermiteEdgeStep n) =
      (Finset.univ.filter fun i => e (τ i) = e j).card := by
    simp [siteCount,(mul_left_inj' (hermiteEdgeStep_pos hn).ne'),Subtype.coe_inj]
  simp_rw [hE]
  constructor
  · intro h s
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm s)
  · intro h j
    exact h (e j)

/-- The correlation law across a finite set of times holds for the
actual finite soft-edge Dyson observations, with the unavailable
time assignments set to zero. -/
theorem lintegral_softEdgeTupleMass_eq_correlation {T : Finset ℝ} {m n k : ℕ}
    (hn : 0 < n) (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    {f : (Fin k → T × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, softEdgeTupleMass (n := n) e f
      (observeSoftEdgeDysonList n (fun i => (e i).val) p) ∂hermitianBridgeFamilyMeasure n) =
      ∫⁻ z, ENNReal.ofReal (finiteHermiteCorrelationDensity T n k z)*f z
        ∂Measure.pi fun _ : Fin k => finiteTimeIntensity T := by
  classical
  let O := observeSoftEdgeDysonList n (fun i => (e i).val)
  let g (τ : Fin k → Fin (m+1)) (x : Fin k → ℝ) := f (fun i => (e (τ i),x i))
  have hg (τ : Fin k → Fin (m+1)) : Measurable (g τ) :=
    hf.comp (Measurable.of_eval fun _ => measurable_const.prodMk (measurable_pi_apply _))
  simp_rw [softEdgeTupleMass_eq_sum_section]
  have hM (τ : Fin k → Fin (m+1)) :
      Measurable (fun p : BridgeFamily n => hermiteSelectionSum τ (g τ) (O p)) :=
    (measurable_hermiteSelectionSum τ (hg τ)).comp (measurable_observeSoftEdgeDysonList _)
  rw [lintegral_finsetSum _ (fun τ _ => hM τ)]
  unfold finiteTimeIntensity
  have hMeas : Measurable (fun z => ENNReal.ofReal (finiteHermiteCorrelationDensity T n k z)*f z) :=
    (ENNReal.measurable_ofReal.comp (measurable_finiteHermiteCorrelationDensity T n k)).mul hf
  rw [lintegral_pi_count_prod_sections volume hMeas]
  let E : (Fin k → Fin (m+1)) ≃ (Fin k → T) := Equiv.arrowCongr (Equiv.refl _) e
  rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro τ _
  change (∫⁻ p, hermiteSelectionSum τ (g τ) (O p) ∂hermitianBridgeFamilyMeasure n) =
    ∫⁻ x, ENNReal.ofReal (finiteHermiteCorrelationDensity T n k (fun i => (e (τ i),x i)))*
      g τ x ∂Measure.pi fun _ : Fin k => volume
  by_cases hτ : hermiteTimeAdmissible n (e ∘ τ)
  · have hC := (siteCount_scaled_eq_admissible hn e τ).mpr hτ
    have h := lintegral_softEdgeSelectionSum_eq_correlation hn ht τ hC (hg τ)
    refine h.trans ?_
    apply lintegral_congr_ae (ae_of_all _ fun x => ?_)
    have hτ' : hermiteTimeAdmissible n (fun i => e (τ i)) := hτ
    simp only [finiteHermiteCorrelationDensity,if_pos hτ']
    rfl
  · have hN := fun (p : HermiteSelections n τ) => hτ
      ((siteCount_scaled_eq_admissible hn e τ).mp
        (siteCount_le_of_selection (fun _ _ h => mul_lt_mul_of_pos_right (ht h) (hermiteEdgeStep_pos hn)) p))
    letI : IsEmpty (HermiteSelections n τ) := ⟨hN⟩
    have hτ' : ¬hermiteTimeAdmissible n (fun i => e (τ i)) := hτ
    simp only [hermiteSelectionSum,Finset.univ_eq_empty,Finset.sum_empty,lintegral_zero,
      finiteHermiteCorrelationDensity,if_neg hτ',ENNReal.ofReal_zero,zero_mul]

end

end AggarwalHuang

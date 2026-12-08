import AggarwalHuang.BoundaryRecentering
import AggarwalHuang.CriticalGapDiagonal
import SixVertexJams.BrownianCompactInterval

/-!
# The critical Gibbs windows in Section 3.5

Lemma 3.21 provides the exterior events. Theorem 3.19 supplies convergence
for deterministic sequences of bridge data satisfying the resulting
geometry. The theorem at the end of the file derives the averaged
resampling limit in (3.19)–(3.20) from those two inputs.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The mesoscopic time scale for a block with `m+1` paths. -/
def criticalTimeScale (m : ℕ) : ℝ := criticalCount m ^ (1 / 3 : ℝ)

def criticalRadius (m : ℕ) (δ : ℝ) : ℝ := criticalTimeScale m / δ

def criticalRight (m : ℕ) : ℝ := criticalCount m ^ (20 : ℕ)

theorem criticalCount_pos (m : ℕ) : 0 < criticalCount m := by
  unfold criticalCount
  positivity

theorem criticalTimeScale_pos (m : ℕ) : 0 < criticalTimeScale m :=
  Real.rpow_pos_of_pos (criticalCount_pos m) _

theorem criticalInterval_nonempty (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    -criticalRadius m δ < criticalRight m :=
  (neg_lt_zero.mpr (div_pos (criticalTimeScale_pos m) hδ)).trans
    (pow_pos (criticalCount_pos m) _)

theorem criticalRadius_le_count_sqrt {m : ℕ} {δ : ℝ} (hlower : criticalCount m ^ (-(1 / 10 : ℝ)) ≤ δ) :
    criticalRadius m δ ≤ criticalCount m ^ (1 / 2 : ℝ) := by
  have hn := criticalCount_pos m
  have hn₁ : 1 ≤ criticalCount m := by
    unfold criticalCount
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    _ ≤ criticalTimeScale m / criticalCount m ^ (-(1 / 10 : ℝ)) :=
      div_le_div_of_nonneg_left (criticalTimeScale_pos m).le (Real.rpow_pos_of_pos hn _) hlower
    _ = criticalCount m ^ (1 / 3 + 1 / 10 : ℝ) := by
      rw [criticalTimeScale, Real.rpow_neg hn.le, div_inv_eq_mul, ← Real.rpow_add hn]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)

/-- A fixed physical time is in the critical resampling interval for all
large blocks. -/
theorem eventually_mem_criticalInterval {δ : ℕ → ℝ} (hδ : ∀ m, δ m ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : ∀ᶠ m in atTop, t ∈ Icc (-criticalRadius m (δ m)) (criticalRight m) := by
  have hc : Tendsto criticalCount atTop atTop := by
    simpa [criticalCount, Function.comp_def] using!
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hscale : Tendsto criticalTimeScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hright : Tendsto criticalRight atTop atTop :=
    (tendsto_pow_atTop (by decide : (20 : ℕ) ≠ 0)).comp hc
  filter_upwards [hscale.eventually_ge_atTop (-t), hright.eventually_ge_atTop t] with m hm hr
  have h := (le_div_iff₀ (hδ m).1).mpr
    (mul_le_of_le_one_right (criticalTimeScale_pos m).le (hδ m).2.le)
  exact ⟨neg_le.mp (hm.trans h), hr⟩

/-- Unit coordinate of a physical time. Only its values inside the
resampling interval enter the bridge limits. -/
def criticalUnitTime (a b t : ℝ) : UnitTime :=
  if hab : a < b then
    if ht : t ∈ Icc a b then unitTimeOfInterval a b hab ⟨t, ht⟩ else unitTimeZero
  else unitTimeZero

theorem physicalTime_criticalUnitTime {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    physicalTime a b (criticalUnitTime a b t) = t := by
  rw [criticalUnitTime, dif_pos hab, dif_pos ht, physicalTime_apply, unitTimeOfInterval_val]
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring

/-- The profile event (3.16), expressed relative to the actual lower wall
and the two deterministic Airy reference heights. -/
def criticalProfileEvent (m : ℕ) (δ : ℝ) (L : Ensemble) (t : ℝ) : Set (Block m) :=
  let u := criticalUnitTime (-criticalRadius m δ) (criticalRight m) t
  {Z | ∀ j : Fin (m+1),
    |Z j u - (L (m+1) t + airyReferenceHeight j.val t - airyReferenceHeight m t)| ≤
      δ * criticalTimeScale m ^ 2}

/-- The bridge geometry used by Assumption 3.18 inside the relevant
exterior event. The curvature is that of `-t²/√2`, namely `-√2`. -/
def HasCriticalBridgeGeometry (m : ℕ) (δ : ℝ) (L : Ensemble) : Prop :=
  let T := criticalRadius m δ
  let R := criticalRight m
  let f : ℝ → ℝ := L (m + 1)
  IsProbabilityMeasure (avoidanceBlockMeasure 1 (-T) R 0 m L) ∧
  (∀ j ≤ m, L (j+1) (-T) < L j (-T) ∧ L (j+1) R < L j R) ∧
  L 0 R ≤ f R + criticalCount m ∧
  (∃ h : ℝ → ℝ, ContinuousOn h (Icc (-T) T) ∧
    (∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ (deriv h) s ∧
      |deriv (deriv h) s + Real.sqrt 2| ≤ δ) ∧
    (∀ s ∈ Icc (-T) T, |f s - h s| < δ)) ∧
  ∀ t ∈ Icc (-criticalTimeScale m) (criticalTimeScale m),
    avoidanceBlockMeasure 1 (-T) R 0 m L (criticalProfileEvent m δ L t)ᶜ ≤
      ENNReal.ofReal δ

/-- The profile event in Lemma 3.21, with the deterministic Airy reference
heights prior to translation by the lower boundary. -/
def criticalReferenceEvent (m : ℕ) (δ t : ℝ) : Set (Block m) :=
  let u := criticalUnitTime (-criticalRadius m δ) (criticalRight m) t
  {Z | ∀ j : Fin (m+1),
    |Z j u - airyReferenceHeight j.val t| ≤ δ * criticalTimeScale m ^ 2 / 2}

/-- The profile estimates for the resampled paths and the wall combine to
give (3.16), via the common Airy reference height. -/
theorem criticalReferenceEvent_subset_criticalProfileEvent {m : ℕ} {δ t : ℝ}
    {L : Ensemble}
    (hWall : |L (m+1) t - airyReferenceHeight m t| ≤ δ * criticalTimeScale m ^ 2 / 2) :
    criticalReferenceEvent m δ t ⊆ criticalProfileEvent m δ L t := by
  intro Z hZ j
  let u := criticalUnitTime (-criticalRadius m δ) (criticalRight m) t
  change |Z j u - (L (m+1) t + airyReferenceHeight j.val t - airyReferenceHeight m t)| ≤ _
  have heq : Z j u - (L (m+1) t + airyReferenceHeight j.val t - airyReferenceHeight m t) =
      (Z j u - airyReferenceHeight j.val t) - (L (m+1) t - airyReferenceHeight m t) := by ring
  rw [heq]
  have htriangle := abs_sub (Z j u - airyReferenceHeight j.val t)
    (L (m+1) t - airyReferenceHeight m t)
  linarith [htriangle, (hZ j : |Z j u - airyReferenceHeight j.val t| ≤ _)]

/-- The numerical wall tolerance in (3.18) is eventually below the
fixed-parameter tolerance in (3.14). -/
theorem eventually_criticalWallApproximation_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, criticalCount m ^ (-(1 / 6 : ℝ)) < δ := by
  have hc : Tendsto criticalCount atTop atTop := by
    simpa [criticalCount, Function.comp_def] using!
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact (tendsto_order.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hc)).2 _ hδ

/-- Verification of the deterministic bridge assumptions (3.14)–(3.17)
from the endpoint, wall and reference profile bounds in Lemma 3.21 and
its equation (3.22). -/
theorem hasCriticalBridgeGeometry_of_reference {m : ℕ} {δ : ℝ} {L : Ensemble}
    (hTol : criticalCount m ^ (-(1 / 6 : ℝ)) ≤ δ)
    (hProb : IsProbabilityMeasure
      (avoidanceBlockMeasure 1 (-criticalRadius m δ) (criticalRight m) 0 m L))
    (hEndpoints : ∀ j ≤ m, L (j+1) (-criticalRadius m δ) < L j (-criticalRadius m δ) ∧
      L (j+1) (criticalRight m) < L j (criticalRight m))
    (hRight : L 0 (criticalRight m) ≤ L (m + 1) (criticalRight m) + criticalCount m)
    (hSmooth : ∃ h : ℝ → ℝ, ContinuousOn h (Icc (-criticalRadius m δ) (criticalRadius m δ)) ∧
      (∀ s ∈ Ioo (-criticalRadius m δ) (criticalRadius m δ),
        DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ (deriv h) s ∧
          |deriv (deriv h) s + Real.sqrt 2| ≤ δ) ∧
      (∀ s ∈ Icc (-criticalRadius m δ) (criticalRadius m δ),
        |L (m+1) s - h s| < criticalCount m ^ (-(1 / 6 : ℝ))))
    (hWall : ∀ s ∈ Icc (-criticalTimeScale m) (criticalTimeScale m),
      |L (m+1) s - airyReferenceHeight m s| ≤ δ * criticalTimeScale m ^ 2 / 2)
    (hProfile : ∀ t ∈ Icc (-criticalTimeScale m) (criticalTimeScale m),
      avoidanceBlockMeasure 1 (-criticalRadius m δ) (criticalRight m) 0 m L
        (criticalReferenceEvent m δ t)ᶜ ≤ ENNReal.ofReal δ) :
    HasCriticalBridgeGeometry m δ L := by
  refine ⟨hProb, hEndpoints, hRight, ?_, ?_⟩
  · obtain ⟨h, hc, hderiv, hclose⟩ := hSmooth
    exact ⟨h, hc, hderiv, fun s hs => (hclose s hs).trans_le hTol⟩
  · intro t ht
    exact (measure_mono (compl_subset_compl.mpr
      (criticalReferenceEvent_subset_criticalProfileEvent (hWall t ht)))).trans (hProfile t ht)

/-- The fixed-parameter exterior estimate required of Lemma 3.21. -/
def HasFixedCriticalExterior (μ : Measure Ensemble) : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ m in atTop, ∃ E : Set Ensemble,
    MeasurableSet[exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)] E ∧
    μ Eᶜ ≤ ENNReal.ofReal δ ∧ ∀ L ∈ E, HasCriticalBridgeGeometry m δ L

private theorem exists_orderedCriticalExterior {μ : Measure Ensemble}
    (hG : HasBrownianGibbs 1 μ) {m : ℕ} {a b : ℝ} (hab : a < b) :
    ∃ E : Set Ensemble, MeasurableSet[exteriorSigma 0 m a b] E ∧ μ Eᶜ = 0 ∧
      ∀ L ∈ E, IsProbabilityMeasure (avoidanceBlockMeasure 1 a b 0 m L) ∧
        ∀ j ≤ m, L (j+1) a < L j a ∧ L (j+1) b < L j b := by
  let F : Set Ensemble := {L | avoidanceBlockMeasure 1 a b 0 m L univ = 1}
  let H : Set Ensemble := ⋂ j : Fin (m + 1),
    {L : Ensemble | L (j.val + 1) a < L j.val a ∧ L (j.val + 1) b < L j.val b}
  have hF : MeasurableSet[exteriorSigma 0 m a b] F :=
    ((hG.2.2 a b 0 m hab).2 univ MeasurableSet.univ).1 (measurableSet_singleton (1 : ℝ≥0∞))
  have hH : MeasurableSet[exteriorSigma 0 m a b] H := by
    letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
    have hLeft (j : ℕ) : Measurable[exteriorSigma 0 m a b, inferInstance] (fun L : Ensemble => L j a) :=
      measurable_eval_exterior 0 m j a b a (by simp)
    have hRight (j : ℕ) : Measurable[exteriorSigma 0 m a b, inferInstance] (fun L : Ensemble => L j b) :=
      measurable_eval_exterior 0 m j a b b (by simp)
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_lt (hLeft (j.val+1)) (hLeft j.val)).inter
      (measurableSet_lt (hRight (j.val+1)) (hRight j.val))
  refine ⟨F ∩ H,
    @MeasurableSet.inter _ (exteriorSigma 0 m a b) _ _ hF hH, ?_, ?_⟩
  · apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(hG.2.2 a b 0 m hab).1, hG.2.1] with L hAcc hOrder
    rw [mem_compl_iff, not_not]
    exact ⟨(avoidanceBlockMeasure_isProbability _ _ _ _ _ _ hAcc).measure_univ,
      mem_iInter.mpr fun j => ⟨hOrder j.val a, hOrder j.val b⟩⟩
  · intro L hL
    refine ⟨⟨hL.1⟩, fun j hj => ?_⟩
    exact (mem_iInter.mp hL.2) (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m+1))

/-- Assemble the fixed-parameter geometry from the exterior estimates.
The Gibbs property gives positive acceptance and strict endpoint order on
an exterior-measurable event of full probability. -/
theorem hasFixedCriticalExterior_of_reference_bounds {μ : Measure Ensemble}
    (hG : HasBrownianGibbs 1 μ)
    (hBounds : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ m in atTop, ∃ A : Set Ensemble,
      let T := criticalRadius m δ
      let R := criticalRight m
      MeasurableSet[exteriorSigma 0 m (-T) R] A ∧ μ Aᶜ ≤ ENNReal.ofReal δ ∧
      ∀ L ∈ A,
        L 0 R ≤ L (m+1) R + criticalCount m ∧
        (∃ h : ℝ → ℝ, ContinuousOn h (Icc (-T) T) ∧
          (∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ (deriv h) s ∧
            |deriv (deriv h) s + Real.sqrt 2| ≤ δ) ∧
          (∀ s ∈ Icc (-T) T, |L (m+1) s - h s| < criticalCount m ^ (-(1 / 6 : ℝ)))) ∧
        (∀ t ∈ Icc (-criticalTimeScale m) (criticalTimeScale m),
          |L (m+1) t - airyReferenceHeight m t| ≤ δ * criticalTimeScale m ^ 2 / 2) ∧
        ∀ t ∈ Icc (-criticalTimeScale m) (criticalTimeScale m),
          avoidanceBlockMeasure 1 (-T) R 0 m L (criticalReferenceEvent m δ t)ᶜ ≤ ENNReal.ofReal δ) :
    HasFixedCriticalExterior μ := by
  intro δ hδ
  filter_upwards [hBounds δ hδ, eventually_criticalWallApproximation_lt hδ.1] with m hA hTol
  obtain ⟨A, hMeas, hProb, hData⟩ := hA
  obtain ⟨B, hB, hZero, hOrdered⟩ :=
    exists_orderedCriticalExterior hG (criticalInterval_nonempty m hδ.1)
  refine ⟨A ∩ B, @MeasurableSet.inter _
    (exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)) _ _ hMeas hB, ?_, ?_⟩
  · rw [compl_inter]
    exact (measure_union_le _ _).trans (by rwa [hZero, add_zero])
  · intro L hL
    obtain ⟨hRight, hSmooth, hWall, hProfile⟩ := hData L hL.1
    obtain ⟨hKernel, hEndpoints⟩ := hOrdered L hL.2
    exact hasCriticalBridgeGeometry_of_reference hTol.le hKernel hEndpoints hRight
      hSmooth hWall hProfile

/-- The conditional Gibbs gap tail at a fixed physical observation time.
The expression is used only once the block has at least `k+1` curves
and contains that time. -/
def criticalGapTail (m : ℕ) (δ t : ℝ) (L : Ensemble) {k : ℕ}
    (r : Fin k → ℝ) : ℝ≥0∞ :=
  if hk : k ≤ m then
    let a := -criticalRadius m δ
    let b := criticalRight m
    let u := criticalUnitTime a b t
    avoidanceBlockMeasure 1 a b 0 m L
      (blockGapObservation (Real.sqrt 2) u hk ⁻¹' Ici r)
  else 0

/-- The deterministic bridge limit of Theorem 3.19, in its tail form
for the windows used in the proof of Theorem 2.9. -/
def HasCriticalAiryGapLimit (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ (δ : ℕ → ℝ), Antitone δ → (∀ m, δ m ∈ Ioo (0 : ℝ) (1/4)) →
    Tendsto δ atTop (𝓝 0) →
    (∀ m ≥ 2 ^ (20 : ℕ), criticalCount m ^ (-(1/10 : ℝ)) ≤ δ m) →
    ∀ L : ℕ → Ensemble, (∀ᶠ m in atTop, HasCriticalBridgeGeometry m (δ m) (L m)) →
    ∀ (t : ℝ) (k : ℕ) (r : Fin k → ℝ),
      Tendsto (fun m => criticalGapTail m (δ m) t (L m) r)
        atTop (𝓝 (airyGapLaw A k (Ici r)))

/-- Diagonalize Lemma 3.21, fix a physical observation time, and average
Theorem 3.19 over the chosen exterior events. -/
theorem hasResampledAiryGapLimits_of_criticalSteps {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] {A : ProbabilityMeasure Ensemble}
    (hExterior : HasFixedCriticalExterior μ) (hBridge : HasCriticalAiryGapLimit A) :
    HasResampledAiryGapLimits μ A := by
  classical
  obtain ⟨δ, hδA, hδB, hδL, hδF, hδG⟩ := exists_criticalGap_parameters hExterior
  let Valid (m : ℕ) (E : Set Ensemble) : Prop :=
    MeasurableSet[exteriorSigma 0 m (-criticalRadius m (δ m)) (criticalRight m)] E ∧
    μ Eᶜ ≤ ENNReal.ofReal (δ m) ∧ ∀ L ∈ E, HasCriticalBridgeGeometry m (δ m) L
  let E (m : ℕ) : Set Ensemble := if hm : ∃ E, Valid m E then hm.choose else ∅
  have hext (m : ℕ) :
      MeasurableSet[exteriorSigma 0 m (-criticalRadius m (δ m)) (criticalRight m)] (E m) := by
    unfold E
    split
    · rename_i hm
      exact hm.choose_spec.1
    · exact @MeasurableSet.empty _ (exteriorSigma 0 m (-criticalRadius m (δ m)) (criticalRight m))
  have hValid : ∀ᶠ m in atTop, Valid m (E m) := hδG.mono fun m hm => by
    have hm' : ∃ E, Valid m E := hm
    simpa only [E, dif_pos hm'] using hm'.choose_spec
  have hProb : Tendsto (fun m => μ (E m)) atTop (𝓝 1) := by
    have hOfReal : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) := by
      simpa using! (ENNReal.continuous_ofReal.tendsto 0).comp hδL
    have hCompl : Tendsto (fun m => μ (E m)ᶜ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOfReal
        (Eventually.of_forall fun _ => zero_le) (hValid.mono fun _ hm => hm.2.1)
    have h := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 0).comp hCompl
    refine (show Tendsto (fun m => 1 - μ (E m)ᶜ) atTop (𝓝 1) by simpa using! h).congr ?_
    intro m
    rw [← prob_compl_eq_one_sub ((exteriorSigma_le _ _ _ _ _ (hext m)).compl), compl_compl]
  intro t k
  have hTime := eventually_mem_criticalInterval (fun m =>
    ⟨(hδB m).1, (hδB m).2.trans (by norm_num)⟩) t
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hTime.and (eventually_ge_atTop k))
  let m (n : ℕ) := n + N
  let a (n : ℕ) := -criticalRadius (m n) (δ (m n))
  let b (n : ℕ) := criticalRight (m n)
  let u (n : ℕ) := criticalUnitTime (a n) (b n) t
  have hn (n : ℕ) : N ≤ m n := Nat.le_add_left _ _
  have hab (n : ℕ) : a n < b n := criticalInterval_nonempty _ (hδB _).1
  have hk (n : ℕ) : k ≤ m n := (hN _ (hn n)).2
  refine ⟨a, b, m, u, E ∘ m, hab, hk, fun n =>
    physicalTime_criticalUnitTime (hab n) (hN _ (hn n)).1,
    fun n => hext (m n), hProb.comp (tendsto_add_atTop_nat N), ?_⟩
  intro r
  have hInt := tendsto_normalized_lintegral_of_tendsto_for_sequences
    (fun m => exteriorSigma_le _ _ _ _ _ (hext m)) hProb
    (q := fun m L => criticalGapTail m (δ m) t L r) (b := airyGapLaw A k (Ici r)) ?_
  · refine (hInt.comp (tendsto_add_atTop_nat N)).congr fun n => ?_
    simp [criticalGapTail, dif_pos (hk n), a, b, m, u]
  · intro L hL
    exact hBridge δ hδA hδB hδL hδF L
      ((hL.and hValid).mono fun _ h => h.2.2.2 _ h.1) t k r

end

end AggarwalHuang

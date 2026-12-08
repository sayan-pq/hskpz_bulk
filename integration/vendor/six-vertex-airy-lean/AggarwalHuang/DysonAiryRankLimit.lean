import AggarwalHuang.DysonAiryCorrelationChange

/-!
# Weak convergence of the ordered deformed Dyson edge ranks
-/

namespace AggarwalHuang

open Filter MeasureTheory Set SixVertexJams SixVertexJams.Airy
open SixVertexJams.LineEnsemble SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem tendsto_oneTimeCorrelationFredholm
    (K : ℕ → ℝ → ℝ → ℝ) (hK : ∀ n, Measurable (fun uv : ℝ × ℝ => K n uv.1 uv.2))
    (hPoint : ∀ u v, Tendsto (fun n => K n u v) atTop (𝓝 (extendedKernel 0 u 0 v)))
    {S : Set ℝ} (hS : MeasurableSet S) {a c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hAbove : ∀ s ∈ S, a ≤ s)
    (hBound : ∀ᶠ n in atTop, ∀ u v : ℝ, a ≤ v → |K n u v| ≤ D*Real.exp (-c*u))
    {A : ProbabilityMeasure Ensemble} (hA : IsStationaryAiryLaw (A : Measure Ensemble)) :
    Tendsto (fun n => ∑' k : ℕ, (-1:ℝ)^k*(oneTimeCorrelationIntegral (K n) S k/(k.factorial:ℝ)))
      atTop (𝓝 ((A : Measure Ensemble).real {L | ∀ i, L i 0 ∉ S})) := by
  let T : Finset ℝ := {0}
  let B := verticalRegion T S
  have hB : MeasurableSet B := measurableSet_verticalRegion T hS
  have hAiry := airy_gapProbability_hasSum hA T B hB a (fun z hz => hAbove z.2 hz)
  change HasSum _ ((A : Measure Ensemble).real {L | regionCount T B L = 0}) at hAiry
  rw [show {L | regionCount T B L = 0} = {L : Ensemble | ∀ i, L i 0 ∉ S} from
    airyOneTimeGap_eq 0 S] at hAiry
  rw [← hAiry.tsum_eq]
  obtain ⟨hLim,C,hC,hMaj⟩ := oneTimeCorrelationIntegral_L1_limit K hK hPoint hS hc hD hAbove hBound
  apply tendsto_tsum_of_dominated_convergence (summable_fredholmMajorant hC)
  · intro k
    exact ((hLim k).div_const _).const_mul _
  · filter_upwards [hMaj] with n hn k
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_div,Real.norm_eq_abs,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hD : MeasurableSet (univ.pi (fun _ : Fin k => S)) :=
      MeasurableSet.univ_pi fun _ => hS
    unfold oneTimeCorrelationIntegral
    rw [← integral_indicator hD,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hn k).2

theorem tendsto_dysonAiryTopRankLaw
    {m : ℕ → ℕ} {η : ℕ → ℝ} {x : ∀ j, Fin (m j + 1) → ℝ}
    (hm : Tendsto m atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j)) (hxMono : ∀ j, StrictMono (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hRoot : squareRootDysonReciprocalMoment a 2 = t⁻¹)
    (b : ℕ → ℝ)
    (hSaddle : ∀ j, (∀ i, x j i / criticalCount (m j) < b j) ∧
      finiteDysonReciprocalMoment (fun i => x j i / criticalCount (m j)) (b j) 2 =
        criticalCount (m j) / t)
    (A : ProbabilityMeasure Ensemble) (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    (k : ℕ) :
    let ell := (squareRootDysonReciprocalMoment a 3) ^ (1/3:ℝ)
    let ν (j : ℕ) :=
      let N := criticalCount (m j)
      let T := t/N
      let h := dysonSaddleStep (m j)
      let z (i : Fin (m j+1)) := x j i/N
      let E := b j+T*finiteDysonReciprocalMoment z (b j) 1
      let hz : StrictMono z := fun _ _ hij => div_lt_div_of_pos_right (hxMono j hij) (criticalCount_pos _)
      dysonAiryNormalizedLaw (div_pos ht (criticalCount_pos (m j))) ⟨z,hz⟩ E (T/h*ell)
    Tendsto (fun j => (ν j).map (finiteTopRankObservation k))
      atTop (𝓝 (airyTopRankLaw A 0 k)) := by
  intro ell ν
  let N (j : ℕ) := criticalCount (m j)
  let T (j : ℕ) := t/N j
  let h (j : ℕ) := dysonSaddleStep (m j)
  let z (j : ℕ) (i : Fin (m j+1)) := x j i/N j
  let E (j : ℕ) := b j+T j*finiteDysonReciprocalMoment (z j) (b j) 1
  let K (j : ℕ) := dysonAiryNormalizedKernel (z j) (T j) (b j) (E j) (h j) ell
  have hT (j : ℕ) : 0 < T j := div_pos ht (criticalCount_pos _)
  have hell : 0 < ell := Real.rpow_pos_of_pos (squareRootDysonReciprocalMoment_pos ha 3) _
  have hScale (j : ℕ) : 0 < T j/h j*ell :=
    mul_pos (div_pos (hT j) (dysonSaddleStep_pos _)) hell
  have hz (j : ℕ) : StrictMono (z j) := fun _ _ hij =>
    div_lt_div_of_pos_right (hxMono j hij) (criticalCount_pos _)
  have hN : Tendsto (fun j => m j+1) atTop atTop := (tendsto_add_atTop_nat 1).comp hm
  have hMon (j : ℕ) : ∀ᵐ y ∂(ν j : Measure (Fin (m j+1) → ℝ)), Monotone y :=
    ae_monotone_dysonAiryNormalizedLaw (hT j) ⟨z j,hz j⟩ (E j) (hScale j)
  have hMeas (j : ℕ) : Measurable (fun uv : ℝ × ℝ => K j uv.1 uv.2) :=
    (continuous_dysonAiryNormalizedKernel (z j) (T j) (b j) (E j) (h j) ell).measurable
  obtain ⟨hPoint,hBound⟩ := tendsto_dysonAiryNormalizedKernel hm hη hx hxMono ht ha hRoot b hSaddle
  have hVoid (S : Set ℝ) (hS : MeasurableSet S) (hAbove : ∃ a, ∀ x ∈ S, a ≤ x) :
      Tendsto (fun j => (ν j : Measure (Fin (m j+1) → ℝ)).real {x | ∀ i, x i ∉ S})
        atTop (𝓝 ((A : Measure Ensemble).real {L | ∀ i, L i 0 ∉ S})) := by
    obtain ⟨a,hAbove⟩ := hAbove
    obtain ⟨D,hD,hRow⟩ := hBound a
    apply (tendsto_oneTimeCorrelationFredholm K hMeas hPoint hS hell hD hAbove hRow hA).congr
    intro j
    exact (dysonAiryNormalizedLaw_void_eq_series (hT j) ⟨z j,hz j⟩ (b j) (E j) (h j) ell
      (hSaddle j).1 (hScale j) hS).symm
  have hCorr {S : Set ℝ} (hS : MeasurableSet S) {a : ℝ} (hAbove : ∀ x ∈ S, a ≤ x) (k : ℕ) :
      Tendsto (fun j => oneTimeCorrelationIntegral (K j) S k) atTop
        (𝓝 (regionCorrelationIntegral ({0} : Finset ℝ) (verticalRegion ({0} : Finset ℝ) S) k)) := by
    obtain ⟨D,hD,hRow⟩ := hBound a
    exact (oneTimeCorrelationIntegral_L1_limit K hMeas hPoint hS hell hD hAbove hRow).1 k
  let error (j : ℕ) (a : ℝ) (d : ℕ) :=
    oneTimeCorrelationIntegral (K j) (Ioi (a+((d:ℝ)+1))) 1 +
      ∑ i : Fin (AiryCells.cellCount d),
        oneTimeCorrelationIntegral (K j) (AiryCells.cell a d i) 2
  have hErrorLim (a : ℝ) (d : ℕ) :
      Tendsto (fun j => error j a d) atTop (𝓝 (airyRankGridError 0 a d)) := by
    unfold error airyRankGridError
    apply (hCorr measurableSet_Ioi (fun _ hx => (show a+((d:ℝ)+1) < _ from hx).le) 1).add
    apply tendsto_finsetSum
    intro i _
    exact hCorr (AiryCells.measurableSet_cell a d i)
      (fun _ h => (AiryCells.cell_subset_halfLine a d i h).le) 2
  have hError (a : ℝ) (d : ℕ) : ∀ᶠ j in atTop,
      (ν j : Measure (Fin (m j+1) → ℝ)).real {x | rankGridBad x a d} ≤ error j a d := by
    apply Eventually.of_forall
    intro j
    have hAny {S : Set ℝ} (hS : MeasurableSet S) (l : ℕ) :
        (ν j : Measure (Fin (m j+1) → ℝ)).real {y | hasKPointsIn y S l} ≤
          oneTimeCorrelationIntegral (K j) S l := by
      let scale := T j/h j*ell
      let f (y : ℝ) := (y-E j)/scale
      have hf : Measurable f := by unfold f; fun_prop
      have hCount := measureReal_dysonMotion_hasKPointsIn_observe_le (hT j) ⟨z j,hz j⟩ hf hS l
      rw [← oneTimeCorrelationIntegral_dysonAiryNormalizedKernel (z j) (T j) (b j) (E j) (h j)
        ell (hSaddle j).1 (hScale j) S l] at hCount
      have hLaw :
          (ν j : Measure (Fin (m j+1) → ℝ)).real {y | hasKPointsIn y S l} =
            (dysonMotionMeasure (T j) ⟨z j,(hz j).monotone⟩).real
              {y | hasKPointsIn (f ∘ y) S l} := by
        change ((dysonMotionMeasure (T j) ⟨z j,(hz j).monotone⟩).map
          (dysonAiryObservation (E j) scale)).real _ = _
        rw [measureReal_def,Measure.map_apply (measurable_dysonAiryObservation _ _ _)
          (measurableSet_hasKPointsIn measurable_pi_apply hS l)]
        rfl
      rw [← hLaw] at hCount
      have hFac : 1 ≤ (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos l
      have hn : 0 ≤ (ν j : Measure (Fin (m j+1) → ℝ)).real {y | hasKPointsIn y S l} :=
        ENNReal.toReal_nonneg
      calc
        _ ≤ (ν j : Measure (Fin (m j+1) → ℝ)).real {y | hasKPointsIn y S l} * (l.factorial:ℝ) :=
          le_mul_of_one_le_right hn hFac
        _ ≤ _ := (le_div_iff₀ (zero_lt_one.trans_le hFac)).mp hCount
    exact measureReal_rankGridBad_le a d (hAny measurableSet_Ioi 1)
      (fun i => hAny (AiryCells.measurableSet_cell a d i) 2)
  apply SixVertexJams.tendsto_probabilityMeasure_of_jointCDF
  intro s
  unfold airyTopRankLaw
  simp_rw [ProbabilityMeasure.map_apply' _ (measurable_finiteTopRankObservation _ k).aemeasurable measurableSet_Iic,
    ProbabilityMeasure.map_apply' _ (measurable_airyTopRankObservation 0 k).aemeasurable measurableSet_Iic]
  exact tendsto_finiteTopRankCDF hN A hA ν 0 hMon hVoid error hError hErrorLim s

end

end AggarwalHuang

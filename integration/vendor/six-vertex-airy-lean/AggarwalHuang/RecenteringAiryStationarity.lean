import AHPortCompat
import AggarwalHuang.RecenteringEndpointEstimates
import SixVertexJams.AiryUniqueness

/-!
# Time-translation invariance of the determinantal Airy law

Lemma 2.6. Translating the finite time set relabels the counting measure
and every ordered tuple of distinct points. The extended Airy kernel
depends on differences of times.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Airy SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def translateEnsembleTime (u : ℝ) (L : Ensemble) : Ensemble :=
  fun i => (L i).comp ⟨fun t => t + u, continuous_id.add continuous_const⟩

@[simp]
theorem translateEnsembleTime_apply (u : ℝ) (L : Ensemble) (i : ℕ) (t : ℝ) :
    translateEnsembleTime u L i t = L i (t + u) := rfl

theorem measurable_translateEnsembleTime (u : ℝ) : Measurable (translateEnsembleTime u) := by
  apply measurable_pi_lambda
  intro i
  exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)

private def translateEnsembleTimeEquiv (u : ℝ) : Ensemble ≃ᵐ Ensemble where
  toFun := translateEnsembleTime u
  invFun := translateEnsembleTime (-u)
  left_inv L := by funext i; ext t; simp [add_assoc]
  right_inv L := by funext i; ext t; simp [add_assoc]
  measurable_toFun := measurable_translateEnsembleTime u
  measurable_invFun := measurable_translateEnsembleTime (-u)

private def translateFinsetTime (T : Finset ℝ) (u : ℝ) : Finset ℝ :=
  T.map (Equiv.addRight u).toEmbedding

private def translateFinsetTimeEquiv (T : Finset ℝ) (u : ℝ) : T ≃ᵐ translateFinsetTime T u := by
  let e : T → translateFinsetTime T u := fun t => ⟨(t : ℝ) + u, Finset.mem_map.mpr ⟨t, t.2, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      apply Subtype.ext
      exact add_right_cancel (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact ⟨Equiv.ofBijective e he, measurable_of_finite _, measurable_of_finite _⟩

private theorem translateFinsetTimeEquiv_val (T : Finset ℝ) (u : ℝ) (t : T) :
    (translateFinsetTimeEquiv T u t : ℝ) = (t : ℝ) + u := rfl

private theorem extendedKernel_translate (s x t y u : ℝ) :
    extendedKernel (s+u) x (t+u) y = extendedKernel s x t y := by
  simp [extendedKernel, add_le_add_iff_right, add_sub_add_right_eq_sub]

private theorem measurePreserving_count_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ Y) : MeasurePreserving e Measure.count Measure.count := by
  refine ⟨e.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply e.measurable hS]
  simpa only [image_preimage_eq S e.surjective] using
    (Measure.count_injective_image e.injective (e ⁻¹' S)).symm

/-- A common translation of all observation times preserves the Airy law. -/
theorem isStationaryAiryLaw_map_translate {A : Measure Ensemble}
    (hA : IsStationaryAiryLaw A) (u : ℝ) :
    IsStationaryAiryLaw (A.map (translateEnsembleTime u)) := by
  letI : IsProbabilityMeasure A := hA.1
  refine ⟨Measure.isProbabilityMeasure_map (measurable_translateEnsembleTime u).aemeasurable, ?_, ?_⟩
  · change ∀ᵐ L ∂(A.map (translateEnsembleTimeEquiv u)), StrictlyOrdered L
    rw [← (translateEnsembleTimeEquiv u).map_ae]
    exact hA.2.1.mono fun L hL i t => hL i (t + u)
  intro T n
  let T' := translateFinsetTime T u
  let e := translateFinsetTimeEquiv T u
  let p : T × ℝ ≃ᵐ T' × ℝ := e.prodCongr (MeasurableEquiv.refl ℝ)
  let q : (Fin n → T × ℝ) ≃ᵐ (Fin n → T' × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => p
  let r : (Fin n → T × ℕ) ≃ (Fin n → T' × ℕ) :=
    Equiv.piCongrRight fun _ => e.toEquiv.prodCongr (Equiv.refl ℕ)
  let ν := Measure.pi fun _ : Fin n => finiteTimeIntensity T
  let ν' := Measure.pi fun _ : Fin n => finiteTimeIntensity T'
  have hP : MeasurePreserving p (finiteTimeIntensity T) (finiteTimeIntensity T') := by
    refine ⟨p.measurable, ?_⟩
    unfold finiteTimeIntensity
    change Measure.map (Prod.map e id) (Measure.count.prod volume) = _
    rw [← Measure.map_prod_map _ _ e.measurable measurable_id, Measure.map_id,
      (measurePreserving_count_equiv e).map_eq]
  have hQ : MeasurePreserving q ν ν' := by
    letI : SigmaFinite (finiteTimeIntensity T') := by unfold finiteTimeIntensity; infer_instance
    exact measurePreserving_pi _ _ (fun _ => hP)
  have hD (z : Fin n → T × ℝ) : correlationDensity T' n (q z) = correlationDensity T n z := by
    unfold correlationDensity
    congr 1
    funext i j
    change extendedKernel (e (z i).1 : ℝ) (z i).2 (e (z j).1 : ℝ) (z j).2 = _
    simp only [e, translateFinsetTimeEquiv_val, extendedKernel_translate, Matrix.of_apply]
  refine ⟨?_, fun f hf => ?_⟩
  · have hPos : ∀ᵐ z ∂(ν.map q), 0 ≤ correlationDensity T' n z := by
      rw [hQ.map_eq]
      exact (hA.2.2 T' n).1
    have h := q.measurableEmbedding.ae_map_iff.mp hPos
    simpa only [hD] using h
  let f' := f ∘ q.symm
  have hf' : Measurable f' := hf.comp q.symm.measurable
  have hSum (L : Ensemble) :
      sumDistinctPoints T n (translateEnsembleTime u L) f = sumDistinctPoints T' n L f' := by
    unfold sumDistinctPoints
    rw [← r.tsum_eq]
    apply tsum_congr
    intro z
    have hInj : Function.Injective (r z) ↔ Function.Injective z := by
      constructor
      · intro h i j hij
        apply h
        exact congrArg (e.toEquiv.prodCongr (Equiv.refl ℕ)) hij
      · intro h
        exact (e.toEquiv.prodCongr (Equiv.refl ℕ)).injective.comp h
    have hPoints : (fun i => ((r z i).1, L (r z i).2 (r z i).1.val)) =
        q (fun i => ((z i).1, translateEnsembleTime u L (z i).2 (z i).1.val)) := by
      funext i
      simp only [translateEnsembleTime_apply]
      change (e (z i).1, L (z i).2 (e (z i).1 : ℝ)) =
        (e (z i).1, L (z i).2 ((z i).1.val + u))
      rw [translateFinsetTimeEquiv_val]
    by_cases hz : Function.Injective z
    · rw [if_pos hz, if_pos (hInj.mpr hz), hPoints]
      simp [f']
    · rw [if_neg hz, if_neg (hInj.not.mpr hz)]
  calc
    _ = ∫⁻ L, sumDistinctPoints T n (translateEnsembleTime u L) f ∂A :=
      lintegral_map (measurable_sumDistinctPoints T n hf) (measurable_translateEnsembleTime u)
    _ = ∫⁻ L, sumDistinctPoints T' n L f' ∂A := by simp only [hSum]
    _ = ∫⁻ z, f' z * ENNReal.ofReal (correlationDensity T' n z) ∂ν' :=
      (hA.2.2 T' n).2 f' hf'
    _ = ∫⁻ z, f z * ENNReal.ofReal (correlationDensity T n z) ∂ν := by
      rw [← hQ.lintegral_comp_emb q.measurableEmbedding]
      simp [f', hD]

/-- Lemma 2.6, as an equality of the full time-translated law. -/
theorem stationaryAiryLaw_map_translate_eq {A : Measure Ensemble}
    (hA : IsStationaryAiryLaw A) (u : ℝ) :
    A.map (translateEnsembleTime u) = A :=
  stationaryAiryLaw_unique (isStationaryAiryLaw_map_translate hA u) hA

theorem stationaryAiryLaw_gapObservationLaw_at_zero {A : ProbabilityMeasure Ensemble}
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) (t : ℝ) (k : ℕ) :
    gapObservationLaw (A : Measure Ensemble) 1 t k = airyGapLaw A k := by
  unfold airyGapLaw gapObservationLaw
  have he : gapObservation 1 t k = gapObservation 1 0 k ∘ translateEnsembleTime t := by
    funext L i
    simp [gapObservation, adjacentGap]
  rw [he, ← Measure.map_map (measurable_gapObservation 1 0 k)
    (measurable_translateEnsembleTime t), stationaryAiryLaw_map_translate_eq hA t]

end

end AggarwalHuang

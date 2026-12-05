module

public import HalfSpaceKPZ.Polymer.AirySeparatedKernel
public import HalfSpaceKPZ.Polymer.AiryExtendedFredholm
public import HalfSpaceKPZ.Polymer.FredholmDisjointSum

/-! # Asymptotic independence of two Airy gap observations -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

@[expose] def airyTwoTimeLabels (a b : ℝ) : Fin 2 → ℝ := Fin.cases a (fun _ ↦ b)

private def twoAiryLabelPoint : ℝ ⊕ ℝ → Fin 2 × ℝ :=
  Sum.elim (Prod.mk 0) (Prod.mk 1)

private theorem measurePreserving_twoAiryLabelPoint (b₀ b₁ : ℝ) :
    MeasurePreserving twoAiryLabelPoint
      (fredholmDisjointMeasure (volume.restrict (Ioi b₀)) (volume.restrict (Ioi b₁)))
      (extendedAiryGapRegion (airyTwoTimeLabels b₀ b₁)) := by
  have mL : Measurable (Prod.mk (0:Fin 2) : ℝ → Fin 2 × ℝ) := measurable_prodMk_left
  have mR : Measurable (Prod.mk (1:Fin 2) : ℝ → Fin 2 × ℝ) := measurable_prodMk_left
  have mE : Measurable twoAiryLabelPoint := mL.sumElim mR
  refine ⟨mE,?_⟩
  let B := {p : Fin 2 × ℝ | airyTwoTimeLabels b₀ b₁ p.1 < p.2}
  have mB : MeasurableSet B :=
    measurableSet_lt ((measurable_of_countable (airyTwoTimeLabels b₀ b₁)).comp measurable_fst) measurable_snd
  have hcount : (Measure.count : Measure (Fin 2)) = Measure.dirac 0 + Measure.dirac 1 := by
    rw [Measure.count,Measure.sum_fintype,Fin.sum_univ_two]
  have hL : (Prod.mk (0:Fin 2)) ⁻¹' B = Ioi b₀ := rfl
  have hR : (Prod.mk (1:Fin 2)) ⁻¹' B = Ioi b₁ := rfl
  unfold fredholmDisjointMeasure extendedAiryGapRegion
  rw [Measure.map_add _ _ mE,Measure.map_map mE measurable_inl,Measure.map_map mE measurable_inr,
    hcount,Measure.add_prod,Measure.restrict_add,Measure.dirac_prod,Measure.dirac_prod]
  change ((volume.restrict (Ioi b₀)).map (Prod.mk (0:Fin 2))) +
      ((volume.restrict (Ioi b₁)).map (Prod.mk (1:Fin 2))) =
    ((volume : Measure ℝ).map (Prod.mk (0:Fin 2))).restrict B +
      ((volume : Measure ℝ).map (Prod.mk (1:Fin 2))).restrict B
  rw [Measure.restrict_map mL mB,Measure.restrict_map mR mB,hL,hR]

/-- The Airy kernel is continuous on pairs of spatial arguments. -/
theorem continuous_airyKernel_uncurry : Continuous (Function.uncurry airyKernel) := by
  simpa only [Function.uncurry_def,airyKernel_eq_inner,Function.comp_apply] using
    (continuous_airyFeature.comp continuous_fst).inner (continuous_airyFeature.comp continuous_snd)

set_option maxHeartbeats 700000 in
/-- Two Airy gap observations at increasing separation converge to the
product of their GUE Tracy–Widom marginals. -/
theorem tendsto_extendedAiryGapFunction_two_atTop (b₀ b₁ : ℝ) :
    Tendsto (fun t : ℝ ↦ extendedAiryGapFunction (airyTwoTimeLabels 0 t) (airyTwoTimeLabels b₀ b₁))
      atTop (𝓝 (cdf gueTracyWidomMeasure b₀*cdf gueTracyWidomMeasure b₁)) := by
  let μ := (volume : Measure ℝ).restrict (Ioi b₀)
  let ν := (volume : Measure ℝ).restrict (Ioi b₁)
  let M := fredholmDisjointMeasure μ ν
  let E := twoAiryLabelPoint
  let K (t : ℝ) (p q : ℝ ⊕ ℝ) :=
    extendedAiryKernel (airyTwoTimeLabels 0 t (E p).1) (E p).2 (airyTwoTimeLabels 0 t (E q).1) (E q).2
  let D := fredholmDisjointKernel airyKernel airyKernel
  let F := Sum.inl '' (Ioi b₀) ∪ Sum.inr '' (Ioi b₁)
  have hF₀ (x : ℝ) : Sum.inl x ∈ F ↔ b₀ < x := by simp [F]
  have hF₁ (x : ℝ) : Sum.inr x ∈ F ↔ b₁ < x := by simp [F]
  have mF : MeasurableSet F := measurableSet_Ioi.inl_image.union measurableSet_Ioi.inr_image
  have hF : ∀ᵐ p ∂M, p ∈ F := by
    change ∀ᵐ p ∂(μ.map Sum.inl + ν.map Sum.inr), p ∈ F
    exact ae_add_measure_iff.mpr ⟨(ae_map_iff measurable_inl.aemeasurable (p := fun z ↦ z ∈ F) mF).2
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hF₀ x).2 hx),
      (ae_map_iff measurable_inr.aemeasurable (p := fun z ↦ z ∈ F) mF).2
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hF₁ x).2 hx)⟩
  have eL : MeasurableEmbedding (Sum.inl : ℝ → ℝ ⊕ ℝ) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ hs ↦ hs.inl_image⟩
  have eR : MeasurableEmbedding (Sum.inr : ℝ → ℝ ⊕ ℝ) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs ↦ hs.inr_image⟩
  have : SigmaFinite (μ.map (Sum.inl : ℝ → ℝ ⊕ ℝ)) := eL.sigmaFinite_map
  have : SigmaFinite (ν.map (Sum.inr : ℝ → ℝ ⊕ ℝ)) := eR.sigmaFinite_map
  have : SigmaFinite M := by dsimp only [M,fredholmDisjointMeasure]; infer_instance
  have hE := measurePreserving_twoAiryLabelPoint b₀ b₁
  have mK (t : ℝ) : Measurable (Function.uncurry (K t)) :=
    (measurable_extendedAiryKernel_at_labels _).comp (hE.measurable.prodMap hE.measurable)
  obtain ⟨C,hC,hEnv⟩ := exists_abs_extendedAiryKernel_le_exp (show (0:ℝ)<1 from zero_lt_one)
  let L := min b₀ b₁
  let g (x : ℝ) := C*Real.exp (-L)*Real.exp (-x)
  let G : ℝ ⊕ ℝ → ℝ := Sum.elim g g
  have hG₀ (x : ℝ) : 0 ≤ g x := by unfold g; positivity
  have iμ : Integrable g μ := by
    simpa only [g,μ,neg_mul,one_mul] using
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b₀).const_mul (C*Real.exp (-L))
  have iν : Integrable g ν := by
    simpa only [g,ν,neg_mul,one_mul] using
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b₁).const_mul (C*Real.exp (-L))
  have hIG : Integrable G M := (eL.integrable_map_iff.2 (show Integrable (G ∘ Sum.inl) μ from iμ)).add_measure
    (eR.integrable_map_iff.2 (show Integrable (G ∘ Sum.inr) ν from iν))
  have hxy (p : ℝ ⊕ ℝ) (hp : p ∈ F) : L ≤ (E p).2 := by
    rcases p with x | y
    · exact (min_le_left _ _).trans ((hF₀ x).1 hp).le
    · exact (min_le_right _ _).trans ((hF₁ y).1 hp).le
  have hDen (t : ℝ) (ht : 3 ≤ t) (i j : Fin 2) :
      (airyTwoTimeLabels 0 t i < airyTwoTimeLabels 0 t j → 2 < airyTwoTimeLabels 0 t j-airyTwoTimeLabels 0 t i) ∧
      1 ≤ |airyTwoTimeLabels 0 t j-airyTwoTimeLabels 0 t i-2| := by
    fin_cases i <;> fin_cases j
    · change ((0:ℝ) < 0 → 2 < 0-0) ∧ 1 ≤ |(0:ℝ)-0-2|
      norm_num
    · change ((0:ℝ) < t → 2 < t-0) ∧ 1 ≤ |t-0-2|
      exact ⟨fun _ ↦ by linarith, (le_abs_self _).trans' (by linarith)⟩
    · change (t < 0 → 2 < 0-t) ∧ 1 ≤ |0-t-2|
      refine ⟨fun h ↦ by linarith,?_⟩
      rw [abs_of_neg (by linarith)]
      linarith
    · change (t < t → 2 < t-t) ∧ 1 ≤ |t-t-2|
      norm_num
  have hEst (t : ℝ) (ht : 3 ≤ t) (p : ℝ ⊕ ℝ) (q : ℝ ⊕ ℝ) (hq : q ∈ F) : ‖K t p q‖ ≤ G p := by
    let i := airyTwoTimeLabels 0 t (E p).1
    let j := airyTwoTimeLabels 0 t (E q).1
    have hD := hDen t ht (E p).1 (E q).1
    have hK := hEnv i j (by simpa only [mul_one] using hD.1) (E p).2 (E q).2
    have hQ : Real.exp (-(E q).2) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (neg_le_neg (hxy _ hq))
    have hG : G p = g (E p).2 := by cases p <;> rfl
    rw [Real.norm_eq_abs,hG]
    change |extendedAiryKernel i (E p).2 j (E q).2| ≤ _
    refine (hK.trans ?_)
    simp only [mul_one,neg_mul,one_mul,neg_add_rev,Real.exp_add]
    have hden' : (1:ℝ) ≤ |j-i-2| := hD.2
    calc
      _ ≤ C*(Real.exp (-(E q).2)*Real.exp (-(E p).2)) :=
        div_le_self (by positivity) hden'
      _ ≤ _ := by
        unfold g
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (Real.exp_nonneg _)) hC
  have hLim (p q : ℝ ⊕ ℝ) :
      Tendsto (fun t : ℝ ↦ K t p q) atTop (𝓝 (D p q)) := by
    rcases p with x | x <;> rcases q with y | y
    · simp [K,D,E,twoAiryLabelPoint,airyTwoTimeLabels,fredholmDisjointKernel,extendedAiryKernel_eq_airyKernel]
    · exact tendsto_extendedAiryKernel_of_timeDifference_atTop (s := fun _ : ℝ ↦ 0) (t := id)
        (tendsto_id.congr fun z : ℝ ↦ (sub_zero z).symm) x y
    · exact tendsto_extendedAiryKernel_of_timeDifference_atBot (s := id) (t := fun _ : ℝ ↦ 0)
        (by simpa only [id,zero_sub] using (tendsto_neg_atTop_atBot : Tendsto Neg.neg atTop (atBot : Filter ℝ))) x y
    · simp [K,D,E,twoAiryLabelPoint,airyTwoTimeLabels,fredholmDisjointKernel,extendedAiryKernel_eq_airyKernel]
  have hFred := tendsto_fredholmDet_of_rowEnvelope M K D (Eventually.of_forall mK) hIG
    (fun z ↦ Sum.recOn z hG₀ hG₀) hF
    ((eventually_ge_atTop (3:ℝ)).mono fun t ht p _ q hq ↦ hEst t ht p q hq) (fun p _ q _ ↦ hLim p q)
  have hEach (t : ℝ) : gramFredholmDet M (K t) =
      extendedAiryGapFunction (airyTwoTimeLabels 0 t) (airyTwoTimeLabels b₀ b₁) := by
    have : SigmaFinite (extendedAiryGapRegion (airyTwoTimeLabels b₀ b₁)) := by
      unfold extendedAiryGapRegion
      infer_instance
    exact gramFredholmDet_eq_of_measurePreserving hE
      (fun p q ↦ extendedAiryKernel (airyTwoTimeLabels 0 t p.1) p.2 (airyTwoTimeLabels 0 t q.1) q.2)
      (measurable_extendedAiryKernel_at_labels (airyTwoTimeLabels 0 t))
  have hGμ (x : ℝ) (_ : x ∈ Ioi b₀) (y : ℝ) (hy : y ∈ Ioi b₀) : ‖airyKernel x y‖ ≤ g x := by
    simpa [K,E,twoAiryLabelPoint,airyTwoTimeLabels,extendedAiryKernel_eq_airyKernel,G] using
      hEst 3 (by norm_num) (Sum.inl x) (Sum.inl y) ((hF₀ _).2 hy)
  have hGν (x : ℝ) (_ : x ∈ Ioi b₁) (y : ℝ) (hy : y ∈ Ioi b₁) : ‖airyKernel x y‖ ≤ g x := by
    simpa [K,E,twoAiryLabelPoint,airyTwoTimeLabels,extendedAiryKernel_eq_airyKernel,G] using
      hEst 3 (by norm_num) (Sum.inr x) (Sum.inr y) ((hF₁ _).2 hy)
  let P (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  have hP (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ∈ P n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with n hn
    exact abs_le.mp hn
  have hFact := gramFredholmDet_disjoint_of_exhaustion μ ν measurableSet_Ioi measurableSet_Ioi
    (ae_restrict_mem measurableSet_Ioi) (ae_restrict_mem measurableSet_Ioi) P P (fun _ ↦ isCompact_Icc)
    (fun _ ↦ isCompact_Icc) (fun x _ ↦ hP x) (fun x _ ↦ hP x) airyKernel airyKernel
    measurable_airyKernel measurable_airyKernel (fun _ ↦ continuous_airyKernel_uncurry.continuousOn)
    (fun _ ↦ continuous_airyKernel_uncurry.continuousOn) iμ iν hG₀ hG₀ hGμ hGν
  have hAir (b : ℝ) : gramFredholmDet (volume.restrict (Ioi b)) airyKernel = cdf gueTracyWidomMeasure b :=
    (cdf_gueTracyWidomMeasure b).symm
  rw [show gramFredholmDet M D = _ from hFact,hAir,hAir] at hFred
  exact hFred.congr hEach

end HalfSpaceKPZ.Polymer

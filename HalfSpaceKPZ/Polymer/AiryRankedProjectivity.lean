module

public import HalfSpaceKPZ.Polymer.AiryRankedFiniteLaws

/-! # Projectivity of the ranked Airy laws on nested time grids -/

noncomputable section
public section

open Filter MeasureTheory Set Finset
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Relabelling a weighted Airy observation agrees with removing the
omitted labels when the deletion weight there is zero. -/
theorem extendedAiryCountFredholm_reindex {j k : ℕ} (t b : Fin k → ℝ) (e : Fin j ↪ Fin k)
    (d : Fin k × ℝ → ℝ) (md : Measurable d) (hd : ∀ p, p.1 ∉ range e → d p = 0) :
    extendedAiryCountFredholm (t ∘ e) (b ∘ e) (d ∘ Prod.map e (id : ℝ → ℝ)) =
      extendedAiryCountFredholm t b d := by
  let f := Prod.map e (id : ℝ → ℝ)
  let μ := extendedAiryGapRegion (b ∘ e)
  let ν := extendedAiryGapRegion b
  let B : Set (Fin k × ℝ) := Prod.fst ⁻¹' range e
  let w (p : Fin k × ℝ) := ENNReal.ofReal (d p)
  have mw : Measurable w := ENNReal.measurable_ofReal.comp md
  have mB : MeasurableSet B := (finite_range e).measurableSet.preimage measurable_fst
  have h₀ : MeasurePreserving f μ (ν.restrict B) := measurePreserving_finEmbedding_airyGapRegion b e
  have hW : B.indicator w = w := by
    funext p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      change 0 = ENNReal.ofReal (d p)
      rw [hd p hp,ENNReal.ofReal_zero]
  have h₁ : MeasurePreserving f (μ.withDensity (w ∘ f)) (ν.withDensity w) := by
    refine ⟨h₀.measurable,?_⟩
    rw [← hW,withDensity_indicator mB,hW]
    ext A mA
    rw [Measure.map_apply h₀.measurable mA,withDensity_apply _ (h₀.measurable mA),withDensity_apply _ mA,
      ← h₀.map_eq,Measure.restrict_map h₀.measurable mA,lintegral_map mw h₀.measurable]
    rfl
  let _ : SigmaFinite (ν.withDensity w) := by unfold ν extendedAiryGapRegion; infer_instance
  exact gramFredholmDet_eq_of_measurePreserving h₁
    (fun p q ↦ extendedAiryKernel (t p.1) p.2 (t q.1) q.2) (measurable_extendedAiryKernel_at_labels t)

private theorem airyRankedFiniteLaw_real_Iic_of_countLimit {k q : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) (b : Fin q → ℝ)
    (L : ℝ) (hL : ∀ j, L ≤ b j) (Q : ProbabilityMeasure (Fin (Fintype.card (Fin q → Bool)) → ℕ))
    (hQ : Tendsto (fun n ↦ hermiteSoftEdgeCellCountLaw n t (fun _ ↦ L) ht (airyUpperRaySignature s b)
      (measurable_airyUpperRaySignature s b)) atTop (𝓝 Q)) :
    (airyRankedFiniteLaw t ht s i : Measure (Fin q → ℝ)).real (Iic b) =
      (Q : Measure _).real (airyOrderedCountOrthant i) := by
  obtain ⟨Q',hPGF,hO⟩ := (exists_tendsto_airyRankedFiniteLaw t ht s i).choose_spec.2 b L hL
  have hP (z : Fin (Fintype.card (Fin q → Bool)) → ℝ) (hz : ∀ c, z c ∈ Ioo (0:ℝ) 1) :=
    integral_airyCellCountLaw_eq_fredholm_of_tendsto t (fun _ ↦ L) ht
      (hermiteOccupiedSoftEdgeConvergence t).to_extended _ (measurable_airyUpperRaySignature s b)
      Q hQ z (fun c ↦ ⟨(hz c).1.le,(hz c).2.le⟩)
  have hEq := map_eq_of_jointCountGenerating_eq (μ := (Q' : Measure _)) (ν := (Q : Measure _))
    measurable_id measurable_id (fun z hz ↦ (hPGF z hz).trans (hP z hz).symm)
  rw [Measure.map_id,Measure.map_id] at hEq
  change (airyRankedFiniteLaw t ht s i : Measure (Fin q → ℝ)).real (Iic b) = _ at hO
  rwa [hEq] at hO

/-- Enlarging a time grid preserves the limiting law of every finite
list of queries in the retained time labels. -/
theorem airyRankedFiniteLaw_embed_times {j k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (e : Fin (j+1) ↪o Fin (k+1)) (s : Fin q → Fin (j+1)) (i : Fin q → ℕ) :
    airyRankedFiniteLaw t ht (e ∘ s) i = airyRankedFiniteLaw (t ∘ e) (ht.comp e.strictMono) s i := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_realPi_eq_of_real_Iic
  intro b
  obtain ⟨L,hL⟩ := Finite.bddBelow_range b
  let lab := airyUpperRaySignature s b
  let lab' := airyUpperRaySignature (e ∘ s) b
  let c₀ := Fintype.equivFin (Fin q → Bool) (fun _ ↦ false)
  let T (x : Fin (Fintype.card (Fin q → Bool)) → ℕ) c := if c = c₀ then 0 else x c
  obtain ⟨Q,hQ,_⟩ := exists_tendsto_airyCellCountLaw_of_hermite (t ∘ e) (fun _ ↦ L) (ht.comp e.strictMono)
    (hermiteOccupiedSoftEdgeConvergence (t ∘ e)).to_extended lab (measurable_airyUpperRaySignature s b)
  obtain ⟨Q',hQ',_⟩ := exists_tendsto_airyCellCountLaw_of_hermite t (fun _ ↦ L) ht
    (hermiteOccupiedSoftEdgeConvergence t).to_extended lab' (measurable_airyUpperRaySignature (e ∘ s) b)
  rw [airyRankedFiniteLaw_real_Iic_of_countLimit t ht (e ∘ s) i b L (fun j ↦ hL (mem_range_self j)) Q' hQ',
    airyRankedFiniteLaw_real_Iic_of_countLimit (t ∘ e) (ht.comp e.strictMono) s i b L
      (fun j ↦ hL (mem_range_self j)) Q hQ]
  have hTrim : (Q' : Measure _).map T = (Q : Measure _).map T := by
    apply map_eq_of_jointCountGenerating_eq (measurable_of_countable T) (measurable_of_countable T)
    intro z hz
    let z' c := if c = c₀ then (1:ℝ) else z c
    have hz' (c) : z' c ∈ Icc (0:ℝ) 1 := by
      by_cases hc : c=c₀
      · simp [z',hc]
      · exact by simpa [z',hc] using (show z c ∈ Icc (0:ℝ) 1 from ⟨(hz c).1.le,(hz c).2.le⟩)
    have hExp (x : Fin (Fintype.card (Fin q → Bool)) → ℕ) :
        (∏ c, (z c)^((T x) c)) = ∏ c, (z' c)^(x c) := by
      apply Finset.prod_congr rfl
      intro c _
      by_cases hc : c=c₀ <;> simp [T,z',hc]
    simp_rw [hExp]
    rw [integral_airyCellCountLaw_eq_fredholm_of_tendsto t (fun _ ↦ L) ht
      (hermiteOccupiedSoftEdgeConvergence t).to_extended lab' (measurable_airyUpperRaySignature (e ∘ s) b)
      Q' hQ' z' hz',integral_airyCellCountLaw_eq_fredholm_of_tendsto (t ∘ e) (fun _ ↦ L) (ht.comp e.strictMono)
      (hermiteOccupiedSoftEdgeConvergence (t ∘ e)).to_extended lab (measurable_airyUpperRaySignature s b) Q hQ z' hz']
    let d (p : Fin (k+1) × ℝ) := 1-z' (lab' p)
    have md : Measurable d := measurable_const.sub ((measurable_of_countable z').comp
      (measurable_airyUpperRaySignature (e ∘ s) b))
    have hOmit (p : Fin (k+1) × ℝ) (hp : p.1 ∉ range e.toEmbedding) : d p = 0 := by
      have hLab : lab' p = c₀ := by
        have hCells : upperRayCell (e ∘ s) b p = fun _ ↦ false := by
          funext a
          have ha : p.1 ≠ e (s a) := fun he ↦ hp ⟨s a,he.symm⟩
          simp [upperRayCell,ha]
        exact congrArg (Fintype.equivFin (Fin q → Bool)) hCells
      simp [d,hLab,z']
    have hRe := extendedAiryCountFredholm_reindex t (fun _ ↦ L) e.toEmbedding d md hOmit
    have hEq : d ∘ Prod.map e.toEmbedding (id : ℝ → ℝ) = fun p ↦ 1-z' (lab p) := by
      funext p
      change 1-z' (lab' (e p.1,p.2)) = 1-z' (lab p)
      have hp : lab' (e p.1,p.2) = lab p := by
        have hCells : upperRayCell (e ∘ s) b (e p.1,p.2) = upperRayCell s b p := by
          funext a
          simp [upperRayCell,e.injective.eq_iff]
        exact congrArg (Fintype.equivFin (Fin q → Bool)) hCells
      rw [hp]
    rw [hEq] at hRe
    exact hRe.symm
  let A := airyOrderedCountOrthant i
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hPre : T ⁻¹' A = A := by
    ext x
    change (∀ j, (∑ c ∈ univ.filter (fun c ↦ (Fintype.equivFin (Fin q → Bool)).symm c j = true), T x c) ≤ i j) ↔
      ∀ j, (∑ c ∈ univ.filter (fun c ↦ (Fintype.equivFin (Fin q → Bool)).symm c j = true), x c) ≤ i j
    have he (j : Fin q) :
        (∑ c ∈ univ.filter (fun c ↦ (Fintype.equivFin (Fin q → Bool)).symm c j = true), T x c) =
          ∑ c ∈ univ.filter (fun c ↦ (Fintype.equivFin (Fin q → Bool)).symm c j = true), x c := by
      apply Finset.sum_congr rfl
      intro c hc
      have hn : c ≠ c₀ := by
        rintro rfl
        simpa [c₀] using (mem_filter.mp hc).2
      simp [T,hn]
    simp only [he]
  have hEq := congrArg (fun μ : Measure (Fin (Fintype.card (Fin q → Bool)) → ℕ) ↦ μ A) hTrim
  rw [Measure.map_apply (measurable_of_countable T) hA,Measure.map_apply (measurable_of_countable T) hA,hPre] at hEq
  exact congrArg ENNReal.toReal hEq

end HalfSpaceKPZ.Polymer

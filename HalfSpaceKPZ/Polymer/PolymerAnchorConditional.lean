module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorLaw
public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorTransfer
public import HalfSpaceKPZ.Polymer.PolymerAnchorStrip

/-! # Conditional boundary data for the full and symmetric polymer anchors -/

public section

open MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ.Polymer

private theorem grskFullAnchorLaw_finite (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    IsFiniteMeasure (grskFullAnchorLaw n θ) := by
  let h := grskFullAnchorLaw_isProbability n hθ
  infer_instance

private theorem grskSymmetricAnchorLaw_finite (n : ℕ) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α) :
    IsFiniteMeasure (grskSymmetricAnchorLaw n θ α) := by
  let h := grskSymmetricAnchorLaw_isProbability n hθ hα
  infer_instance

/-- The full and symmetric anchor laws, with the same independent exterior,
give the same conditional kernel for a measurable function of the vertical
anchor transfer and the exterior. -/
theorem exists_same_grskAnchor_boundary_kernel {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    (n : ℕ) (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α)
    (τ : Measure E) [IsProbabilityMeasure τ]
    (F : (Fin (n+1) → Fin (n+1) → ℝ) × E → O) (hF : Measurable F) :
    ∃ recover : (GRSKLowerIndex (n+1) → ℝ) → (Fin (n+1) → Fin (n+1) → ℝ),
      Measurable recover ∧
      (∀ w : GRSKRectangle (n+1) (n+1), recover
          (logArray (grskRestrictLower (geometricRSKRectangle (n+1) (n+1) w))) =
        stripTransfer (grskRows w le_rfl)) ∧
      ∃ η : Kernel (GRSKAnchorDiag (n+1)) O, IsMarkovKernel η ∧
        let obs := fun z : GRSKAnchorPattern (n+1) × E ↦
          (z.1.1, F (recover ((grskSymmetricAnchorCoordinates (n+1)).symm z.1), z.2))
        (((grskFullAnchorLaw n θ).fst).prod τ).map obs =
            (grskFullAnchorLaw n θ).fst.fst.compProd η ∧
          ((grskSymmetricAnchorLaw n θ α).prod τ).map obs =
            (grskSymmetricAnchorLaw n θ α).fst.compProd η := by
  obtain ⟨recover, hrecover, hrecover_eq⟩ := exists_measurable_grskAnchorTransfer n
  obtain ⟨κ, hκ, hfull, hsym⟩ := exists_same_grskAnchor_conditional_pattern n θ α hθ hα
  let G (z : GRSKAnchorPattern (n+1) × E) :=
    F (recover ((grskSymmetricAnchorCoordinates (n+1)).symm z.1), z.2)
  have hG : Measurable G := hF.comp
    (((hrecover.comp (grskSymmetricAnchorCoordinates (n+1)).symm.measurable).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨η, hη, hout⟩ := exists_anchorExterior_observation_kernel κ τ G hG
  let hFinit := grskFullAnchorLaw_finite n hθ
  let hSinit := grskSymmetricAnchorLaw_finite n hθ hα
  refine ⟨recover, hrecover, hrecover_eq, η, hη, ?_⟩
  dsimp only
  constructor
  · have hh := hout (grskFullAnchorLaw n θ).fst.fst
    rwa [← hfull] at hh
  · have hh := hout (grskSymmetricAnchorLaw n θ α).fst
    rwa [← hsym] at hh

/-- The diagonal and lower pattern computed from full anchor log weights. -/
@[expose] noncomputable def fullAnchorPatternFromLogs (n : ℕ) (x : (Fin (n+1) × Fin (n+1)) → ℝ) :
    GRSKAnchorPattern (n+1) :=
  (grskFullAnchorCoordinates (n+1) (grskLogged (geometricRSKRectangle (n+1) (n+1)) x)).1

/-- The diagonal and lower pattern computed from symmetric anchor log weights. -/
@[expose] noncomputable def symmetricAnchorPatternFromLogs (n : ℕ) (x : GRSKLowerIndex (n+1) → ℝ) :
    GRSKAnchorPattern (n+1) :=
  grskSymmetricAnchorCoordinates (n+1) (grskSymmetricLogged (n+1) x)

private theorem measurable_fullAnchorPatternFromLogs (n : ℕ) : Measurable (fullAnchorPatternFromLogs n) :=
  ((grskFullAnchorCoordinates (n+1)).measurable.comp
    (measurePreserving_log_geometricRSKRectangle (n+1) (n+1)).measurable).fst

theorem measurable_symmetricAnchorPatternFromLogs (n : ℕ) :
    Measurable (symmetricAnchorPatternFromLogs n) :=
  (grskSymmetricAnchorCoordinates (n+1)).measurable.comp (measurePreserving_log_geometricRSKSymmetric (n+1)).measurable

theorem measurable_environment_symmetricWeight (θ α : ℝ) (p : Site) :
    Measurable (fun ω ↦ symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) p) := by
  unfold symmetricWeights
  split_ifs
  · exact measurable_environment_bulkWeight p
  · exact (measurable_environment_boundaryWeight θ α p.1).div_const 2
  · exact measurable_environment_bulkWeight p.swap

private theorem exteriorLogLaw_isProbability {E : Type*} [Fintype E] {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)) :=
  logGammaArrayLaw_isProbability _ _ (fun _ ↦ mul_pos two_pos hθ)

/-- In the full polymer environment the anchor output and the exterior
have the corresponding product law. -/
theorem map_fullAnchorPattern_exterior {E : Type*} [Fintype E] (P : ℤ) (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (e : E ↪ Site) (he : ∀ i, e i ∈ anchorExteriorSites P (P + n)) :
    (environmentLaw θ).map (fun ω ↦
      (fullAnchorPatternFromLogs n (fun p ↦ Real.log (bulkWeight ω (verticalAnchorEmbedding P (n+1) p))),
       fun i ↦ Real.log (bulkWeight ω (e i)))) =
      (grskFullAnchorLaw n θ).fst.prod (logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)) := by
  let M := logGammaArrayLaw (fun _ : Fin (n+1) × Fin (n+1) ↦ 2 * θ) (fun _ ↦ 1)
  let τ := logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)
  let hτ := exteriorLogLaw_isProbability (E := E) hθ
  let A (ω : Environment) :=
    ((fun p ↦ Real.log (bulkWeight ω (verticalAnchorEmbedding P (n+1) p))),
     (fun i ↦ Real.log (bulkWeight ω (e i))))
  have hA : Measurable A := (Measurable.of_eval fun p ↦ (measurable_environment_bulkWeight
    (verticalAnchorEmbedding P (n+1) p)).log).prodMk
      (Measurable.of_eval fun i ↦ (measurable_environment_bulkWeight (e i)).log)
  have hM : (environmentLaw θ).map A = M.prod τ :=
    map_fullAnchorExterior_log hθ (verticalAnchorEmbedding P (n+1)) e verticalAnchorEmbedding_mem he
  have hFull : M.map (fullAnchorPatternFromLogs n) = (grskFullAnchorLaw n θ).fst := by
    have hLogged : Measurable (grskLogged (geometricRSKRectangle (n+1) (n+1))) :=
      (measurePreserving_log_geometricRSKRectangle (n+1) (n+1)).measurable
    unfold grskFullAnchorLaw Measure.fst
    rw [Measure.map_map (grskFullAnchorCoordinates (n+1)).measurable hLogged,
      Measure.map_map measurable_fst ((grskFullAnchorCoordinates (n+1)).measurable.comp hLogged)]
    rfl
  have hG := (measurable_fullAnchorPatternFromLogs n).prodMap (measurable_id (α := E → ℝ))
  change (environmentLaw θ).map ((Prod.map (fullAnchorPatternFromLogs n) id) ∘ A) = _
  rw [← Measure.map_map hG hA, hM, ← Measure.map_prod_map _ _
    (measurable_fullAnchorPatternFromLogs n) measurable_id, Measure.map_id, hFull]

/-- In the symmetric polymer environment the anchor output and exterior
also have the corresponding product law, with the common exterior factor. -/
theorem map_symmetricAnchorPattern_exterior {E : Type*} [Fintype E] (P : ℤ) (n : ℕ) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ + α) (e : E ↪ Site)
    (he : ∀ i, e i ∈ anchorExteriorSites P (P + n)) :
    (environmentLaw θ).map (fun ω ↦
      (symmetricAnchorPatternFromLogs n (fun p ↦ Real.log
        (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (anchorLowerEmbedding P (n+1) p))),
       fun i ↦ Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (e i)))) =
      (grskSymmetricAnchorLaw n θ α).prod (logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)) := by
  let M := logGammaArrayLaw (fun p : GRSKLowerIndex (n+1) ↦ grskSymmetricShape θ α p) grskSymmetricScale
  let τ := logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)
  let hτ := exteriorLogLaw_isProbability (E := E) hθ
  let A (ω : Environment) :=
    ((fun p ↦ Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)
      (anchorLowerEmbedding P (n+1) p))),
     (fun i ↦ Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (e i))))
  have hA : Measurable A := (Measurable.of_eval fun p ↦ (measurable_environment_symmetricWeight θ α
    (anchorLowerEmbedding P (n+1) p)).log).prodMk
      (Measurable.of_eval fun i ↦ (measurable_environment_symmetricWeight θ α (e i)).log)
  have hM : (environmentLaw θ).map A = M.prod τ := by
    unfold A
    rw [map_symmetricAnchorExterior_log hθ hα (anchorLowerEmbedding P (n+1)) e anchorLowerEmbedding_mem he]
    unfold M
    congr 2 <;> funext p <;> simp [symmetricWeightShape, symmetricWeightScale, grskSymmetricShape, grskSymmetricScale]
  have hSym : M.map (symmetricAnchorPatternFromLogs n) = grskSymmetricAnchorLaw n θ α := by
    have hLogged : Measurable (grskSymmetricLogged (n+1)) :=
      (measurePreserving_log_geometricRSKSymmetric (n+1)).measurable
    unfold grskSymmetricAnchorLaw
    rw [Measure.map_map (grskSymmetricAnchorCoordinates (n+1)).measurable hLogged]
    rfl
  have hG := (measurable_symmetricAnchorPatternFromLogs n).prodMap (measurable_id (α := E → ℝ))
  change (environmentLaw θ).map ((Prod.map (symmetricAnchorPatternFromLogs n) id) ∘ A) = _
  rw [← Measure.map_map hG hA, hM, ← Measure.map_prod_map _ _
    (measurable_symmetricAnchorPatternFromLogs n) measurable_id, Measure.map_id, hSym]

private theorem fullAnchorCoordinates_lower_inverse {n : ℕ}
    (x : (Fin n × Fin n) → ℝ) :
    (grskSymmetricAnchorCoordinates n).symm (grskFullAnchorCoordinates n x).1 =
      fun p : GRSKLowerIndex n ↦ x p.val := by
  apply (grskSymmetricAnchorCoordinates n).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rw [grskFullAnchorCoordinates_diagonal, grskSymmetricAnchorCoordinates_diagonal]
  · funext p
    rw [grskFullAnchorCoordinates_lower, grskSymmetricAnchorCoordinates_lower]

private theorem ae_fullAnchorTransfer_from_pattern (P : ℤ) (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (recover : (GRSKLowerIndex (n+1) → ℝ) → (Fin (n+1) → Fin (n+1) → ℝ))
    (hrecover : ∀ w : GRSKRectangle (n+1) (n+1), recover
      (logArray (grskRestrictLower (geometricRSKRectangle (n+1) (n+1) w))) =
      stripTransfer (grskRows w le_rfl)) :
    ∀ᵐ ω ∂environmentLaw θ, recover ((grskSymmetricAnchorCoordinates (n+1)).symm
      (fullAnchorPatternFromLogs n (fun p ↦ Real.log (bulkWeight ω (verticalAnchorEmbedding P (n+1) p))))) =
        stripTransfer (verticalStripRows (bulkWeight ω) P P (n+1) (n+1)) := by
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  let w : GRSKRectangle (n+1) (n+1) :=
    fun p ↦ ⟨bulkWeight ω (verticalAnchorEmbedding P (n+1) p), hω _⟩
  change recover ((grskSymmetricAnchorCoordinates (n+1)).symm
    (fullAnchorPatternFromLogs n (logArray w))) = _
  unfold fullAnchorPatternFromLogs
  rw [fullAnchorCoordinates_lower_inverse]
  change recover (logArray (grskRestrictLower
    (geometricRSKRectangle (n+1) (n+1) (expArray (logArray w))))) = _
  rw [expArray_logArray, hrecover, grskRows_eq_verticalStripRows (P := P) (w := bulkWeight ω) w (fun _ ↦ rfl)]

private theorem ae_symmetricAnchorTransfer_from_pattern (P : ℤ) (n : ℕ) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ + α)
    (recover : (GRSKLowerIndex (n+1) → ℝ) → (Fin (n+1) → Fin (n+1) → ℝ))
    (hrecover : ∀ w : GRSKRectangle (n+1) (n+1), recover
      (logArray (grskRestrictLower (geometricRSKRectangle (n+1) (n+1) w))) =
      stripTransfer (grskRows w le_rfl)) :
    ∀ᵐ ω ∂environmentLaw θ, recover ((grskSymmetricAnchorCoordinates (n+1)).symm
      (symmetricAnchorPatternFromLogs n (fun p ↦ Real.log
        (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (anchorLowerEmbedding P (n+1) p))))) =
      stripTransfer (verticalStripRows (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)) P P (n+1) (n+1)) := by
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  let S := symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)
  have hpos (p : Site) : 0 < S p := by
    unfold S symmetricWeights
    split_ifs
    · exact hω _
    · exact div_pos (boundaryWeight_pos hα _ _) two_pos
    · exact hω _
  let w : GRSKRectangle (n+1) (n+1) :=
    fun p ↦ ⟨S (verticalAnchorEmbedding P (n+1) p), hpos _⟩
  have hw : grskTranspose w = w := by
    funext p
    apply Subtype.ext
    change S (verticalAnchorEmbedding P (n+1) p.swap) = S (verticalAnchorEmbedding P (n+1) p)
    exact symmetricWeights_swap (bulkWeight ω) (boundaryWeight θ α ω) (verticalAnchorEmbedding P (n+1) p)
  have hEq : (fun p : GRSKLowerIndex (n+1) ↦ Real.log (S (anchorLowerEmbedding P (n+1) p))) =
      logArray (grskRestrictLower w) := by
    funext p
    change Real.log (S (anchorLowerEmbedding P (n+1) p)) =
      Real.log (S (verticalAnchorEmbedding P (n+1) p.val))
    exact congrArg Real.log (symmetricWeights_verticalAnchorEmbedding_lower (P := P)
      (bulkWeight ω) (boundaryWeight θ α ω) p).symm
  change recover ((grskSymmetricAnchorCoordinates (n+1)).symm
    (symmetricAnchorPatternFromLogs n (fun p ↦ Real.log (S (anchorLowerEmbedding P (n+1) p))))) = _
  rw [hEq]
  unfold symmetricAnchorPatternFromLogs
  rw [MeasurableEquiv.symm_apply_apply]
  change recover (logArray (grskRestrictLower (geometricRSKRectangle (n+1) (n+1)
    (grskReflectLower (expArray (logArray (grskRestrictLower w))))))) = _
  rw [expArray_logArray, grskReflectLower_restrict_of_symmetric hw, hrecover,
    grskRows_eq_verticalStripRows (P := P) (w := S) w (fun _ ↦ rfl)]

/-- The actual full and symmetric polymer environments have one conditional
boundary-data kernel given their respective anchor shapes. The observable
may use the anchor vertical transfer and any finite collection of vertical
exterior weights. -/
theorem exists_same_polymerAnchor_boundary_kernel {E O : Type*} [Fintype E] [MeasurableSpace O]
    (P : ℤ) (n : ℕ) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α)
    (e : E ↪ Site) (he : ∀ i, e i ∈ anchorExteriorSites P (P + n))
    (F : (Fin (n+1) → Fin (n+1) → ℝ) × (E → ℝ) → O) (hF : Measurable F) :
    ∃ η : Kernel (GRSKAnchorDiag (n+1)) O, IsMarkovKernel η ∧
      (environmentLaw θ).map (fun ω ↦
        ((fullAnchorPatternFromLogs n (fun p ↦ Real.log (bulkWeight ω (verticalAnchorEmbedding P (n+1) p)))).1,
         F (stripTransfer (verticalStripRows (bulkWeight ω) P P (n+1) (n+1)),
           fun i ↦ Real.log (bulkWeight ω (e i))))) =
           (grskFullAnchorLaw n θ).fst.fst.compProd η ∧
      (environmentLaw θ).map (fun ω ↦
        ((symmetricAnchorPatternFromLogs n (fun p ↦ Real.log
          (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (anchorLowerEmbedding P (n+1) p)))).1,
         F (stripTransfer (verticalStripRows (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω))
             P P (n+1) (n+1)),
           fun i ↦ Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (e i))))) =
           (grskSymmetricAnchorLaw n θ α).fst.compProd η := by
  let τ := logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)
  let hτ : IsProbabilityMeasure τ := exteriorLogLaw_isProbability (E := E) hθ
  obtain ⟨recover, hm, hrec, η, hη, hFull, hSym⟩ :=
    exists_same_grskAnchor_boundary_kernel n θ α hθ hα τ F hF
  let obs (z : GRSKAnchorPattern (n+1) × (E → ℝ)) :=
    (z.1.1, F (recover ((grskSymmetricAnchorCoordinates (n+1)).symm z.1), z.2))
  have hobs : Measurable obs := measurable_fst.fst.prodMk (hF.comp
    (((hm.comp (grskSymmetricAnchorCoordinates (n+1)).symm.measurable).comp measurable_fst).prodMk measurable_snd))
  refine ⟨η, hη, ?_, ?_⟩
  · let Z (ω : Environment) :=
      (fullAnchorPatternFromLogs n (fun p ↦ Real.log (bulkWeight ω (verticalAnchorEmbedding P (n+1) p))),
       fun i ↦ Real.log (bulkWeight ω (e i)))
    have hZ : Measurable Z := ((measurable_fullAnchorPatternFromLogs n).comp
      (Measurable.of_eval fun _ ↦ (measurable_environment_bulkWeight _).log)).prodMk
        (Measurable.of_eval fun _ ↦ (measurable_environment_bulkWeight _).log)
    calc
      _ = (environmentLaw θ).map (obs ∘ Z) := by
        apply Measure.map_congr
        filter_upwards [ae_fullAnchorTransfer_from_pattern P n hθ recover hrec] with ω hω
        change (_, F (stripTransfer (verticalStripRows (bulkWeight ω) P P (n+1) (n+1)), _)) =
          ((Z ω).1.1, F (recover ((grskSymmetricAnchorCoordinates (n+1)).symm (Z ω).1), (Z ω).2))
        rw [hω]
      _ = _ := by
        rw [← Measure.map_map hobs hZ, show (environmentLaw θ).map Z = _ from
          map_fullAnchorPattern_exterior P n hθ e he]
        exact hFull
  · let Z (ω : Environment) :=
      (symmetricAnchorPatternFromLogs n (fun p ↦ Real.log
        (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (anchorLowerEmbedding P (n+1) p))),
       fun i ↦ Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (e i)))
    have hZ : Measurable Z := ((measurable_symmetricAnchorPatternFromLogs n).comp
      (Measurable.of_eval fun _ ↦ (measurable_environment_symmetricWeight θ α _).log)).prodMk
        (Measurable.of_eval fun _ ↦ (measurable_environment_symmetricWeight θ α _).log)
    calc
      _ = (environmentLaw θ).map (obs ∘ Z) := by
        apply Measure.map_congr
        filter_upwards [ae_symmetricAnchorTransfer_from_pattern P n hθ hα recover hrec] with ω hω
        change (_, F (stripTransfer (verticalStripRows (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω))
          P P (n+1) (n+1)), _)) =
          ((Z ω).1.1, F (recover ((grskSymmetricAnchorCoordinates (n+1)).symm (Z ω).1), (Z ω).2))
        rw [hω]
      _ = _ := by
        rw [← Measure.map_map hobs hZ, show (environmentLaw θ).map Z = _ from
          map_symmetricAnchorPattern_exterior P n hθ hα e he]
        exact hSym

end HalfSpaceKPZ.Polymer

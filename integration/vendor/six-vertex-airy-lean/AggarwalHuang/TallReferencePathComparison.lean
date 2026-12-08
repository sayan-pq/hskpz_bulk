import AggarwalHuang.TallReferenceComparison
import AggarwalHuang.UnitBridgeHeightCoupling
import AggarwalHuang.BridgeSectionBottomTail

/-!
# Comparing increasing path events on a good exterior

Height monotonicity persists for measurable increasing events on the
whole resampled block. The comparison to a Gibbs reference can
therefore control events involving all times at once.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem avoidanceBlockMeasure_map_normalizeTopBlock
    {a b : ℝ} (hab : a < b) (c : ℝ) (m : ℕ) (X : Ensemble) :
    (avoidanceBlockMeasure 1 a b 0 m X).map (normalizeTopBlock a b c) =
      normalizedRestriction
        (independentUnitBridges (normalizedEndpoint a b c a m X) (normalizedEndpoint a b c b m X))
        (unitBridgeAvoidanceEvent (normalizedFloor a b c m X) (fun _ => ⊤)) := by
  ext F hF
  rw [Measure.map_apply (continuous_normalizeTopBlock a b c m).measurable hF,
    avoidanceBlockMeasure_normalized_preimage hab c m X hF,normalizedRestriction_apply_ratio _ _ hF]

/-- Height domination of the endpoints and wall orders all increasing
events of the two top blocks. -/
theorem avoidanceBlockMeasure_increasing_compare {a b : ℝ} (hab : a < b) (m : ℕ)
    {X Y : Ensemble} (hDom : TallBridgeExteriorLE a b m X Y)
    (hOX : StrictlyOrdered X) (hOY : StrictlyOrdered Y)
    (hX : 0 < blockBridgeMeasure 1 a b 0 m X {Z | AcceptsBlock a b 0 m X Z})
    (hY : 0 < blockBridgeMeasure 1 a b 0 m Y {Z | AcceptsBlock a b 0 m Y Z})
    {F : Set (Block m)} (hF : MeasurableSet F)
    (hIncreasing : ∀ ⦃p q : Block m⦄, (∀ i t, p i t ≤ q i t) → p ∈ F → q ∈ F) :
    avoidanceBlockMeasure 1 a b 0 m X F ≤ avoidanceBlockMeasure 1 a b 0 m Y F := by
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  let N := normalizeTopBlock (m := m) a b 0
  let S := scaleBridgeFamily (n := m+1) d
  let wall (L : Ensemble) : UnitPath := d⁻¹ • (L (m+1)).comp (physicalTime a b)
  let endpoint (L : Ensemble) (s : ℝ) := normalizedEndpoint a b 0 s m L
  have hWall (L : Ensemble) : normalizedFloor a b 0 m L = fun t => (wall L t : EReal) := by
    funext t
    simp only [normalizedFloor,sub_zero,wall,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.comp_apply,div_eq_inv_mul,d]
  have hEnd {L : Ensemble} (hL : StrictlyOrdered L) (s : ℝ) : StrictAnti (endpoint L s) :=
    Fin.strictAnti_iff_succ_lt.mpr fun i =>
      (div_lt_div_iff_of_pos_right hd).mpr (by simpa [sub_zero] using hL i.val s)
  have hI (s : ℝ) (h : ∀ i < m+1, X i s ≤ Y i s) : endpoint X s ≤ endpoint Y s :=
    fun i => div_le_div_of_nonneg_right (sub_le_sub_right (h i.val i.isLt) 0) hd.le
  have hW (t : UnitTime) : wall X t ≤ wall Y t := by
    simp only [wall,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.comp_apply]
    exact mul_le_mul_of_nonneg_left (hDom.2 t) (inv_nonneg.mpr hd.le)
  have hPX := normalizedTopBridge_pos hab 0 m X hX
  have hPY := normalizedTopBridge_pos hab 0 m Y hY
  rw [hWall X] at hPX
  rw [hWall Y] at hPY
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_unitBridgeHeightCoupling
    (hEnd hOX a) (hEnd hOX b) (hEnd hOY a) (hEnd hOY b)
    (hI a (fun i hi => (hDom.1 i hi).1)) (hI b (fun i hi => (hDom.1 i hi).2))
    (wall X) (wall Y) hW hPX hPY
  have hN : Measurable N := (continuous_normalizeTopBlock a b 0 m).measurable
  have hS : Measurable S := (continuous_scaleBridgeFamily d).measurable
  have hInv : S ∘ N = id := by
    funext p i
    ext t
    simp only [Function.comp_apply,id_eq,S,scaleBridgeFamily,ContinuousMap.smul_apply,smul_eq_mul,
      N,normalizeTopBlock_apply,sub_zero]
    exact mul_div_cancel₀ _ hd.ne'
  have hL : avoidanceBlockMeasure 1 a b 0 m X F = π.toMeasure (Prod.fst ⁻¹' (S ⁻¹' F)) := by
    rw [← Measure.map_apply measurable_fst (hS hF),← Measure.fst,hπL,← hWall X,
      ← avoidanceBlockMeasure_map_normalizeTopBlock hab,← Measure.map_apply hS hF,
      Measure.map_map hS hN,hInv,Measure.map_id]
  have hR : avoidanceBlockMeasure 1 a b 0 m Y F = π.toMeasure (Prod.snd ⁻¹' (S ⁻¹' F)) := by
    rw [← Measure.map_apply measurable_snd (hS hF),← Measure.snd,hπR,← hWall Y,
      ← avoidanceBlockMeasure_map_normalizeTopBlock hab,← Measure.map_apply hS hF,
      Measure.map_map hS hN,hInv,Measure.map_id]
  rw [hL,hR]
  apply measure_mono_ae
  filter_upwards [hπ] with p hp hMem
  apply hIncreasing (p := S p.1) (q := S p.2) _ hMem
  intro i t
  simp only [S,scaleBridgeFamily,ContinuousMap.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hp i t) hd.le

/-- Integrate the pathwise comparison against the reference and target
Gibbs identities. -/
theorem gibbs_restricted_increasing_le_reference
    {μ ν : Measure Ensemble} [IsProbabilityMeasure μ]
    (hμ : HasBrownianGibbs 1 μ) (hν : HasBrownianGibbs 1 ν)
    {a b : ℝ} (hab : a < b) (m : ℕ) {E D : Set Ensemble}
    (hEM : MeasurableSet[exteriorSigma 0 m a b] E)
    (hDM : MeasurableSet[exteriorSigma 0 m a b] D)
    (hDP : (1:ℝ≥0∞)/2 ≤ ν D)
    (hDom : ∀ X ∈ E, ∀ Y ∈ D, TallBridgeExteriorLE a b m X Y)
    {F : Set (Block m)} (hF : MeasurableSet F)
    (hIncreasing : ∀ ⦃p q : Block m⦄, (∀ i t, p i t ≤ q i t) → p ∈ F → q ∈ F) :
    μ (E ∩ extractBlock a b 0 m ⁻¹' F) ≤ 2*ν (extractBlock a b 0 m ⁻¹' F) := by
  rw [((hμ.2.2 a b 0 m hab).2 F hF).2 E hEM]
  have hComp : ∀ᵐ X ∂μ.restrict E,
      avoidanceBlockMeasure 1 a b 0 m X F ≤ 2*ν (extractBlock a b 0 m ⁻¹' F) := by
    filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hEM),
      ae_restrict_of_ae hμ.2.1,ae_restrict_of_ae (hμ.2.2 a b 0 m hab).1] with X hX hXO hXP
    let c := avoidanceBlockMeasure 1 a b 0 m X F
    have hBound : ∀ᵐ Y ∂ν.restrict D, c ≤ avoidanceBlockMeasure 1 a b 0 m Y F := by
      filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hDM),
        ae_restrict_of_ae hν.2.1,ae_restrict_of_ae (hν.2.2 a b 0 m hab).1] with Y hY hYO hYP
      exact avoidanceBlockMeasure_increasing_compare hab m (hDom X hX Y hY) hXO hYO hXP hYP hF hIncreasing
    have hInt := lintegral_mono_ae hBound
    rw [lintegral_const,Measure.restrict_apply_univ,← ((hν.2.2 a b 0 m hab).2 F hF).2 D hDM] at hInt
    have h := ((mul_le_mul_right hDP c).trans hInt).trans (measure_mono inter_subset_right)
    calc
      c = (c*((1:ℝ≥0∞)/2))*2 := by
        rw [mul_assoc,one_div,ENNReal.inv_mul_cancel (by norm_num) (by simp),mul_one]
      _ ≤ _ := by rw [mul_comm (2:ℝ≥0∞)]; exact mul_le_mul_left h _
  refine (lintegral_mono_ae hComp).trans ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

end
end AggarwalHuang

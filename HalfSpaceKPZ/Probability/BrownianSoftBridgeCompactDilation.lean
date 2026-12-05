module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeDiffusiveDilation
public import HalfSpaceKPZ.Probability.BrownianSoftNearestLower

/-! # Exact diffusion scaling of compact soft Gibbs resampling -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

theorem sq_mul_le_sq_mul_nnreal (u : ℝ≥0) {x y : ℝ≥0} (h : x ≤ y) : u^2*x ≤ u^2*y := by
  exact_mod_cast (mul_le_mul_of_nonneg_left (show (x:ℝ) ≤ y from h) (sq_nonneg (u:ℝ)))

/-- The Brownian change of scale on the compact free bridge path. -/
@[expose] def diffusiveAffineBridgeWindow (u c T : ℝ≥0) (d e : ℝ) (f : C(Iic (u^2*T),ℝ)) : C(Iic T,ℝ) :=
  ⟨fun y ↦ (c:ℝ)⁻¹*f ⟨u^2*y.val,sq_mul_le_sq_mul_nnreal u y.property⟩+d+e*(y.val:ℝ),by
    apply Continuous.add
    · apply Continuous.add ?_ continuous_const
      exact (f.continuous.comp ((continuous_const.mul continuous_subtypeVal).subtype_mk _)).const_mul _
    · exact (NNReal.continuous_coe.comp continuous_subtypeVal).const_mul _⟩

theorem measurable_diffusiveAffineBridgeWindow (u c T : ℝ≥0) (d e : ℝ) :
    Measurable (diffusiveAffineBridgeWindow u c T d e) := ContinuousMap.measurable_iff_eval.mpr fun y ↦
  (((ContinuousMap.measurable_eval
    (⟨u^2*y.val,sq_mul_le_sq_mul_nnreal u y.property⟩ : Iic (u^2*T))).const_mul _).add_const _).add_const _

@[expose] def diffusiveAffineBridgeWindowFamily (n : ℕ) (u c T : ℝ≥0) (d e : ℝ)
    (f : Fin n → C(Iic (u^2*T),ℝ)) : Fin n → C(Iic T,ℝ) := fun i ↦ diffusiveAffineBridgeWindow u c T d e (f i)

theorem measurable_diffusiveAffineBridgeWindowFamily (n : ℕ) (u c T : ℝ≥0) (d e : ℝ) :
    Measurable (diffusiveAffineBridgeWindowFamily n u c T d e) := Measurable.of_eval fun i ↦
  (measurable_diffusiveAffineBridgeWindow u c T d e).comp (measurable_pi_apply i)

private def appendDummyBridge (m : ℕ) (p : BrownianBridgeEndpointPair (m+1)) :
    BrownianBridgeEndpointPair ((m+1)+1) := (Fin.append p.1 fun _ ↦ 0,Fin.append p.2 fun _ ↦ 0)

private theorem measurable_appendDummyBridge (m : ℕ) : Measurable (appendDummyBridge m) := by
  unfold appendDummyBridge
  refine (Measurable.of_eval fun i ↦ ?_).prodMk (Measurable.of_eval fun i ↦ ?_)
  · refine Fin.addCases ?_ ?_ i
    · exact fun j ↦ by simpa only [Fin.append_left,Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
    · exact fun j ↦ by simpa only [Fin.append_right] using (measurable_const : Measurable (fun _ : BrownianBridgeEndpointPair (m+1) ↦ (0:ℝ)))
  · refine Fin.addCases ?_ ?_ i
    · exact fun j ↦ by simpa only [Fin.append_left,Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
    · exact fun j ↦ by simpa only [Fin.append_right] using (measurable_const : Measurable (fun _ : BrownianBridgeEndpointPair (m+1) ↦ (0:ℝ)))

private theorem brownianSoftNearestLowerCompactKernel_apply_topBlock (m : ℕ) (σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (p : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)) :
    brownianSoftNearestLowerCompactKernel m σ hT H p =
      (brownianSoftBridgeTopBlockKernel (m := m) (l := 0) T H σ
        (appendDummyBridge m p.1).1 (appendDummyBridge m p.1).2
        (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2))).map (brownianBridgeWindowRestrict T) := by
  have h := brownianSoftTopBlockCompactKernel_eq_nearestLower m 0 σ hT H
    (appendDummyBridge m) (measurable_appendDummyBridge m) (p.1,fun _ : Fin 1 ↦ p.2)
  simp only [appendDummyBridge,Fin.append_left] at h
  rw [← h,brownianSoftTopBlockCompactKernel_apply,brownianSoftTopBlockStateKernel_apply]

private theorem brownianSoftBridgeTopBlockKernel_congr {m : ℕ} (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    {a b a' b' : Fin ((m+1)+1) → ℝ} (ha : ∀ i : Fin (m+1), a (Fin.castAdd 1 i) = a' (Fin.castAdd 1 i))
    (hb : ∀ i : Fin (m+1), b (Fin.castAdd 1 i) = b' (Fin.castAdd 1 i))
    {f g : BrownianBridgeFamily 1} (h : EqOn (f 0) (g 0) (Iic T)) :
    brownianSoftBridgeTopBlockKernel (m := m) (l := 0) T H σ a b f =
      brownianSoftBridgeTopBlockKernel (m := m) (l := 0) T H σ a' b' g := by
  have hW (z : BrownianBridgeFamily (m+1)) : brownianSoftBridgeTopBlockWeight T H (f,z) =
      brownianSoftBridgeTopBlockWeight T H (g,z) := by
    unfold brownianSoftBridgeTopBlockWeight brownianSoftBridgeInteraction bridgeSoftWeight
    congr 4
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hyt : y.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 hy.2
    change H (f 0 y.toNNReal-z (Fin.last m) y.toNNReal) = H (g 0 y.toNNReal-z (Fin.last m) y.toNNReal)
    rw [h hyt]
  unfold brownianSoftBridgeTopBlockKernel
  rw [normalizedWeightedSectionKernel_apply _ (measurable_brownianSoftBridgeTopBlockWeight _ _),
    normalizedWeightedSectionKernel_apply _ (measurable_brownianSoftBridgeTopBlockWeight _ _)]
  simp only [ha,hb,weightedSectionMass,hW]

/-- The compact nearest-lower bridge kernel under the simultaneous height,
clock, endpoint and barrier transformation. -/
theorem map_diffusiveAffineBridgeWindowFamily_brownianSoftNearestLowerCompactKernel {m : ℕ}
    {T u c : ℝ≥0} {κ : ℝ} (hu : 0 < u) (hc : 0 < c) (hT : 0 < T) (hClock : (u:ℝ)^2 = κ*(c:ℝ)^2)
    (d e : ℝ) (p : BrownianBridgeEndpointPair (m+1) × C(Iic (u^2*T),ℝ)) :
    (brownianSoftNearestLowerCompactKernel m 1 (mul_pos (pow_pos hu _) hT) exponentialBridgeHamiltonian p).map
      (diffusiveAffineBridgeWindowFamily (m+1) u c T d e) =
      brownianSoftNearestLowerCompactKernel m ((u:ℝ)/(c:ℝ)) hT (scaledPrefactorExponentialBridgeHamiltonian κ c)
        ((fun i ↦ p.1.1 i/(c:ℝ)+d,fun i ↦ p.1.2 i/(c:ℝ)+d+e*(T:ℝ)),
          diffusiveAffineBridgeWindow u c T d e p.2) := by
  let R₀ := brownianBridgeWindowRestrict (ι := Fin (m+1)) (u^2*T)
  let R := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let A := diffusiveAffineBridgeWindowFamily (m+1) u c T d e
  let A' := diffusiveAffineBridgeFamily (m+1) u c d e
  let a := (appendDummyBridge m p.1).1
  let b := (appendDummyBridge m p.1).2
  let w := brownianBridgeWindowExtend (u^2*T) (fun _ : Fin 1 ↦ p.2)
  let μ := brownianSoftBridgeTopBlockKernel (m := m) (l := 0) (u^2*T) exponentialBridgeHamiltonian 1 a b w
  have hComm : A ∘ R₀ = R ∘ A' := by
    funext z i
    apply ContinuousMap.ext
    intro y
    rfl
  rw [brownianSoftNearestLowerCompactKernel_apply_topBlock, brownianSoftNearestLowerCompactKernel_apply_topBlock]
  change ((μ.map R₀).map A) = _
  rw [Measure.map_map (measurable_diffusiveAffineBridgeWindowFamily ..) (measurable_brownianBridgeWindowRestrict _),hComm,
    ← Measure.map_map (measurable_brownianBridgeWindowRestrict _) (measurable_diffusiveAffineBridgeFamily ..)]
  unfold μ
  rw [map_diffusiveAffineBridgeFamily_brownianSoftBridgeTopBlockKernel hu hc hT hClock]
  congr 1
  apply brownianSoftBridgeTopBlockKernel_congr
  · intro i
    simp only [a,appendDummyBridge,Fin.append_left]
  · intro i
    simp only [b,appendDummyBridge,Fin.append_left]
  · intro y hy
    have hy' : y ≤ T := hy
    have hs : u^2*y ≤ u^2*T := sq_mul_le_sq_mul_nnreal u hy'
    change (c:ℝ)⁻¹*p.2 ⟨min (u^2*y) (u^2*T),min_le_right _ _⟩+d+e*(y:ℝ) =
      diffusiveAffineBridgeWindow u c T d e p.2 ⟨min y T,min_le_right _ _⟩
    simp only [min_eq_left hs,min_eq_left hy',diffusiveAffineBridgeWindow,ContinuousMap.coe_mk]

end HalfSpaceKPZ

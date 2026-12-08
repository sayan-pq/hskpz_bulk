import SixVertexJams.GeometricLPPContourParameters
import SixVertexJams.GeometricLPPMeshLaws
import SixVertexJams.GeometricPNGBandTail
import SixVertexJams.OrthantTightness

/-!
# From geometric bulk particle gaps to the joint Airy law
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory LineEnsemble Probe
open scoped ENNReal Topology BigOperators

noncomputable section

private theorem exists_bulkLimit_contours {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (T : Finset ℝ) :
    ∃ B c δ : ℝ, q < B ∧ B < 1 ∧ 0 < c ∧ 0 < δ ∧ δ ≤ c ∧
      (∀ t : T, t.val < c ∧ -t.val < c) ∧
      (∀ t : T, 0 < (pngCubicConstant q)⁻¹*q*c/(1+2*pngAngularRate B) -
        |t.val/pngQuadraticConstant q| * pngAngularRate B) ∧
      (∀ t : T, δ ≤ c-t.val) ∧ (∀ t : T, δ ≤ c+t.val) ∧
      (∀ t s : T, t.val < s.val → 2*δ ≤ s.val-t.val) := by
  classical
  let B := (q+1)/2
  have hB : q < B ∧ B < 1 := by dsimp only [B]; constructor <;> linarith
  have hBr : 0 ≤ pngAngularRate B := by
    have : 0 < B := hq.trans hB.1
    unfold pngAngularRate
    positivity
  let K := (pngCubicConstant q)⁻¹*q/(1+2*pngAngularRate B)
  have hK : 0 < K := by
    unfold K
    exact div_pos (mul_pos (inv_pos.mpr (pngCubicConstant_pos hq h₁)) hq) (by positivity)
  let w (z : T × T) := if z.1.val < z.2.val then (z.2.val-z.1.val)/2 else 1
  let F := insert (1 : ℝ) (Finset.univ.image w)
  have hF : F.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let δ := F.inf' hF id
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff _).mpr
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · norm_num
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    unfold w
    split_ifs with h₀
    · exact half_pos (sub_pos.mpr h₀)
    · norm_num
  let D (t : T) := |t.val/pngQuadraticConstant q| * pngAngularRate B
  let c := δ+1+∑ t : T, (|t.val|+D t/K)
  have hSum : 0 ≤ ∑ t : T, (|t.val|+D t/K) := by
    apply Finset.sum_nonneg
    intro t _
    exact add_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg (abs_nonneg _) hBr) hK.le)
  have hc : δ < c := by dsimp only [c]; linarith
  have hEach (t : T) : δ+|t.val|+D t/K < c := by
    have ht := Finset.single_le_sum (f := fun t : T => |t.val|+D t/K)
      (fun u _ => add_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg (abs_nonneg _) hBr) hK.le))
      (Finset.mem_univ t)
    dsimp only [c]
    linarith
  refine ⟨B,c,δ,hB.1,hB.2,hδ.trans hc,hδ,hc.le,?_,?_,?_,?_,?_⟩
  · intro t
    have h := hEach t
    have hd : 0 ≤ D t/K := div_nonneg (mul_nonneg (abs_nonneg _) hBr) hK.le
    exact ⟨by linarith only [h,hd,hδ,le_abs_self t.val],
      by linarith only [h,hd,hδ,neg_le_abs t.val]⟩
  · intro t
    have hd : D t/K < c := by linarith only [hEach t,hδ,abs_nonneg t.val]
    have he := (div_lt_iff₀ hK).mp hd
    change 0 < (pngCubicConstant q)⁻¹*q*c/(1+2*pngAngularRate B) - D t
    rw [show (pngCubicConstant q)⁻¹*q*c/(1+2*pngAngularRate B) = c*K by unfold K; ring]
    exact sub_pos.mpr he
  · intro t
    have hd : 0 ≤ D t/K := div_nonneg (mul_nonneg (abs_nonneg _) hBr) hK.le
    linarith only [hEach t, hd, le_abs_self t.val]
  · intro t
    have hd : 0 ≤ D t/K := div_nonneg (mul_nonneg (abs_nonneg _) hBr) hK.le
    linarith only [hEach t, hd, neg_le_abs t.val]
  · intro t s h
    have hh : w (t,s) ∈ F := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(t,s),Finset.mem_univ _,rfl⟩)
    have hl : δ ≤ w (t,s) := Finset.inf'_le id hh
    simp only [w, h, if_true] at hl
    linarith

def curvedBulkObservationLaw {q : ℝ} (h₁ : q < 1) (T : Finset ℝ)
    {n : ℕ} (a : T → AxisEntrance n n) : ProbabilityMeasure (T → ℝ) :=
  let d := diagonalBulkParameter q
  haveI := isProbabilityMeasure_geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter_lt_one h₁)
  ⟨(geometricBulkLaw (n+1) (n+1) d).map (fun w t =>
    ((exitBulkHeight w (a t) : ℝ) - pngCurvedCenter q (geometricEdgeEpsilon q n) t.val
      (exitBulkWidth (a t)) (exitBulkRows (a t))) * geometricEdgeEpsilon q n),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

def topObservationLaw (A : ProbabilityMeasure Ensemble) (T : Finset ℝ) :
    ProbabilityMeasure (T → ℝ) :=
  A.map (continuous_pi fun t : T =>
    (continuous_eval_const t.val).comp (continuous_apply (0 : ℕ))).measurable.aemeasurable

/-- The finite Fredholm band differs from the exact last-passage event by
at most the sum of the one-point particle intensity beyond the band. -/
def BulkGapBandComparison (q : ℝ) (h₁ : q < 1) : Prop :=
  ∀ (T : Finset ℝ) (sizes : ℕ → ℕ) (a : ∀ n, T → AxisEntrance (sizes n) (sizes n))
    (β : T → ℝ) {c d : ℝ}, 0 < c → 0 < d → Tendsto sizes atTop atTop →
    (∀ t : T, Tendsto (fun n => exitTime q (sizes n) (a n t)) atTop (𝓝 t.val)) →
    ∀ᶠ n in atTop,
      let ε := geometricEdgeEpsilon q (sizes n)
      let p (t : T) := exitBulkWidth (a n t)
      let l (t : T) := exitBulkRows (a n t)
      |((curvedBulkObservationLaw h₁ T (a n) : Measure (T → ℝ)) (Iic β)).toReal -
        (1 - pngBandMatrix T q ε c d p l β (sizes n)).det| ≤
        ∑ t : T, ∑' k : ℕ,
          let x := pngBandHeight (β t) ε (pngCurvedCenter q ε t.val (p t) (l t)) (sizes n+1+k)
          |pngIntegerKernel q (p t) (l t) x (p t) (l t) x (ε*c) (ε*d)|

theorem tendsto_curvedBulkObservationLaw_of_bandComparison
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    (T : Finset ℝ) (sizes : ℕ → ℕ) (a : ∀ n, T → AxisEntrance (sizes n) (sizes n))
    (hSize : Tendsto sizes atTop atTop)
    (hTime : ∀ t : T, Tendsto (fun n => exitTime q (sizes n) (a n t)) atTop (𝓝 t.val)) :
    Tendsto (fun n => curvedBulkObservationLaw h₁ T (a n)) atTop (𝓝 (topObservationLaw A T)) := by
  classical
  apply tendsto_probabilityMeasure_of_jointCDF
  intro β
  obtain ⟨B,c,δ,hB,hB₁,hc,hδ,hδc,hEdge,hCut,hcr,hdr,hSep⟩ :=
    exists_bulkLimit_contours hq h₁ T
  let ε (n : ℕ) := geometricEdgeEpsilon q (sizes n)
  let p (n : ℕ) (t : T) := exitBulkWidth (a n t)
  let l (n : ℕ) (t : T) := exitBulkRows (a n t)
  have hε (n : ℕ) : 0 < ε n := geometricEdgeEpsilon_pos hq h₁ _
  have he := (tendsto_geometricEdgeEpsilon hq h₁).comp hSize
  have hCap := (tendsto_size_mul_geometricEdgeEpsilon hq h₁).comp hSize
  have hm (t : T) := tendsto_geometricExitEndpointMid_indexed hq h₁ sizes hSize
    (fun n => a n t) (hTime t)
  have hu (t : T) := tendsto_geometricExitEndpointTime_indexed hq h₁ sizes hSize
    (fun n => a n t) (hTime t)
  have hOrder (t s : T) := eventually_exitBulkEndpoint_order_indexed hq h₁ T sizes a hu t s
  have hSp (t s : T) (h : t.val < s.val) :
      ∀ᶠ n in atTop, p n t ≤ p n s ∧ l n s ≤ l n t :=
    (hOrder t s).mono fun n hn => exitBulkEndpoint_spaceLike (a n t) (a n s) (hn.mpr h)
  have hD := tendsto_pngBandMatrix_jointCDF hA T β Subtype.val hq hB hB₁ hc hc hδ
    ε hε he hCap p l hm hu hOrder hSp hEdge hCut hCut hcr hdr hSep
  have hTail (t : T) := (tendsto_pngBandDiagonalTail_zero hq hB hB₁ hc hc hδ hδc hδc
    (β := β t) ε hε he hCap (fun n => p n t) (fun n => l n t) (hm t) (hu t) (hCut t) (hCut t)).2
  have hSum := tendsto_finset_sum Finset.univ (fun t _ => hTail t)
  simp only [Finset.sum_const_zero] at hSum
  have hE : Tendsto (fun n => ((curvedBulkObservationLaw h₁ T (a n) : Measure (T → ℝ))
      (Iic β)).toReal - (1 - pngBandMatrix T q (ε n) c c (p n) (l n) β (sizes n)).det)
      atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hGap T sizes a β hc hc hSize hTime) hSum
  have h := hE.add hD
  rw [zero_add] at h
  simp only [sub_add_cancel] at h
  convert h using 2
  congr 1
  change ((A : Measure Ensemble).map _ _) = _
  rw [Measure.map_apply (continuous_pi fun t : T =>
    (continuous_eval_const t.val).comp (continuous_apply (0 : ℕ))).measurable measurableSet_Iic]
  rfl

private theorem centeredExitBulk_eq_curved_add {q : ℝ} {n : ℕ}
    (hq : 0 < q) (h₁ : q < 1)
    (w : Fin (n+1) → Fin (n+1) → ℕ) (a : AxisEntrance n n) (t : ℝ) :
    centeredExitBulk q w a =
      ((exitBulkHeight w a : ℝ) - pngCurvedCenter q (geometricEdgeEpsilon q n) t
        (exitBulkWidth a) (exitBulkRows a)) * geometricEdgeEpsilon q n +
      geometricBoundaryMean q * geometricEdgeEpsilon q n - t^2 := by
  have hp := geometricEdgeEpsilon_pos hq h₁ n
  unfold centeredExitBulk pngCurvedCenter
  rw [exitBulkEndpointMid]
  have hμ : pngHeightConstant q = 2 * geometricBoundaryMean q := by
    unfold pngHeightConstant geometricBoundaryMean
    ring
  rw [hμ, sub_sub_eq_add_sub, sub_mul, add_mul, div_mul_cancel₀ _ hp.ne', div_eq_mul_inv]
  change _ * geometricEdgeEpsilon q n = _
  ring

theorem tendsto_geometricBulkObservationLaw_finset_of_bandComparison
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    (T : Finset ℝ) (sizes : ℕ → ℕ) (a : ∀ n, T → AxisEntrance (sizes n) (sizes n))
    (hSize : Tendsto sizes atTop atTop)
    (hTime : ∀ t : T, Tendsto (fun n => exitTime q (sizes n) (a n t)) atTop (𝓝 t.val)) :
    Tendsto (fun n => geometricBulkObservationLaw q h₁ (a n)) atTop
      (𝓝 (limitingBulkObservationLaw A Subtype.val)) := by
  have hC := tendsto_curvedBulkObservationLaw_of_bandComparison hA hq h₁ hGap T sizes a hSize hTime
  let e (n : ℕ) := geometricBoundaryMean q * geometricEdgeEpsilon q (sizes n)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_geometricEdgeEpsilon hq h₁).comp hSize).const_mul _
  let f (z : ℝ × (T → ℝ)) (t : T) := z.2 t + z.1 - t.val^2
  have hf : Continuous f := by
    apply continuous_pi
    intro t
    unfold f
    fun_prop
  have hPair := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_pointLaw.continuousAt.tendsto.comp he).prodMk_nhds hC)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hf
  have hprod (x : ℝ) (M : ProbabilityMeasure (T → ℝ)) :
      (((pointLaw x).prod M).map hf.measurable.aemeasurable : Measure (T → ℝ)) =
        (M : Measure (T → ℝ)).map (fun z => f (x,z)) := by
    change ((Measure.dirac x).prod (M : Measure (T → ℝ))).map f = _
    rw [Measure.dirac_prod, Measure.map_map hf.measurable measurable_prodMk_left]
    rfl
  have hLimit : (pointLaw 0 |>.prod (topObservationLaw A T)).map hf.measurable.aemeasurable =
      limitingBulkObservationLaw A Subtype.val := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hprod]
    unfold topObservationLaw limitingBulkObservationLaw
    change ((A : Measure Ensemble).map _).map _ = _
    rw [Measure.map_map (show Measurable (fun z => f (0,z)) from
      hf.measurable.comp measurable_prodMk_left)
      (continuous_pi fun t : T =>
        (continuous_eval_const t.val).comp (continuous_apply (0 : ℕ))).measurable]
    congr 1
    funext L t
    change L 0 t.val + 0 - t.val^2 = L 0 t.val - t.val^2
    rw [add_zero]
  have hNow (n : ℕ) : ((pointLaw (e n)).prod (curvedBulkObservationLaw h₁ T (a n))).map
      hf.measurable.aemeasurable = geometricBulkObservationLaw q h₁ (a n) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hprod]
    unfold curvedBulkObservationLaw geometricBulkObservationLaw
    change (Measure.map _ _).map _ = _
    rw [Measure.map_map (show Measurable (fun z => f (e n,z)) from
      hf.measurable.comp measurable_prodMk_left) (measurable_of_countable _)]
    congr 1
    funext w t
    exact (centeredExitBulk_eq_curved_add hq h₁ w (a n t) t.val).symm
  change Tendsto (fun n => (((pointLaw (e n)).prod (curvedBulkObservationLaw h₁ T (a n))).map
    hf.measurable.aemeasurable)) atTop
      (𝓝 (((pointLaw 0).prod (topObservationLaw A T)).map hf.measurable.aemeasurable)) at h
  rw [hLimit] at h
  exact h.congr hNow

/-- Repeated observation times are allowed whenever they sample the same
bulk height. The two boundary copies of the origin both sample the
untrimmed square, so they satisfy this requirement. -/
theorem tendsto_geometricBulkObservationLaw_of_bandComparison {ι : Type*} [Fintype ι]
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    (sizes : ℕ → ℕ) (a : ∀ n, ι → AxisEntrance (sizes n) (sizes n)) (τ : ι → ℝ)
    (hSize : Tendsto sizes atTop atTop)
    (hTime : ∀ i, Tendsto (fun n => exitTime q (sizes n) (a n i)) atTop (𝓝 (τ i)))
    (hDup : ∀ᶠ n in atTop, ∀ i j, τ i = τ j → ∀ w, centeredExitBulk q w (a n i) =
      centeredExitBulk q w (a n j)) :
    Tendsto (fun n => geometricBulkObservationLaw q h₁ (a n)) atTop
      (𝓝 (limitingBulkObservationLaw A τ)) := by
  classical
  let T := Finset.univ.image τ
  let c (i : ι) : T := ⟨τ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hC : Function.Surjective c := by
    intro t
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp t.property
    exact ⟨i,Subtype.ext hi⟩
  obtain ⟨d,hd⟩ := hC.hasRightInverse
  let b (n : ℕ) (t : T) := a n (d t)
  have hB (t : T) : Tendsto (fun n => exitTime q (sizes n) (b n t)) atTop (𝓝 t.val) := by
    rw [← show τ (d t) = t.val from congrArg Subtype.val (hd t)]
    exact hTime (d t)
  have h := tendsto_geometricBulkObservationLaw_finset_of_bandComparison hA hq h₁ hGap T sizes b hSize hB
  let f (x : T → ℝ) (i : ι) := x (c i)
  have hf : Continuous f := continuous_pi fun _ => continuous_apply _
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf
  have hLim : (limitingBulkObservationLaw A (Subtype.val : T → ℝ)).map hf.measurable.aemeasurable =
      limitingBulkObservationLaw A τ := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold limitingBulkObservationLaw
    change ((A : Measure Ensemble).map _).map f = _
    have ht : Continuous (fun L : Ensemble => fun t : T => L 0 t.val - t.val^2) :=
      continuous_pi fun t => ((continuous_eval_const t.val).comp
        (continuous_apply (0 : ℕ))).sub continuous_const
    rw [Measure.map_map hf.measurable ht.measurable]
    rfl
  rw [hLim] at hh
  apply hh.congr'
  filter_upwards [hDup] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  unfold geometricBulkObservationLaw
  change (Measure.map _ _).map f = _
  rw [Measure.map_map hf.measurable (measurable_of_countable _)]
  congr 1
  funext w i
  exact hn (d (c i)) i (congrArg Subtype.val (hd (c i))) w

end

end SixVertexJams.GeometricLPP

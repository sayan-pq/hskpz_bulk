import AggarwalHuang.StieltjesBoundaryCoordinates

/-!
# Vertical Stieltjes coordinates above the real axis
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def shiftedStieltjesHeightIntegral (μ : Measure ℝ) (τ E η v : ℝ) : ℝ :=
  stieltjesHeightIntegral μ E v+η/(τ*v)

theorem stieltjesHeightIntegral_pos
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (E : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < stieltjesHeightIntegral μ E v := by
  let f (x : ℝ) := (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹
  have hP (x : ℝ) : 0 < f x := by
    simp only [f,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
    exact inv_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hv 2))
  have hSupp : Function.support f = univ :=
    Set.eq_univ_of_forall fun x => (hP x).ne'
  exact (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (hP x).le)
    (integrable_stieltjesHeightKernel μ E hv)).mpr (by rw [hSupp]; exact Measure.measure_univ_pos.mpr hμ)

theorem strictAntiOn_shiftedStieltjesHeightIntegral
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η)
    (E : ℝ) : StrictAntiOn (shiftedStieltjesHeightIntegral μ τ E η) (Ioi 0) := by
  intro u hu v hv huv
  unfold shiftedStieltjesHeightIntegral
  exact add_lt_add_of_lt_of_le
    ((strictAntiOn_stieltjesHeightIntegral μ hμ E) hu hv huv)
    (div_le_div_of_nonneg_left hη (mul_pos hτ hu) (mul_le_mul_of_nonneg_left huv.le hτ.le))

theorem continuousAt_shiftedStieltjesHeightIntegral
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ) (E η v : ℝ) (hv : 0 < v) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => shiftedStieltjesHeightIntegral μ τ q.1 q.2.1 q.2.2) (E,η,v) := by
  have hInner : ContinuousAt (fun q : ℝ × ℝ × ℝ => (q.1,q.2.2)) (E,η,v) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hC : ContinuousAt (fun q : ℝ × ℝ × ℝ => stieltjesHeightIntegral μ q.1 q.2.2) (E,η,v) := by
    have h := ContinuousAt.comp_of_eq (f := fun q : ℝ × ℝ × ℝ => (q.1,q.2.2))
      (continuousAt_stieltjesHeightIntegral μ E v hv) hInner rfl
    simpa only [Function.comp_def] using h
  exact hC.add (((continuous_fst.comp continuous_snd).continuousAt).div
    (continuous_const.mul (continuous_snd.comp continuous_snd)).continuousAt (mul_ne_zero hτ.ne' hv.ne'))

theorem exists_shiftedStieltjesHeight_eq_in_Ioo
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 < τ) (E η : ℝ)
    {u v c : ℝ} (hu : 0 < u) (huv : u < v)
    (hU : c < shiftedStieltjesHeightIntegral μ τ E η u)
    (hV : shiftedStieltjesHeightIntegral μ τ E η v < c) :
    ∃ y ∈ Ioo u v, shiftedStieltjesHeightIntegral μ τ E η y = c := by
  have hC : ContinuousOn (shiftedStieltjesHeightIntegral μ τ E η) (Icc u v) := by
    intro y hy
    have hPair : ContinuousAt (fun t : ℝ => (E,η,t)) y :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
    have h := ContinuousAt.comp_of_eq (f := fun t : ℝ => (E,η,t))
      (continuousAt_shiftedStieltjesHeightIntegral μ hτ E η y (hu.trans_le hy.1)) hPair rfl
    exact h.continuousWithinAt
  obtain ⟨y,hy,hEq⟩ := intermediate_value_Icc' huv.le hC ⟨hV.le,hU.le⟩
  refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,hEq⟩
  · intro h
    subst y
    exact hU.ne hEq.symm
  · intro h
    subst y
    exact hV.ne hEq

theorem exists_shiftedStieltjesHeight_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ v > η, shiftedStieltjesHeightIntegral μ τ E η v = τ⁻¹ := by
  let M := μ.real univ
  let V := 1+η+τ*M
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hv₁ : 1 ≤ V := by dsimp only [V]; linarith only [hη,mul_nonneg hτ.le hM]
  have hv : 0 < V := zero_lt_one.trans_le hv₁
  have hηV : η < V := by dsimp only [V]; linarith only [mul_nonneg hτ.le hM]
  have hLower : τ⁻¹ < shiftedStieltjesHeightIntegral μ τ E η η := by
    unfold shiftedStieltjesHeightIntegral
    have he : η/(τ*η) = τ⁻¹ := by field_simp [hη.ne',hτ.ne']
    rw [he]
    linarith only [stieltjesHeightIntegral_pos μ hμ E hη]
  have hUpper : shiftedStieltjesHeightIntegral μ τ E η V < τ⁻¹ := by
    unfold shiftedStieltjesHeightIntegral
    refine (add_le_add_left (stieltjesHeightIntegral_le μ E hv) _).trans_lt ?_
    have hV2 : V ≤ V^2 := by rw [pow_two]; exact le_mul_of_one_le_right hv.le hv₁
    refine (add_le_add_left (div_le_div_of_nonneg_left hM hv hV2) _).trans_lt ?_
    change M/V+η/(τ*V) < τ⁻¹
    have he : M/V+η/(τ*V) = (τ*M+η)/(τ*V) := by field_simp [hv.ne',hτ.ne']
    rw [he]
    apply (div_lt_iff₀ (mul_pos hτ hv)).mpr
    rw [← mul_assoc,inv_mul_cancel₀ hτ.ne',one_mul]
    dsimp only [V]
    linarith only
  obtain ⟨v,hv,hEq⟩ := exists_shiftedStieltjesHeight_eq_in_Ioo μ hτ E η hη hηV hLower hUpper
  exact ⟨v,hv.1,hEq⟩

def stieltjesInteriorHeight (μ : Measure ℝ) (τ E η : ℝ) : ℝ := by
  classical
  exact if h : ∃ v > η, shiftedStieltjesHeightIntegral μ τ E η v = τ⁻¹ then Classical.choose h else 0

theorem stieltjesInteriorHeight_spec
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    η < stieltjesInteriorHeight μ τ E η ∧
      shiftedStieltjesHeightIntegral μ τ E η (stieltjesInteriorHeight μ τ E η) = τ⁻¹ := by
  have h := exists_shiftedStieltjesHeight_eq μ hμ hτ E hη
  unfold stieltjesInteriorHeight
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem continuousAt_stieltjesInteriorHeight
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ContinuousAt (fun q : ℝ × ℝ => stieltjesInteriorHeight μ τ q.1 q.2) (E,η) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨hV,hEq⟩ := stieltjesInteriorHeight_spec μ hμ hτ E hη
  let v := stieltjesInteriorHeight μ τ E η
  let a := v-min (ε/2) ((v-η)/2)
  let b := v+min (ε/2) ((v-η)/2)
  have ha : η < a := by dsimp only [a]; linarith only [min_le_right (ε/2) ((v-η)/2),hV]
  have hab : a < v ∧ v < b := by
    have hMin : 0 < min (ε/2) ((v-η)/2) := lt_min (half_pos hε) (half_pos (sub_pos.mpr hV))
    exact ⟨sub_lt_self _ hMin,lt_add_of_pos_right _ hMin⟩
  have hC (u : ℝ) (hu : 0 < u) : ContinuousAt (fun q : ℝ × ℝ =>
      shiftedStieltjesHeightIntegral μ τ q.1 q.2 u) (E,η) := by
    have hIn : ContinuousAt (fun q : ℝ × ℝ => (q.1,q.2,u)) (E,η) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
    exact ContinuousAt.comp_of_eq (f := fun q : ℝ × ℝ => (q.1,q.2,u))
      (continuousAt_shiftedStieltjesHeightIntegral μ hτ E η u hu) hIn rfl
  have hLower : τ⁻¹ < shiftedStieltjesHeightIntegral μ τ E η a := by
    rw [← hEq]
    exact (strictAntiOn_shiftedStieltjesHeightIntegral μ hμ hτ hη.le E)
      (hη.trans ha) (hη.trans hV) hab.1
  have hUpper : shiftedStieltjesHeightIntegral μ τ E η b < τ⁻¹ := by
    rw [← hEq]
    exact (strictAntiOn_shiftedStieltjesHeightIntegral μ hμ hτ hη.le E)
      (hη.trans hV) (hη.trans (hV.trans hab.2)) hab.2
  have hL : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,η), τ⁻¹ < shiftedStieltjesHeightIntegral μ τ q.1 q.2 a :=
    (hC a (hη.trans ha)).eventually (Ioi_mem_nhds hLower)
  have hU : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,η), shiftedStieltjesHeightIntegral μ τ q.1 q.2 b < τ⁻¹ :=
    (hC b (hη.trans (hV.trans hab.2))).eventually (Iio_mem_nhds hUpper)
  have hPos : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,η), 0 < q.2 := continuous_snd.continuousAt.eventually (Ioi_mem_nhds hη)
  have hNear : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,η), q.2 < a := continuous_snd.continuousAt.eventually (Iio_mem_nhds ha)
  filter_upwards [hL,hU,hPos,hNear] with q hqL hqU hqPos hqNear
  obtain ⟨v',hv',he⟩ :=
    exists_shiftedStieltjesHeight_eq_in_Ioo μ hτ q.1 q.2 (hqPos.trans hqNear)
      (hab.1.trans hab.2) hqL hqU
  obtain ⟨hSpec,hRoot⟩ := stieltjesInteriorHeight_spec μ hμ hτ q.1 hqPos
  have hSame : stieltjesInteriorHeight μ τ q.1 q.2 = v' :=
    (strictAntiOn_shiftedStieltjesHeightIntegral μ hμ hτ hqPos.le q.1).injOn
      (hqPos.trans hSpec) (hqPos.trans (hqNear.trans hv'.1)) (hRoot.trans he.symm)
  change dist (stieltjesInteriorHeight μ τ q.1 q.2) v < ε
  rw [hSame,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hv'.1,min_le_left (ε/2) ((v-η)/2),hε],
    by linarith only [hv'.2,min_le_left (ε/2) ((v-η)/2),hε]⟩

end

end AggarwalHuang

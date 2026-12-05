module

public import HalfSpaceKPZ.Polymer.KPZRankedFirstHit
public import HalfSpaceKPZ.Polymer.KPZScaledNextRankEntrance
import HalfSpaceKPZ.Polymer.BrownianBridgeCompactTwoWallDipBound

/-! # Compact lower envelopes for the next curve of a scaled KPZ ensemble -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Paths := ℕ → C(ℝ,ℝ)

private theorem measure_bottomRank_intervalDip_le_of_prefix (μ : ProbabilityMeasure Paths) (m k : ℕ)
    {a b l r q U K₀ : ℝ} (hab : a < b) (hal : a ≤ l) (hrb : r ≤ b) (c : ℝ≥0) (ε : ℝ≥0∞)
    (hRes : let T := (b-a).toNNReal
      let hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
      let P := oySpatialTopBlockPrefixExterior (m+1) k a T
      let I := oySpatialTopBlockWindow (m+1) a T
      μ.toMeasure.map (fun f ↦ (P f,I f)) =
        (μ.toMeasure.map P).compProd (kpzScaledSoftPrefixKernel (m+1) k a hT c))
    (hBound : let T := (b-a).toNNReal
      let hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
      ∀ p ∈ kpzBottomRankExteriorAbove m k a T q U,
        kpzScaledBottomRankSoftKernel m k a hT c p {f | ∃ s : Iic T, f s < K₀} ≤ ε)
    {A : Set (KPZScaledBottomRankExterior m k a (b-a).toNNReal)} (mA : MeasurableSet A)
    (hA : A ⊆ kpzBottomRankExteriorAbove m k a (b-a).toNNReal q U) :
    μ.toMeasure ((kpzScaledBottomRankExteriorReadout m k a (b-a).toNNReal ⁻¹' A) ∩ {f | ∃ x ∈ Icc l r, f (m+1) x < K₀}) ≤
      ε * μ.toMeasure (kpzScaledBottomRankExteriorReadout m k a (b-a).toNNReal ⁻¹' A) := by
  let T := (b-a).toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  let E := kpzScaledBottomRankExteriorReadout m k a T
  let I (f : Paths) := oySpatialTopBlockWindow (m+1) a T f (Fin.last (m+1))
  let K := kpzScaledBottomRankSoftKernel m k a hT c
  let S : Set C(Iic T,ℝ) := {f | ∃ s : Iic T, f s < K₀}
  have mE : Measurable E := measurable_kpzScaledBottomRankExteriorReadout m k a T
  have mI : Measurable I := (measurable_pi_apply (Fin.last (m+1))).comp (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have mS : MeasurableSet S := by
    rw [show S = ⋃ s : Iic T, {f : C(Iic T,ℝ) | f s < K₀} by ext f; simp [S]]
    exact (isOpen_iUnion fun s : Iic T ↦ isOpen_lt (continuous_eval_const s) continuous_const).measurableSet
  have hLaw : μ.toMeasure.map (fun f ↦ (E f,I f)) = (μ.toMeasure.map E).compProd K :=
    kpzScaledBottomRank_resampling_of_prefix m k a hT c hRes
  have hEv : {f : Paths | ∃ x ∈ Icc l r, f (m+1) x < K₀} ⊆ I ⁻¹' S := by
    rintro f ⟨x,hx,hf⟩
    have hs₀ : 0 ≤ x-a := sub_nonneg.mpr (hal.trans hx.1)
    have hsT : (x-a).toNNReal ≤ T := Real.toNNReal_mono (sub_le_sub_right (hx.2.trans hrb) _)
    refine ⟨⟨(x-a).toNNReal,hsT⟩,?_⟩
    change f (m+1) (a+((x-a).toNNReal:ℝ)) < K₀
    rwa [Real.coe_toNNReal _ hs₀,add_sub_cancel]
  refine (measure_mono (inter_subset_inter_right _ hEv)).trans ?_
  change μ.toMeasure ((fun f ↦ (E f,I f)) ⁻¹' (A ×ˢ S)) ≤ ε*μ.toMeasure (E ⁻¹' A)
  rw [← Measure.map_apply (mE.prodMk mI) (mA.prod mS),hLaw,Measure.compProd_apply_prod mA mS,
    ← Measure.map_apply mE mA,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mA (μ := μ.toMeasure.map E)] with p hp
  exact hBound p (hA hp)

private theorem eventual_bottomRankKernels_anyDip_le (m k : ℕ) {Tmax : ℝ≥0} (hTmax : 0 < Tmax) (q U : ℝ)
    (hU : q+1+1 ≤ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ c : ℝ≥0 in atTop,
      ∀ (a : ℝ) {T : ℝ≥0} (hT : 0 < T), T ≤ Tmax →
      ∀ p ∈ kpzBottomRankExteriorAbove m k a T q U,
        kpzScaledBottomRankSoftKernel m k a hT c p {f | ∃ s : Iic T, f s < q-r} ≤ ENNReal.ofReal ε := by
  have hσ : 0 < (√2:ℝ) := sqrt_pos.mpr two_pos
  let Z := exp (-1)*(1-exp (-2*(1:ℝ)^2/((√2)^2*(Tmax:ℝ))))
  have hTC : (0:ℝ) < Tmax := hTmax
  have hZ : 0 < Z := mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (sq_pos_of_pos hσ) hTC))))
  let W := (√2)^2*(Tmax:ℝ)
  have hW : 0 < W := mul_pos (sq_pos_of_pos hσ) hTC
  have hPo : Tendsto (fun r : ℝ ↦ -2*r^2/W) atTop atBot := by
    have h := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) :
      Tendsto (fun r : ℝ ↦ r^2) atTop atTop).const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0) hW)
    convert h using 1
    ext x
    ring
  have hL : Tendsto (fun r : ℝ ↦ exp (-2*r^2/W)/Z) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_div] using (tendsto_exp_atBot.comp hPo).div_const Z
  have hR : ∀ᶠ r : ℝ in atTop, 0 < r ∧ exp (-2*r^2/W)/Z ≤ ε := by
    filter_upwards [eventually_gt_atTop (0:ℝ),hL.eventually_le_const hε] with r hr h
    exact ⟨hr,h⟩
  obtain ⟨r,hr,hR⟩ := hR.exists
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_brownianSoftCompactTwoWallKernel_anyDip_le (b := q) hσ
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) hr hTmax] with c hc
  intro a T hT hTT p hp
  rw [kpzScaledBottomRankSoftKernel_apply]
  let P := kpzScaledBottomTwoWallParameters m k a T p
  have hA : q ≤ P.1.1 := hp.1
  have hB : q ≤ P.1.2 := hp.2.1
  have hTop (s : Iic T) : q+1+1 ≤ P.2.1 s := hU.trans (hp.2.2 s)
  exact (hc hT hTT P hA hB hTop).trans (ENNReal.ofReal_le_ofReal hR)

/-- Compact tightness of a prefix and uniform parabolic control at fixed
locations force a compact lower envelope for the next line. -/
theorem exists_eventually_kpzScaledNextRank_compactFloor
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) {c : ℕ → ℝ≥0} (hc : Tendsto c atTop atTop)
    (hM : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x : ℝ, ∀ᶠ n in atTop,
      (μ n).toMeasure {f | M < |kpzScaledPrefixParabolicMean m f x|} ≤ ENNReal.ofReal ε)
    (hCap : ∀ (a b : ℝ) (ε : ℝ), 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      (μ n).toMeasure {f | ∃ (i : Fin (m+1)) (x : ℝ), x ∈ Icc a b ∧ B < |f i.val x|} ≤
        ENNReal.ofReal ε)
    (hGibbs : ∀ (n j : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior j 0 a T
      let I := oySpatialTopBlockWindow j a T
      (μ n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel j 0 a hT (c n)))
    (l r : ℝ) (hlr : l ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℝ, ∀ᶠ n in atTop, (μ n).toMeasure {f | ∃ x ∈ Icc l r, f (m+1) x < k} ≤ ENNReal.ofReal η := by
  let ε := η/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T,hT,hWin⟩ := exists_windowLength_eventually_kpzScaledNextRank_reaches μ m hc hM hCap
    (fun a T hT ↦ Eventually.of_forall fun n ↦ hGibbs n m a T hT) hε
  let a' := l-1
  let b' := r+1
  let a := a'-(T:ℝ)
  let b := b'+(T:ℝ)
  have hEq : a+(T:ℝ) = a' := by unfold a; ring
  obtain ⟨ML,hL⟩ := hWin a
  obtain ⟨MR,hR⟩ := hWin b'
  have ha' : a' ≤ l := by dsimp [a']; linarith
  have hb' : r ≤ b' := by dsimp [b']; linarith
  have horder : a' < b' := by dsimp [a',b']; linarith only [hlr]
  obtain ⟨B,_,hB⟩ := hCap a b ε hε
  let U := -B
  have hFloor : ∀ᶠ n in atTop, (μ n).toMeasure {f | ∃ z ∈ Icc a b, f m z < U} ≤ ENNReal.ofReal ε := by
    filter_upwards [hB] with n hn
    have hSub : {f : Paths | ∃ z ∈ Icc a b, f m z < U} ⊆
        {f | ∃ (i : Fin (m+1)) (x : ℝ), x ∈ Icc a b ∧ B < |f i.val x|} := by
      rintro f ⟨z,hz,hz'⟩
      exact ⟨Fin.last m,z,hz,by
        change B < |f m z|
        linarith only [show f m z < -B from hz',neg_le_abs (f m z)]⟩
    exact (measure_mono hSub).trans hn
  let q := min (min (-ML) (-MR)) (U-2)
  have hqL : q ≤ -ML := (min_le_left ..).trans (min_le_left ..)
  have hqR : q ≤ -MR := (min_le_left ..).trans (min_le_right ..)
  have hqU : q+1+1 ≤ U := by linarith only [min_le_right (min (-ML) (-MR)) (U-2)]
  have ha : a ≤ a' := by dsimp [a]; linarith only [NNReal.coe_nonneg T]
  have hb : b' ≤ b := by dsimp [b]; linarith only [NNReal.coe_nonneg T]
  have hab : a < b := (ha.trans_lt horder).trans_le hb
  let Tmax := (b-a).toNNReal
  have hMax : 0 < Tmax := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨d,hd,hRes⟩ := eventual_bottomRankKernels_anyDip_le m 0 hMax q U hqU hε
  refine ⟨q-d,?_⟩
  filter_upwards [hL,hR,hFloor,hc.eventually hRes] with n hl hR hf hn
  have hD (x : ℝ) (hx : x ∈ Icc a a') (y : ℝ) (hy : y ∈ Icc b' b) :=
    fun (A : Set (KPZScaledBottomRankExterior m 0 x (y-x).toNNReal)) (mA : MeasurableSet A)
      (hA : A ⊆ kpzBottomRankExteriorAbove m 0 x (y-x).toNNReal q U) ↦
      measure_bottomRank_intervalDip_le_of_prefix (μ n) m 0 ((hx.2.trans_lt horder).trans_le hy.1)
        (hx.2.trans ha') (hb'.trans hy.1) (c n) (ENNReal.ofReal ε)
        (hGibbs n (m+1) x _ _) (by
          intro T₀ hT₀
          apply hn x hT₀
          exact Real.toNNReal_mono (sub_le_sub hy.2 hx.1)) mA hA
  let D : Set Paths := {f | ∃ x ∈ Icc l r, f (m+1) x < q-d}
  have mD : MeasurableSet D := by
    rw [show D = ⋃ x : Icc l r, {f : Paths | f (m+1) x.val < q-d} by ext f; simp [D]]
    exact (isOpen_iUnion fun x : Icc l r ↦ isOpen_lt
      ((continuous_eval_const x.val).comp (continuous_apply (m+1))) continuous_const).measurableSet
  have hFirst := measure_kpzBottomRank_event_le_of_fixedWindowExterior (μ n) m 0
    ha horder hb (ENNReal.ofReal ε) mD hD
  have hL' : (μ n).toMeasure {f | ∀ x ∈ Icc a a', f (m+1) x ≤ q} ≤ ENNReal.ofReal ε := by
    rw [hEq] at hl
    have hs : {f : Paths | ∀ x ∈ Icc a a', f (m+1) x ≤ q} ⊆ {f | ∀ x ∈ Icc a a', f (m+1) x ≤ -ML} :=
      fun f hf x hx ↦ (hf x hx).trans hqL
    exact (measure_mono hs).trans hl
  have hR' : (μ n).toMeasure {f | ∀ x ∈ Icc b' b, f (m+1) x ≤ q} ≤ ENNReal.ofReal ε := by
    have hs : {f : Paths | ∀ x ∈ Icc b' b, f (m+1) x ≤ q} ⊆ {f | ∀ x ∈ Icc b' b, f (m+1) x ≤ -MR} :=
      fun f hf x hx ↦ (hf x hx).trans hqR
    exact (measure_mono hs).trans hR
  refine hFirst.trans ?_
  calc
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε :=
      add_le_add (add_le_add (add_le_add hL' hR') hf) le_rfl
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hε.le hε.le,← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hε.le hε.le) hε.le) hε.le]
      congr 1
      unfold ε
      ring

end HalfSpaceKPZ.Polymer

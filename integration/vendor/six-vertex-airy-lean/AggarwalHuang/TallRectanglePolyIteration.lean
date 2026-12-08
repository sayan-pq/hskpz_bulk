import AHPortCompat
import AggarwalHuang.TallRectanglePolyLocation
import AggarwalHuang.ClassicalLocationDilation
import AggarwalHuang.FreeBridgeCorollary113Unconditional
import AggarwalHuang.FreeBridgeProfileBoundaryRemoval
import AggarwalHuang.TallDensityBridgeQuantiles
import AggarwalHuang.TallDensityRoundedAuxiliaryAspect
import AggarwalHuang.TallInitialCouplingRescale
import AggarwalHuang.TallPreliminaryCorollary1211
import AggarwalHuang.TallPreliminaryFailureRate
import AggarwalHuang.TallPreliminaryPhysicalNormalization
import AggarwalHuang.TallRectangleLimitShift

/-!
# Six-step Hölder–density iteration at polynomial aspect (Sections 12 & 14)

Adapts the unconditional fixed-time density snapshot transfer (Lemma 14.10) and the
six-step Hölder–density induction to the polynomial aspect `q(k) = polyAspectBase k = k^(2^999)`,
`L(k) = k^(2^5000)`, `N(k) = L(k)^(3/2) * k ≤ k^polyD`, exporting the `r = 6` improved Hölder
event (at exponent `β = 3/8`, window `[-2 k^(1/3), 2 k^(1/3)]`, padding `k^(-polyD)`) together
with the completed tall rectangle event.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 1024

/-! ### Part 1: Parabolic rescaling, affine density, and quantile-event helpers -/

private theorem tallHolderShrink_lt_fifteen_sixteenths' : tallHolderShrink < 15 / 16 := by
  have hP : tallHolderShrink ^ 7 = 1 / 2 := by
    unfold tallHolderShrink
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg_one]
  by_contra! h
  have hPow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 16) h 7
  rw [hP] at hPow; norm_num at hPow

private theorem tallHolderTime_unitTime_bounds' {r : ℕ} (hr : r < 6) {t : ℝ}
    (ht : t ∈ Icc (-tallHolderTime (r + 1)) (tallHolderTime (r + 1))) :
    let q := Real.sqrt (tallHolderTime r / 2)
    t / q ^ 2 ∈ Icc (-2 : ℝ) 2 ∧
      (tallBridgeUnitTime (t / q ^ 2) : ℝ) ∈ Icc (1 / 32 : ℝ) (1 - 1 / 32) := by
  intro q
  have hAr := tallHolderTime_bounds (r := r) (by omega)
  have hArPos : 0 < tallHolderTime r := by linarith only [hAr.1]
  have hqSq : q ^ 2 = tallHolderTime r / 2 := Real.sq_sqrt (by positivity)
  have hqSqPos : 0 < q ^ 2 := by rw [hqSq]; positivity
  have hShrink := tallHolderShrink_lt_fifteen_sixteenths'
  have hStep : tallHolderTime (r + 1) = 2 * tallHolderShrink * q ^ 2 := by rw [tallHolderTime_step r, hqSq]; ring
  have hDiv : |t / q ^ 2| ≤ 15 / 8 := by
    rw [abs_div, abs_of_pos hqSqPos, div_le_iff₀ hqSqPos]
    have hAbs : |t| ≤ tallHolderTime (r + 1) := abs_le.mpr ht
    rw [hStep] at hAbs; nlinarith only [hAbs, hShrink, hqSqPos]
  have hIcc : t / q ^ 2 ∈ Icc (-(15 / 8) : ℝ) (15 / 8) := abs_le.mp hDiv
  have hTwo : t / q ^ 2 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith only [hIcc.1], by linarith only [hIcc.2]⟩
  refine ⟨hTwo, ?_⟩
  rw [tallBridgeUnitTime_coe_of_mem hTwo]
  constructor <;> linarith only [hIcc.1, hIcc.2]

private theorem parabolicRescale_inv_left' {q : ℝ} (hq : q ≠ 0) (X : Ensemble) :
    parabolicRescale q⁻¹ (parabolicRescale q X) = X := by
  funext i; ext t
  simp only [parabolicRescale_apply, inv_inv, inv_pow, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    mul_inv_cancel₀ (pow_ne_zero 2 hq)]

private theorem measurable_parabolicRescale_inv_exterior' {q : ℝ} (hq : 0 < q) (a b : ℝ) (m : ℕ) :
    Measurable[exteriorSigma 0 m a b, exteriorSigma 0 m (q ^ 2 * a) (q ^ 2 * b)]
      (parabolicRescale q⁻¹) := by
  have hTime : Measurable[exteriorSigma 0 m a b, exteriorSigma 0 m (q ^ 2 * a) (q ^ 2 * b)]
      (timeScale ((q⁻¹) ^ 2)) := by
    have h := measurable_timeScale_exterior (inv_pos.mpr (sq_pos_of_pos hq)) (q ^ 2 * a) (q ^ 2 * b) 0 m
    have hEqA : (q ^ 2)⁻¹ * (q ^ 2 * a) = a := inv_mul_cancel_left₀ (pow_ne_zero 2 hq.ne') a
    have hEqB : (q ^ 2)⁻¹ * (q ^ 2 * b) = b := inv_mul_cancel_left₀ (pow_ne_zero 2 hq.ne') b
    rw [inv_pow]
    have hSigma : exteriorSigma 0 m ((q ^ 2)⁻¹ * (q ^ 2 * a)) ((q ^ 2)⁻¹ * (q ^ 2 * b)) =
        exteriorSigma 0 m a b := congrArg₂ (exteriorSigma 0 m) hEqA hEqB
    rw [hSigma] at h
    exact h
  exact (measurable_verticalScale_exterior _ _ _ 0 m).comp hTime

private theorem outerExterior_le_inner_general' {k m N : ℕ} (hk : 0 < k) (hN : m + 1 ≤ N)
    {A' : ℝ} (hA' : A' ≤ 4) :
    exteriorSigma 0 (N - 1) (-4 * onScaleTime k) (4 * onScaleTime k) ≤
      exteriorSigma 0 m (-A' * onScaleTime k) (A' * onScaleTime k) := by
  have hRank : m ≤ N - 1 := by omega
  have hT := onScaleTime_pos hk
  change (⨆ (i : ℕ) (t : ℝ) (_ : ¬ (i ∈ Icc 0 (0 + (N - 1)) ∧
      t ∈ Ioo (-4 * onScaleTime k) (4 * onScaleTime k))),
      MeasurableSpace.comap (fun X : Ensemble => X i t) (inferInstance : MeasurableSpace ℝ)) ≤ _
  refine iSup_le fun i => iSup_le fun t => iSup_le fun h => ?_
  refine (measurable_eval_exterior 0 m i (-A' * onScaleTime k) (A' * onScaleTime k) t ?_).comap_le
  intro hIn; apply h
  refine ⟨⟨hIn.1.1, by simpa only [zero_add] using (show i ≤ m from by simpa only [zero_add] using hIn.1.2).trans hRank⟩, ?_⟩
  have hMul := mul_le_mul_of_nonneg_right hA' hT.le
  exact ⟨by linarith only [hIn.2.1, hMul], by linarith only [hIn.2.2, hMul]⟩

private theorem tallPathLocationEvent_mono_B' {k n : ℕ} {A B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hLe : B₁ ≤ B₂) :
    tallPathLocationEvent k n A B₁ ⊆ tallPathLocationEvent k n A B₂ := by
  intro X hX i hi s hs
  have hx := hX i hi s hs
  have hRank : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
  have hTime : 0 ≤ onScaleTime k ^ 2 := sq_nonneg _
  have hInv : B₂⁻¹ ≤ B₁⁻¹ := inv_anti₀ hB₁ hLe
  exact ⟨by nlinarith only [hx.1, hLe, hRank, hTime], by nlinarith only [hx.2, hLe, hInv, hRank, hTime]⟩

private theorem tallPathLocationEvent_mono_time' {k n : ℕ} {A₁ A₂ B : ℝ} (hA : A₁ ≤ A₂) :
    tallPathLocationEvent k n A₂ B ⊆ tallPathLocationEvent k n A₁ B := by
  intro X hX i hi s hs
  apply hX i hi s
  have hTnn : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hMul := mul_le_mul_of_nonneg_right hA hTnn
  exact ⟨by linarith only [hs.1, hMul], by linarith only [hs.2, hMul]⟩

private theorem tallInitialCouplingEvent_mono_B' {k n : ℕ} {L D A B₁ B₂ β R S : ℝ}
    (hB₁ : 0 < B₁) (hLe : B₁ ≤ B₂) :
    tallInitialCouplingEvent k n L D A B₁ β R S ⊆ tallInitialCouplingEvent k n L D A B₂ β R S :=
  fun _ hX => ⟨hX.1, tallPathLocationEvent_mono_B' hB₁ hLe hX.2⟩

private theorem liftTallBlock_extractBlock_eval' {k m : ℕ} (hk : 0 < k) (X : Ensemble)
    {i : ℕ} (hi : i < m + 1) {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) :
    liftTallBlock k m (extractBlock (-2 * onScaleTime k) (2 * onScaleTime k) 0 m X)
      i (s * onScaleTime k) = X i (s * onScaleTime k) := by
  let T := onScaleTime k
  let j : Fin (m + 1) := ⟨i, hi⟩
  rw [show i = j.val from rfl, liftTallBlock_eval hk]
  simp only [extractBlock, ContinuousMap.comp_apply, zero_add]
  have hPhys : physicalTime (-2 * T) (2 * T) (tallBridgeUnitTime s) = s * T := by
    rw [physicalTime_apply, tallBridgeUnitTime_coe_of_mem hs]; ring
  rw [hPhys]

private theorem tallDensityAt_congr' {k N n : ℕ} {L t β R : ℝ} {X Y : Ensemble}
    (hEq : ∀ j < n, X j (t * onScaleTime k) = Y j (t * onScaleTime k)) :
    X ∈ tallDensityAt k N n L t β R ↔ Y ∈ tallDensityAt k N n L t β R := by
  constructor <;> rintro ⟨μ, ρ, hInt, hμ, hMass, hρ, hSupp, hQ⟩ <;>
    refine ⟨μ, ρ, hInt, hμ, hMass, hρ, hSupp, fun j hj => ?_⟩
  · simpa only [← hEq j hj] using hQ j hj
  · simpa only [hEq j hj] using hQ j hj

private theorem tallDensityAt_perturbation' {k N n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hnN : n ≤ N)
    {L t β R : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β) (hR : 1 ≤ R)
    {X₀ X : Ensemble} (h : X₀ ∈ tallDensityAt k N n L t β R)
    (hNear : ∀ j < n, |X j (t * onScaleTime k) - X₀ j (t * onScaleTime k)| ≤ onScaleTime k ^ 2 * R) :
    X ∈ tallDensityAt k N n L t β (2 * R) := by
  rcases h with ⟨μ, ρ, hInt, hμ, hMass, hρ, hSupp, hQ⟩
  haveI : IsFiniteMeasure μ := ⟨by rw [hMass]; exact ENNReal.ofReal_lt_top⟩
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hk.trans_le (hkn.trans hnN)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hDin : 1 ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ hk₀).mpr (by rw [one_mul]; exact_mod_cast hkn)
  have hRv : R ≤ R * ((n : ℝ) / (k : ℝ)) ^ (2 * β / 3 : ℝ) :=
    (le_mul_iff_one_le_right (zero_lt_one.trans_le hR)).mpr (Real.one_le_rpow hDin (by positivity))
  have hMass' : 0 < μ.real univ := by
    rw [measureReal_def, hMass, ENNReal.toReal_ofReal (by positivity)]; positivity
  have hAnti := finiteClassicalLocation_antitone_of_compact_support (hk.trans_le hkn) hMass' (density_support_zero hμ hSupp)
  have hR' : R ≤ 2 * R := by linarith only [hR₀]
  refine ⟨μ, ρ, hInt, hμ, hMass, fun x => ⟨(hρ x).1, (hρ x).2.trans (mul_le_mul_of_nonneg_right hR' (Real.sqrt_nonneg _))⟩,
    fun x hx => hSupp x fun h' => hx ⟨by linarith only [h'.1, mul_le_mul_of_nonneg_right hR' hL],
      h'.2.trans (mul_le_mul_of_nonneg_right hR' (Real.rpow_nonneg hL (3 / 4 : ℝ)))⟩, ?_⟩
  intro j hj p e x
  let p₀ := ⌈R * Real.log (N : ℝ) * max (Real.sqrt ((j : ℝ) + 1)) (Real.sqrt (k : ℝ))⌉₊
  let v := R * ((n : ℝ) / (k : ℝ)) ^ (2 * β / 3 : ℝ)
  have hP : (p₀ : ℤ) ≤ (p : ℤ) := by
    exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR' (Real.log_nonneg hN)) ((Real.sqrt_nonneg _).trans (le_max_left ..)))
  obtain ⟨hLo, hHi⟩ := hQ j hj
  have hLow := hAnti (show (j : ℤ) + 1 + (p₀ : ℤ) ≤ (j : ℤ) + 1 + (p : ℤ) by omega)
  have hHigh := hAnti (show (j : ℤ) + 1 - (p : ℤ) ≤ (j : ℤ) + 1 - (p₀ : ℤ) by omega)
  have hQ₀ : 0 < onScaleTime k ^ 2 := sq_pos_of_pos (onScaleTime_pos hk)
  let a := X₀ j (t * onScaleTime k) / onScaleTime k ^ 2
  let b := X j (t * onScaleTime k) / onScaleTime k ^ 2
  have hAB : |b - a| ≤ v := by
    dsimp only [a, b]; rw [← sub_div, abs_div, abs_of_pos hQ₀]
    exact (div_le_iff₀ hQ₀).mpr ((hNear j hj).trans (by rw [mul_comm (onScaleTime k ^ 2)]; exact mul_le_mul_of_nonneg_right hRv hQ₀.le))
  have he : e = ((2 * v : ℝ) : EReal) := by
    change (((2 * R) * ((n : ℝ) / (k : ℝ)) ^ (2 * β / 3 : ℝ) : ℝ) : EReal) = _; rw [mul_assoc]
  rw [he]
  constructor
  · have hNeg : -(↑(2 * v : ℝ) : EReal) = -(v : EReal) + -(v : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_neg v, ← EReal.coe_add]; exact congrArg Real.toEReal (by ring)
    rw [sub_eq_add_neg, hNeg, ← add_assoc, ← sub_eq_add_neg]
    refine (add_le_add_left ((show _ - (v : EReal) ≤ _ - (v : EReal) by
      simp only [sub_eq_add_neg]; exact add_le_add_left hLow _).trans hLo) (-(v : EReal))).trans ?_
    rw [← sub_eq_add_neg, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (by linarith only [(abs_le.mp hAB).1])
  · rw [show (2 * v : ℝ) = v + v by ring, EReal.coe_add, ← add_assoc]
    have hBA : (b : EReal) ≤ (a : EReal) + (v : EReal) := by
      rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr (by linarith only [(abs_le.mp hAB).2])
    exact hBA.trans (add_le_add_left (hHi.trans (add_le_add_left hHigh _)) _)

private theorem withDensity_map_affine' {a : ℝ} (ha : 0 < a) (b : ℝ) (r₀ : ℝ → ℝ) :
    (volume.withDensity (fun x => ENNReal.ofReal (r₀ x))).map (fun x => a * x + b) =
      volume.withDensity (fun w => ENNReal.ofReal (a⁻¹ * r₀ ((w - b) / a))) := by
  have hVol : (volume : Measure ℝ).map (fun x => a * x + b) = ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    have hMap : Measurable (fun x : ℝ => a * x + b) := (measurable_const.mul measurable_id).add measurable_const
    have hPre (u v : ℝ) : (fun x : ℝ => a * x + b) ⁻¹' Ioc u v = Ioc ((u - b) / a) ((v - b) / a) := by
      ext x; simp only [mem_preimage, mem_Ioc, div_lt_iff₀ ha, le_div_iff₀ ha]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
    haveI : IsLocallyFiniteMeasure ((volume : Measure ℝ).map (fun x => a * x + b)) := ⟨fun x =>
      ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith), by
        rw [Measure.map_apply hMap measurableSet_Ioc, hPre, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩⟩
    apply Measure.ext_of_Ioc; intro u v huv
    rw [Measure.map_apply hMap measurableSet_Ioc, Measure.smul_apply, smul_eq_mul, Real.volume_Ioc,
      hPre, Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    congr 1; field_simp [ha.ne']; ring
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun x => a * x + b, invFun := fun w => (w - b) / a,
      left_inv := fun x => by field_simp [ha.ne']; ring,
      right_inv := fun w => by field_simp [ha.ne']; ring,
      measurable_toFun := (measurable_const.mul measurable_id).add measurable_const,
      measurable_invFun := (measurable_id.sub measurable_const).div_const a }
  ext S hS
  rw [show (fun x => a * x + b) = e from rfl, Measure.map_apply e.measurable hS,
    withDensity_apply _ (e.measurable hS), withDensity_apply _ hS]
  have hRestrict : ((volume : Measure ℝ).restrict (e ⁻¹' S)).map e = ((volume : Measure ℝ).map e).restrict S :=
    (Measure.restrict_map e.measurable hS).symm
  have hEq : ∫⁻ x in e ⁻¹' S, ENNReal.ofReal (r₀ x) ∂volume =
      ∫⁻ w in S, ENNReal.ofReal (r₀ (e.symm w)) ∂((volume : Measure ℝ).map e) := by
    rw [← hRestrict, lintegral_map_equiv]; simp only [MeasurableEquiv.symm_apply_apply]
  rw [hEq, show (volume : Measure ℝ).map e = ENNReal.ofReal a⁻¹ • volume from hVol,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' (ENNReal.ofReal a⁻¹) _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun w => (ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)).symm

private theorem integrable_comp_affine' {a : ℝ} (ha : 0 < a) (b : ℝ) {r₀ : ℝ → ℝ} (hInt : Integrable r₀ volume) :
    Integrable (fun w => a⁻¹ * r₀ ((w - b) / a)) volume := by
  have h1 := ((integrable_comp_mul_left_iff r₀ (inv_ne_zero ha.ne')).mpr hInt).comp_sub_right b
  rw [show (fun w => a⁻¹ * r₀ ((w - b) / a)) = fun w => a⁻¹ * r₀ (a⁻¹ * (w - b)) by funext w; rw [div_eq_inv_mul]]
  exact h1.const_mul a⁻¹

private theorem finiteClassicalLocation_map_affine' {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u v : ℝ} (hSupp : μ (Icc u v)ᶜ = 0) (hMass : 0 < μ.real univ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    finiteClassicalLocation (μ.map (fun x => a * x + b)) n j =
      (a : EReal) * finiteClassicalLocation μ n j + (b : EReal) := by
  have hAdd (ν : Measure ℝ) [IsFiniteMeasure ν] {u₁ v₁ : ℝ} (hS : ν (Icc u₁ v₁)ᶜ = 0) (hM : 0 < ν.real univ) :
      finiteClassicalLocation (ν.map (fun x => x + b)) n j = finiteClassicalLocation ν n j + (b : EReal) := by
    have hMap : Measurable (fun x : ℝ => x + b) := measurable_id.add measurable_const
    unfold finiteClassicalLocation
    by_cases h₁ : j < 1
    · simp only [h₁, if_true, EReal.top_add_coe]
    · simp only [h₁, if_false]
      by_cases h₂ : (n : ℤ) < j
      · simp only [h₂, if_true, EReal.bot_add]
      · simp only [h₂, if_false]
        have hm : (ν.map (fun x => x + b)).real univ = ν.real univ := by
          rw [map_measureReal_apply hMap MeasurableSet.univ, preimage_univ]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_not_gt h₁
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt h₂
        have hyPos : 0 < ν.real univ * (2 * (j : ℝ) - 1) / (2 * (n : ℝ)) :=
          div_pos (mul_pos hM (by linarith only [hj1])) (mul_pos two_pos hnR)
        have hyMass : ν.real univ * (2 * (j : ℝ) - 1) / (2 * (n : ℝ)) ≤ ν.real univ :=
          (div_le_iff₀ (mul_pos two_pos hnR)).mpr
            (mul_le_mul_of_nonneg_left (by linarith only [hjn]) hM.le)
        rw [hm]; congr 1
        let y := ν.real univ * (2 * (j : ℝ) - 1) / (2 * (n : ℝ))
        have hLevels := upperTailQuantile_levels_of_compact_support hS hyPos hyMass
        have hPre (s : ℝ) : (ν.map (fun x => x + b)).real (Ici (s + b)) = ν.real (Ici s) := by
          rw [map_measureReal_apply hMap measurableSet_Ici]
          congr 1; ext x; simp only [mem_preimage, mem_Ici, add_le_add_iff_right]
        have hEq : {z : ℝ | y ≤ (ν.map (fun x => x + b)).real (Ici z)} =
            (fun s : ℝ => s + b) '' {s : ℝ | y ≤ ν.real (Ici s)} := by
          ext z; constructor
          · intro hz; refine ⟨z - b, ?_, sub_add_cancel z b⟩
            change y ≤ ν.real (Ici (z - b)); rw [← hPre (z - b), sub_add_cancel]; exact hz
          · rintro ⟨s, hs, rfl⟩; change y ≤ (ν.map (fun x => x + b)).real (Ici (s + b)); rwa [hPre s]
        unfold upperTailQuantile; change sSup _ = sSup _ + b; rw [hEq]
        have hBdd : BddAbove ((fun s : ℝ => s + b) '' {s : ℝ | y ≤ ν.real (Ici s)}) :=
          ⟨sSup {s : ℝ | y ≤ ν.real (Ici s)} + b, by rintro _ ⟨s, hs, rfl⟩; exact add_le_add_left (le_csSup hLevels.2 hs) b⟩
        exact le_antisymm (csSup_le (hLevels.1.image _) (by rintro _ ⟨s, hs, rfl⟩; exact add_le_add_left (le_csSup hLevels.2 hs) b))
          (le_sub_iff_add_le.mp (csSup_le hLevels.1 fun s hs => le_sub_iff_add_le.mpr (le_csSup hBdd ⟨s, hs, rfl⟩)))
  have hMulM : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
  have hAddM : Measurable (fun x : ℝ => x + b) := measurable_id.add measurable_const
  have hComp : μ.map (fun x => a * x + b) = (μ.map (fun x => a * x)).map (fun x => x + b) := by
    rw [Measure.map_map hAddM hMulM]; rfl
  let μ₁ := μ.map (fun x => a * x)
  haveI : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map μ _
  have hSupp₁ : μ₁ (Icc (a * u) (a * v))ᶜ = 0 := by
    rw [show μ₁ = μ.map (fun x => a * x) from rfl, Measure.map_apply hMulM measurableSet_Icc.compl]
    have hPre : (fun x : ℝ => a * x) ⁻¹' (Icc (a * u) (a * v))ᶜ = (Icc u v)ᶜ := by
      ext x; simp only [mem_preimage, mem_compl_iff, mem_Icc, mul_le_mul_iff_right₀ ha]
    rwa [hPre]
  have hMass₁ : 0 < μ₁.real univ := by
    rwa [show μ₁.real univ = μ.real univ from by rw [map_measureReal_apply hMulM MeasurableSet.univ, preimage_univ]]
  rw [hComp, hAdd μ₁ hSupp₁ hMass₁]
  have hMulLoc := finiteClassicalLocation_smul_map_mul μ (a := (1 : ℝ≥0)) zero_lt_one ha n j
  simp only [one_smul] at hMulLoc
  rw [show μ₁ = μ.map (fun x => a * x) from rfl, hMulLoc]

private theorem ereal_mul_le_iff_of_pos' {q : ℝ} (hq : 0 < q) (u v : EReal) :
    (q : EReal) * u ≤ (q : EReal) * v ↔ u ≤ v := by
  induction u using EReal.rec <;> induction v using EReal.rec <;>
    simp [EReal.coe_mul_bot_of_pos hq, EReal.coe_mul_top_of_pos hq, ← EReal.coe_mul, mul_le_mul_iff_right₀ hq]

private theorem ereal_mul_sub_coe_of_pos' {q : ℝ} (hq : 0 < q) (u : EReal) (e : ℝ) :
    (q : EReal) * (u - (e : EReal)) = (q : EReal) * u - ((q * e : ℝ) : EReal) := by
  induction u using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hq, EReal.bot_sub]
  · rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]; exact congrArg Real.toEReal (by ring)
  · rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos hq, EReal.top_sub_coe]

private theorem ereal_mul_add_coe_of_pos' {q : ℝ} (hq : 0 < q) (u : EReal) (e : ℝ) :
    (q : EReal) * (u + (e : EReal)) = (q : EReal) * u + ((q * e : ℝ) : EReal) := by
  induction u using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hq, EReal.bot_add]
  · rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; exact congrArg Real.toEReal (by ring)
  · rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hq, EReal.top_add_coe]

private theorem ereal_add_le_add_coe' (u v : EReal) (c : ℝ) :
    u + (c : EReal) ≤ v + (c : EReal) ↔ u ≤ v := by
  induction u using EReal.rec <;> induction v using EReal.rec <;> simp [EReal.bot_add, ← EReal.coe_add]

private theorem finiteBridgeQuantileEvent_mono_rank' {n r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (t : UnitTime) (s : ℝ) (γ : ℤ → EReal) (m : ℕ → ℕ) (e : ℝ) :
    finiteBridgeQuantileEvent n r₂ t s γ m e ⊆ finiteBridgeQuantileEvent n r₁ t s γ m e :=
  fun _ hp => ⟨fun i hi => hp.1 i (hi.trans_le h), fun i hi => hp.2 i (hi.trans_le h)⟩

private theorem finiteBridgeQuantileEvent_mono_padding' {n r : ℕ} {t : UnitTime} {s e : ℝ}
    {γ : ℤ → EReal} (hAnti : Antitone γ) {m₁ m₂ : ℕ → ℕ} (hm : ∀ j < r, m₁ j ≤ m₂ j) :
    finiteBridgeQuantileEvent n r t s γ m₁ e ⊆ finiteBridgeQuantileEvent n r t s γ m₂ e := by
  rintro p ⟨hLo, hHi⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hM : (m₁ i.val : ℤ) ≤ (m₂ i.val : ℤ) := by exact_mod_cast hm i.val hi
    exact (EReal.sub_le_sub (hAnti (by omega)) le_rfl).trans (hLo i hi)
  · have hM : (m₁ i.val : ℤ) ≤ (m₂ i.val : ℤ) := by exact_mod_cast hm i.val hi
    exact (hHi i hi).trans (add_le_add_left (hAnti (by omega)) _)

private theorem finiteBridgeQuantileEvent_scale' {n r : ℕ} {t : UnitTime} {q s e : ℝ} (hq : 0 < q)
    (γ : ℤ → EReal) (m : ℕ → ℕ) :
    finiteBridgeQuantileEvent n r t (q * s) (fun j => (q : EReal) * γ j) m (q * e) =
      finiteBridgeQuantileEvent n r t s γ m e := by
  ext p
  simp only [finiteBridgeQuantileEvent, finiteBridgeLowerQuantileEvent, finiteBridgeUpperQuantileEvent,
    mem_inter_iff, mem_setOf_eq]
  refine and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_)
    (forall_congr' fun i => imp_congr_right fun _ => ?_)
  · rw [← ereal_mul_sub_coe_of_pos' hq, mul_assoc, EReal.coe_mul, ereal_mul_le_iff_of_pos' hq]
  · rw [← ereal_mul_add_coe_of_pos' hq, mul_assoc, EReal.coe_mul, ereal_mul_le_iff_of_pos' hq]

private theorem finiteBridgeQuantileEvent_preimage_chordShift_scale' {n r : ℕ} {t : UnitTime}
    {a s c δ : ℝ} (ha : 0 < a) (hδ : a * (s * δ) = c) (γ : ℤ → EReal) (m : ℕ → ℕ) :
    unitBlockChordShift (n := n + 1) (unitChord (-δ) (-δ)) ⁻¹'
        finiteBridgeQuantileEvent n r t s γ m 0 =
      finiteBridgeQuantileEvent n r t (a * s) (fun j => (a : EReal) * γ j + (c : EReal)) m 0 := by
  ext p
  simp only [mem_preimage, finiteBridgeQuantileEvent, finiteBridgeLowerQuantileEvent,
    finiteBridgeUpperQuantileEvent, mem_inter_iff, mem_setOf_eq, EReal.coe_zero, sub_zero, add_zero]
  have hShift (i : Fin (n + 1)) : a * (s * unitBlockChordShift (unitChord (-δ) (-δ)) p i t) + c = (a * s) * p i t := by
    change a * (s * (p i t + unitChord (-δ) (-δ) t)) + c = _
    rw [unitChord_apply, show -δ + (-δ - -δ) * (t : ℝ) = -δ by ring]
    linarith only [hδ]
  refine and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_)
    (forall_congr' fun i => imp_congr_right fun _ => ?_)
  · rw [← ereal_mul_le_iff_of_pos' ha, ← ereal_add_le_add_coe' _ _ c, ← EReal.coe_mul, ← EReal.coe_add, hShift i]
  · rw [← ereal_mul_le_iff_of_pos' ha, ← ereal_add_le_add_coe' _ _ c, ← EReal.coe_mul, ← EReal.coe_add, hShift i]

/-! ### Part 2: Fixed-Time Density Snapshots at Polynomial Aspect (Lemma 14.10) -/

set_option linter.constructorNameAsVariable false in
/-- Unconditional fixed-time density snapshots (Lemma 14.10) at polynomial aspect `q(k) = polyAspectBase k`. -/
theorem polyTallHolderToDensitySnapshots
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {𝒜 : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (𝒜 : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((𝒜 : Measure Ensemble).map scaledParabolicAiry))
    {B : ℝ} (hB : 1 ≤ B) {r : ℕ} (hr : r < 6) {R : ℝ} (hR : 4 ≤ R)
    (hHold : PolyTallRate μ B (fun k => polyHolderIterationEvent k r R)) :
    ∃ U ≥ 1, ∃ M > 0, ∃ c > 0, ∀ᶠ k : ℕ in atTop,
      let N := polyTallRank k
      let L := polyTallAspect k
      let A := tallHolderTime (r + 1)
      let S := tallHolderCutoff (r + 1)
      let β := 2 * tallHolderExponent r - 7 / 8
      ∀ i ≤ tallHolderRank (polyAspectBase k) (r + 1) k,
        L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) →
        ∀ t ∈ Icc (-A) A,
          μ (boundaryTallRectangleEvent N k 4 B L \ tallDensityAt k N i L t β U) ≤
            ENNReal.ofReal (M * Real.exp (-c * (Real.log (k : ℝ)) ^ 2)) := by
  obtain ⟨M_loc, hM_loc, c_loc, hc_loc, hCompAll⟩ := polyTallLocation_of_Airy hG hA hAG hB
  obtain ⟨C_rescale, hRescale⟩ := eventually_atTop.mp eventually_tallInitialCouplingEvent_brownian_rescale
  obtain ⟨M_H, hM_H, c_H, hc_H, hHoldRate⟩ := hHold
  let A_in := tallHolderTime r
  let A_out := tallHolderTime (r + 1)
  let β_in := tallHolderExponent r
  let β_out := 2 * β_in - 7 / 8
  let S_in := tallHolderCutoff r
  let S_out := tallHolderCutoff (r + 1)
  have hA_in : A_in ∈ Ico (2 : ℝ) 4 := tallHolderTime_bounds (r := r) (by omega)
  let q_s := Real.sqrt (A_in / 2)
  have hqSq : q_s ^ 2 = A_in / 2 := Real.sq_sqrt (by linarith only [hA_in.1])
  have hq1 : 1 ≤ q_s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith only [hA_in.1] : (1 : ℝ) ≤ A_in / 2)
  have hq2 : q_s ≤ 2 :=
    (Real.sqrt_le_sqrt (by linarith only [hA_in.2] : A_in / 2 ≤ 4)).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hqPos : 0 < q_s := zero_lt_one.trans_le hq1
  have hqA_in : q_s ^ 2 * 2 = A_in := by rw [hqSq]; ring
  have hβ_in_lo : 3 / 8 ≤ β_in := by
    have hr' : (r : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hr
    unfold β_in tallHolderExponent; linarith only [hr']
  have hβ_in_hi : β_in ≤ 7 / 8 := by unfold β_in tallHolderExponent; linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hβ_out := tallHolderExponent_density_bounds hr
  have hS_in : 4 ≤ S_in := le_self_pow₀ (by norm_num) (by omega : r + 1 ≠ 0)
  have hS_out_eq : S_out = 4 * S_in := by unfold S_out S_in tallHolderCutoff; rw [pow_succ']
  let B₁ := 192 * B ^ 3
  let B₂ := 2 * B₁
  let B_fb := 2 * B₂
  let R_ice := 16 * R ^ 2
  have hB₁ : 1 ≤ B₁ := by dsimp only [B₁]; linarith only [one_le_pow₀ (n := 3) hB]
  have hB₂ : 1 ≤ B₂ := by dsimp only [B₂]; linarith only [hB₁]
  have hB_fb5 : 5 ≤ B_fb := by dsimp only [B_fb, B₂, B₁]; linarith only [one_le_pow₀ (n := 3) hB]
  have hB_fb32 : 32 ≤ B_fb := by dsimp only [B_fb, B₂, B₁]; linarith only [one_le_pow₀ (n := 3) hB]
  have hR_ice : 4 ≤ R_ice := by dsimp only [R_ice]; nlinarith only [hR]
  obtain ⟨C_cor, hC_cor, M₀, C₀, hC₀, hCor1211_all⟩ :=
    exists_tallUnitBridge_quantile_comparison_uniform_cutoff hB₂ hR_ice
  obtain ⟨ζ, hζ, hCor1211⟩ := hCor1211_all β_in hβ_in_lo hβ_in_hi
  have hζPos : 0 < ζ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(250 : ℤ))).trans_le hζ.1
  have hζLt1 : ζ < 1 := hζ.2.trans_lt (by norm_num)
  have hDpolyPos : (0 : ℝ) < (polyD : ℝ) := by exact_mod_cast polyD_pos
  obtain ⟨R_fb, hR_fb, K_fb, hK_fb, hCor113⟩ :=
    exists_freeBridgeCorollary113_unconditional_at_paper_times
      (Dpoly := (polyD : ℝ)) (C := 10) (B := B_fb) hDpolyPos (by norm_num) hB_fb5
  let D_dens := 4 * R_fb * (1 + B₂)
  have hD_dens : 1 ≤ D_dens := by dsimp only [D_dens]; nlinarith only [hR_fb, hB₂]
  let U₀ := max 10 (max (D_dens * (3 * D_dens) ^ (3 / 4 : ℝ)) (4 * (R_fb + B₂)))
  have hU₀_10 : 10 ≤ U₀ := le_max_left _ _
  have hU₀_1 : 1 ≤ U₀ := by linarith only [hU₀_10]
  have hU₀_D : D_dens * (3 * D_dens) ^ (3 / 4 : ℝ) ≤ U₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hU₀_RB : 4 * (R_fb + B₂) ≤ U₀ := (le_max_right _ _).trans (le_max_right _ _)
  let U := 2 * U₀
  have hχPos : 0 < tallRectangleChi := by unfold tallRectangleChi; positivity
  let e_lo := 6 * S_in * tallRectangleChi
  let e_C0 := 4 * S_in * tallRectangleChi
  have he_lo : 0 < e_lo := by dsimp only [e_lo]; positivity
  have he_C0 : 0 < e_C0 := by dsimp only [e_C0]; positivity
  let Λ : ℝ := (3 : ℝ) ^ (250 : ℕ) + 1
  have hΛPos : 0 < Λ := by dsimp only [Λ]; positivity
  let M_out := M_loc + Λ * (M_H + M_loc) + C_cor + 2
  let c_out := min c_H (min c_loc 1)
  have hc_out : 0 < c_out := lt_min hc_H (lt_min hc_loc zero_lt_one)
  refine ⟨U, by dsimp only [U]; linarith only [hU₀_1], M_out, by dsimp only [M_out]; positivity, c_out, hc_out, ?_⟩
  have hFloorLogAll : ∀ᶠ k : ℕ in atTop, ⌊Real.log ((polyTallRank k : ℕ) : ℝ) ^ 6⌋₊ ≤ k := by
    have hLog6 := (isLittleO_log_rpow_rpow_atTop (s := 1) 6 zero_lt_one).bound
      (show 0 < (1 / ((polyD : ℝ) ^ 6)) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hLog6, eventually_ge_atTop (1 : ℕ)] with k hB6 hk1
    have hkPos : 0 < k := by omega
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
    have hN1 : (1 : ℝ) ≤ (polyTallRank k : ℝ) := by exact_mod_cast polyTallRank_pos hkPos
    have hNle : (polyTallRank k : ℝ) ≤ (k : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hk1
    have hLogLe : Real.log (polyTallRank k : ℝ) ≤ (polyD : ℝ) * Real.log (k : ℝ) :=
      (Real.log_le_log (zero_lt_one.trans_le hN1) hNle).trans_eq (Real.log_pow _ _)
    change ‖Real.log (k : ℝ) ^ (6 : ℝ)‖ ≤ (1 / ((polyD : ℝ) ^ 6)) * ‖(k : ℝ) ^ (1 : ℝ)‖ at hB6
    rw [Real.rpow_one, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hk1)) _),
      Real.norm_of_nonneg hkR.le] at hB6
    apply Nat.floor_le_of_le
    calc
      Real.log (polyTallRank k : ℝ) ^ 6 ≤ ((polyD : ℝ) * Real.log (k : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (Real.log_nonneg hN1) hLogLe 6
      _ = (polyD : ℝ) ^ 6 * Real.log (k : ℝ) ^ 6 := mul_pow _ _ _
      _ ≤ (polyD : ℝ) ^ 6 * ((1 / ((polyD : ℝ) ^ 6)) * (k : ℝ)) := mul_le_mul_of_nonneg_left hB6 (by positivity)
      _ = (k : ℝ) := by field_simp [hDpolyPos.ne']
  let C_req := max 2 (max C_rescale (max ((2 : ℝ) ^ e_lo⁻¹) (C₀ ^ e_C0⁻¹)))
  filter_upwards [
    hHoldRate, hCompAll,
    eventually_rankExp_le_logSquare zero_lt_one, hFloorLogAll,
    eventually_ge_atTop (max (max K_fb (M₀ + 4)) (⌈C_req⌉₊))
  ] with k hHoldK hCompK hRankExp hFloorLog hkLarge
  dsimp only
  intro i hi_top hi_bot t ht
  have hkKfb : K_fb ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hkLarge)
  have hkM0 : M₀ + 4 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hkLarge)
  have hkCreq : C_req ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hkLarge)
  have hkPos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  let q := polyAspectBase k
  let L := polyTallAspect k
  let N := polyTallRank k
  have hq_ge1 : 1 ≤ q := one_le_pow₀ hkPos
  have hL1 : 1 ≤ L := polyTallAspect_one_le hkPos
  have hN_pos : 0 < N := polyTallRank_pos hkPos
  have hK_le_L : (k : ℝ) ≤ L := by
    dsimp only [L]; rw [polyTallAspect_eq_pow]; exact le_self_pow₀ hk1 polyAspectExp_pos.ne'
  have hCreq_L : C_req ≤ L := hkCreq.trans hK_le_L
  have hLC_res : C_rescale ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hCreq_L)
  have hL_two : 2 ≤ L ^ e_lo := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) e_lo⁻¹)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCreq_L))) he_lo.le
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ he_lo.ne', Real.rpow_one] at h
  have hL_C0 : C₀ ≤ L ^ e_C0 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hC₀) e_C0⁻¹)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCreq_L))) he_C0.le
    rwa [← Real.rpow_mul (zero_le_one.trans hC₀), inv_mul_cancel₀ he_C0.ne', Real.rpow_one] at h
  -- Aspect and rank inequalities for auxiliary free-bridge size `M_rank`.
  have hi_bot' : L ^ (6 * S_in * tallRectangleChi : ℝ) * (k : ℝ) ≤ (i : ℝ) := by
    have hExp : 3 * S_out * tallRectangleChi / 2 = 6 * S_in * tallRectangleChi := by rw [hS_out_eq]; ring
    rwa [hExp] at hi_bot
  have h2k_le_i : 2 * k ≤ i := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hL_two hkR.le).trans hi_bot'
  have hk_lt_i : k < i := by omega
  have hki : k ≤ i := hk_lt_i.le
  let M_rank := tallDensityAuxiliaryRank k i ζ
  let L' := tallDensityRoundedAuxiliaryAspect k i ζ
  have hi_lt_Mrank : i < M_rank := tallDensityAuxiliaryRank_gt_retained hkPos hk_lt_i hζPos hζLt1
  have hMrank_ge6 : 6 ≤ M_rank := by omega
  let m_fb := M_rank - 2
  have hm_eq : m_fb + 2 = M_rank := by dsimp only [m_fb]; omega
  have hV1 : 1 ≤ tallHolderAspect q r := by
    rw [tallHolderAspect_eq_rpow q (by omega)]; exact Real.one_le_rpow hL1 (by positivity)
  have hV_le_L : tallHolderAspect q r ≤ L := by
    rw [tallHolderAspect_eq_rpow q (by omega)]
    simpa only [Real.rpow_one] using! Real.rpow_le_rpow_of_exponent_le hL1
      (zpow_le_one_of_nonpos₀ (by norm_num) (by omega : -(250 * (r : ℤ)) ≤ 0))
  have hi_le_Vpow : (i : ℝ) ≤ (tallHolderAspect q r) ^ (3 * ζ / 2 : ℝ) * (k : ℝ) := by
    have h1 : (i : ℝ) ≤ (tallHolderRank q (r + 1) k : ℝ) := by exact_mod_cast hi_top
    have h2 : (tallHolderRank q (r + 1) k : ℝ) =
        (tallHolderAspect q r) ^ (3 * ((2 : ℝ) ^ (-(250 : ℤ))) / 2 : ℝ) * (k : ℝ) := by
      rw [tallHolderRank, Nat.cast_mul, Nat.cast_pow, ← tallHolderAspect_mass, tallHolderAspect_step q hr,
        ← Real.rpow_mul (zero_le_one.trans hV1)]
      refine congrArg (fun e : ℝ => (tallHolderAspect q r) ^ e * (k : ℝ)) ?_
      ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hV1
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hζ.1 (by norm_num)) (by norm_num))) hkR.le)
  have hCountV : (tallHolderRank q r k : ℝ) = (tallHolderAspect q r) ^ (3 / 2 : ℝ) * (k : ℝ) := by
    rw [tallHolderRank, Nat.cast_mul, Nat.cast_pow, tallHolderAspect_mass]
  have hMrank_le_holder : M_rank ≤ tallHolderRank q r k :=
    tallDensityAuxiliaryRank_le_source hkPos hζPos hV1 hCountV hi_le_Vpow
  have hMrank_le_N : M_rank ≤ N := hMrank_le_holder.trans (tallHolderRank_le_outer hq_ge1 r k)
  have hL'_le_L : L' ≤ L :=
    (tallDensityRoundedAuxiliaryAspect_le_source hkPos hζPos hV1 hCountV hi_le_Vpow).trans hV_le_L
  have hL'_lower : L ^ (4 * S_in * tallRectangleChi / ζ : ℝ) ≤ L' :=
    tallDensityRoundedAuxiliaryAspect_lower hkPos hki hζPos hL1 hi_bot'
  have hL'_ge_C0 : C₀ ≤ L' := by
    have hExp : e_C0 ≤ 4 * S_in * tallRectangleChi / ζ := by
      rw [le_div_iff₀ hζPos]; have h := mul_le_mul_of_nonneg_left hζLt1.le he_C0.le; dsimp only [e_C0] at h ⊢; linarith only [h]
    exact hL_C0.trans ((Real.rpow_le_rpow_of_exponent_le hL1 hExp).trans hL'_lower)
  have hL'_ge1 : 1 ≤ L' := hC₀.trans hL'_ge_C0
  have hL'_count : ((m_fb + 2 : ℕ) : ℝ) = L' ^ (3 / 2 : ℝ) * (k : ℝ) := by
    rw [hm_eq, ← tallDensityRoundedAuxiliaryAspect_source_count hkPos]
  have hL'_aspect : ((m_fb + 2 : ℕ) : ℝ) / (k : ℝ) = L' ^ (3 / 2 : ℝ) := by
    rw [hL'_count, mul_div_cancel_right₀ _ hkR.ne']
  have hk_le_m2 : k ≤ m_fb + 2 := by omega
  have hM0_le_m1 : M₀ ≤ m_fb + 1 := by omega
  have hm2_le_kD : ((m_fb + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ (polyD : ℝ) := by
    rw [Real.rpow_natCast]
    exact (by exact_mod_cast (hm_eq ▸ hMrank_le_N) : ((m_fb + 2 : ℕ) : ℝ) ≤ (N : ℝ)).trans
      (by exact_mod_cast polyTallRank_le_pow hkPos)
  have hL'_le_kD : L' ≤ (k : ℝ) ^ (polyD : ℝ) := by
    rw [Real.rpow_natCast]
    refine hL'_le_L.trans ?_
    dsimp only [L]; rw [polyTallAspect_eq_pow]
    exact pow_le_pow_right₀ hk1 (by unfold polyD; omega)
  have hL'_le_m2 : L' ≤ ((m_fb + 2 : ℕ) : ℝ) := by
    rw [hL'_count]
    have h1 : L' ≤ L' ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL'_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    exact h1.trans (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hL'_ge1) _) hk1)
  have hi_le_ret : i ≤ ⌈(L' ^ ζ) ^ (3 / 2 : ℝ) * (k : ℝ)⌉₊ :=
    tallDensityRoundedAuxiliaryAspect_retained_count hkPos hki hζPos
  have hL2_aspect : (L ^ 2) ^ (4 * (S_in / 2) * tallRectangleChi / ζ) ≤ L' := by
    have hEq : (L ^ 2) ^ (4 * (S_in / 2) * tallRectangleChi / ζ) = L ^ (4 * S_in * tallRectangleChi / ζ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hL1)]
      refine congrArg (fun e : ℝ => L ^ e) ?_
      ring
    rw [hEq]; exact hL'_lower
  -- Unit time bounds for `τ`.
  obtain ⟨htTwo, hτBounds⟩ := tallHolderTime_unitTime_bounds' hr ht
  let τ := tallBridgeUnitTime (t / q_s ^ 2)
  have hτPos : 0 < (τ : ℝ) := by linarith only [hτBounds.1]
  have hτLt1 : (τ : ℝ) < 1 := by linarith only [hτBounds.2]
  have hBfbInv : B_fb⁻¹ ≤ 1 / 32 := by
    rw [one_div]; exact (inv_le_inv₀ (by linarith only [hB_fb32]) (by norm_num)).mpr hB_fb32
  have hτLo : B_fb⁻¹ ≤ (τ : ℝ) := hBfbInv.trans hτBounds.1
  have hτHi : (τ : ℝ) ≤ 1 - B_fb⁻¹ := hτBounds.2.trans (by linarith only [hBfbInv])
  -- Parabolic rescaling measure `μ_q` and exterior / open-ball block events.
  let T := onScaleTime k
  have hT : 0 < T := onScaleTime_pos hkPos
  let a := -2 * T
  let b := 2 * T
  have hab : a < b := by dsimp only [a, b]; linarith only [hT]
  let d := tallBridgeUnitScale k
  have hdPos : 0 < d := tallBridgeUnitScale_pos hkPos
  let μ_q := μ.map (parabolicRescale q_s)
  haveI : IsProbabilityMeasure μ_q := Measure.isProbabilityMeasure_map (measurable_parabolicRescale q_s).aemeasurable
  have hG_q : HasBrownianGibbs 1 μ_q := hG.parabolic_rescale hqPos
  let E_X := boundaryTallRectangleEvent N k 4 B L
  let E_Y := parabolicRescale q_s⁻¹ ⁻¹' E_X
  let H_Y := tallInnerLocationEvent k (m_fb + 1) B₂
  let F_phys (Z : Block (m_fb + 1)) : Ensemble := parabolicRescale q_s⁻¹ (liftTallBlock k (m_fb + 1) Z)
  have hF_phys_eval (Z : Block (m_fb + 1)) (j : Fin (m_fb + 2)) : F_phys Z j.val (t * T) = q_s * Z j τ := by
    simp only [F_phys, parabolicRescale_apply, inv_inv, inv_pow]
    rw [show (q_s ^ 2)⁻¹ * (t * T) = (t / q_s ^ 2) * T by ring, liftTallBlock_eval hkPos Z j (t / q_s ^ 2)]
  let G_open : Set (Block (m_fb + 1)) :=
    ⋃ Z₀ ∈ F_phys ⁻¹' tallDensityAt k N i L t β_out U₀,
      {Z : Block (m_fb + 1) | ∀ j : Fin i, |F_phys Z j.val (t * T) - F_phys Z₀ j.val (t * T)| < T ^ 2 * U₀}
  have hG_open_meas : MeasurableSet G_open := by
    apply IsOpen.measurableSet
    refine isOpen_biUnion fun Z₀ _ => ?_
    have hEq : {Z : Block (m_fb + 1) | ∀ j : Fin i, |F_phys Z j.val (t * T) - F_phys Z₀ j.val (t * T)| < T ^ 2 * U₀} =
        ⋂ j : Fin i, {Z : Block (m_fb + 1) | |q_s * Z ⟨j.val, j.isLt.trans (by omega)⟩ τ - F_phys Z₀ j.val (t * T)| < T ^ 2 * U₀} := by
      ext Z; simp only [mem_setOf_eq, mem_iInter]
      exact forall_congr' fun j => by rw [hF_phys_eval Z ⟨j.val, j.isLt.trans (by omega)⟩]
    rw [hEq]
    refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
    exact ((continuous_const.mul ((continuous_eval_const τ).comp (continuous_apply _))).sub continuous_const).abs
  have hG_open_sup : F_phys ⁻¹' tallDensityAt k N i L t β_out U₀ ⊆ G_open := fun Z₀ hZ₀ =>
    mem_biUnion hZ₀ fun _ => by rw [sub_self, abs_zero]; exact mul_pos (sq_pos_of_pos hT) (zero_lt_one.trans_le hU₀_1)
  have hG_open_sub : G_open ⊆ F_phys ⁻¹' tallDensityAt k N i L t β_out U := fun Z hZ => by
    rcases mem_iUnion₂.mp hZ with ⟨Z₀, hZ₀, hNear⟩
    exact tallDensityAt_perturbation' hkPos hki (hi_lt_Mrank.le.trans hMrank_le_N)
      (zero_le_one.trans hL1) hβ_out.1 hU₀_1 hZ₀ fun j hj => (hNear ⟨j, hj⟩).le
  let D_Y : Set Ensemble := extractBlock a b 0 (m_fb + 1) ⁻¹' G_open
  let D_X : Set Ensemble := parabolicRescale q_s ⁻¹' D_Y
  have hD_Y_meas : MeasurableSet D_Y := (measurable_extractBlock a b 0 (m_fb + 1)) hG_open_meas
  have hD_X_sub : D_X ⊆ tallDensityAt k N i L t β_out U := fun X hX => by
    refine (tallDensityAt_congr' fun j hj => ?_).mp (hG_open_sub hX)
    simp only [F_phys, parabolicRescale_apply, inv_inv, inv_pow]
    have hArg : (q_s ^ 2)⁻¹ * (t * T) = (t / q_s ^ 2) * T := by ring
    have hBack : q_s ^ 2 * ((t / q_s ^ 2) * T) = t * T := by field_simp [hqPos.ne']
    rw [hArg, liftTallBlock_extractBlock_eval' hkPos (parabolicRescale q_s X) (by omega) htTwo,
      parabolicRescale_apply, ← mul_assoc, mul_inv_cancel₀ hqPos.ne', one_mul, hBack]
  -- Step A: Push forward to `μ_q` and split on `H_Y`.
  have hE_X_pre : parabolicRescale q_s ⁻¹' E_Y = E_X := by
    ext X; simp only [E_Y, mem_preimage, parabolicRescale_inv_left' hqPos.ne']
  have hE_X_meas : MeasurableSet[exteriorSigma 0 (N - 1) (-4 * T) (4 * T)] E_X := by
    have hNsub : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
    simpa only [E_X, hNsub] using measurableSet_boundaryTallRectangle_exterior (N - 1) k (A := 4) (B := B) (L := L) (by norm_num)
  have hE_Y_ext : MeasurableSet[exteriorSigma 0 (m_fb + 1) a b] E_Y := by
    have hLe : exteriorSigma 0 (N - 1) (-4 * T) (4 * T) ≤ exteriorSigma 0 (m_fb + 1) (q_s ^ 2 * a) (q_s ^ 2 * b) := by
      rw [show q_s ^ 2 * a = -A_in * T by dsimp only [a]; rw [hqSq]; ring,
        show q_s ^ 2 * b = A_in * T by dsimp only [b]; rw [hqSq]; ring]
      exact outerExterior_le_inner_general' hkPos (by omega) hA_in.2.le
    exact measurable_parabolicRescale_inv_exterior' hqPos a b (m_fb + 1) (hLe E_X hE_X_meas)
  have hH_Y_ext : MeasurableSet[exteriorSigma 0 (m_fb + 1) a b] H_Y := measurableSet_tallInnerLocationEvent k (m_fb + 1) B₂
  have hEH_ext : MeasurableSet[exteriorSigma 0 (m_fb + 1) a b] (E_Y ∩ H_Y) := hE_Y_ext.inter hH_Y_ext
  have hE_Y_meas : MeasurableSet E_Y := exteriorSigma_le 0 (m_fb + 1) a b E_Y hE_Y_ext
  have hH_Y_meas : MeasurableSet H_Y := exteriorSigma_le 0 (m_fb + 1) a b H_Y hH_Y_ext
  have hStepA : μ (E_X \ tallDensityAt k N i L t β_out U) ≤ μ_q (E_Y \ H_Y) + μ_q ((E_Y ∩ H_Y) \ D_Y) := by
    have h1 : μ (E_X \ tallDensityAt k N i L t β_out U) ≤ μ (E_X \ D_X) := measure_mono (diff_subset_diff_right hD_X_sub)
    have h2 : μ (E_X \ D_X) = μ_q (E_Y \ D_Y) := by
      rw [Measure.map_apply (measurable_parabolicRescale q_s) (hE_Y_meas.diff hD_Y_meas), preimage_diff, hE_X_pre]
    have hSub : E_Y \ D_Y ⊆ (E_Y \ H_Y) ∪ ((E_Y ∩ H_Y) \ D_Y) := by
      rintro Y ⟨hE, hD⟩
      by_cases hH : Y ∈ H_Y
      · exact Or.inr ⟨⟨hE, hH⟩, hD⟩
      · exact Or.inl ⟨hE, hH⟩
    exact h1.trans (h2.trans_le ((measure_mono hSub).trans (measure_union_le _ _)))
  -- Step B: Bound `μ_q (E_Y \ H_Y)` by `hCompK`.
  have hStepB : μ_q (E_Y \ H_Y) ≤ ENNReal.ofReal (M_loc * Real.exp (-c_loc * (Real.log (k : ℝ)) ^ 2)) := by
    rw [Measure.map_apply (measurable_parabolicRescale q_s) (hE_Y_meas.diff hH_Y_meas), preimage_diff, hE_X_pre]
    refine (measure_mono ?_).trans hCompK
    rintro X ⟨hEX, hNotH⟩
    refine ⟨hEX, fun hComp => hNotH ?_⟩
    have hPath1 : X ∈ tallPathLocationEvent k (m_fb + 2) (q_s ^ 2 * 2) B₁ := by
      rw [hqA_in]
      exact tallPathLocationEvent_mono_time' hA_in.2.le (tallPathLocationEvent_mono_rank (by omega : m_fb + 2 ≤ N) hComp.2)
    have hPath2 := tallPathLocationEvent_mono_B' (by positivity : 0 < q_s * B₁)
      (show q_s * B₁ ≤ B₂ by dsimp only [B₂]; nlinarith only [hq2, hB₁])
      (tallPathLocationEvent_brownian_rescale hq1 (zero_le_one.trans hB₁) hPath1)
    intro j hj s hs
    apply hPath2 j hj s
    rcases mem_insert_iff.mp hs with rfl | hS
    · exact ⟨by linarith only [hT], by linarith only [hT]⟩
    · rw [mem_singleton_iff.mp hS]; exact ⟨by linarith only [hT], by linarith only [hT]⟩
  -- Step C & D: Gibbs conditional integration on `E_Y ∩ H_Y` with `D = polyD`.
  let J_ice := tallInitialCouplingBlockEvent k (m_fb + 1) (L ^ 2) (polyD : ℝ) B₂ β_in R_ice (S_in / 2)
  have hJ_ice_meas : MeasurableSet J_ice := measurableSet_tallInitialCouplingBlockEvent ..
  let c_err := ENNReal.ofReal (C_cor * Real.exp (-(1 / 5) * ((m_fb + 2 : ℕ) : ℝ))) +
    2 * ENNReal.ofReal (Real.exp (-(10 ^ 2 / 96 : ℝ) * Real.log ((m_fb + 2 : ℕ) : ℝ) ^ 2))
  have hPointwise : ∀ᵐ Y ∂μ_q.restrict (E_Y ∩ H_Y),
      avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y G_openᶜ ≤
        ((3 : ℝ≥0∞) ^ (250 : ℕ) + 1) * avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y J_iceᶜ + c_err := by
    filter_upwards [ae_restrict_of_ae hG_q.2.1, ae_restrict_mem (exteriorSigma_le 0 (m_fb + 1) a b _ hEH_ext)] with Y hOrd hYEH
    let x_Y (j : Fin (m_fb + 2)) := Y j.val a / d
    let y_Y (j : Fin (m_fb + 2)) := Y j.val b / d
    let f_Y : UnitPath := d⁻¹ • (Y (m_fb + 2)).comp (physicalTime a b)
    let P_Y := normalizedRestriction (independentUnitBridges x_Y y_Y)
      (unitBridgeAvoidanceEvent (fun u => (f_Y u : EReal)) (fun _ => ⊤))
    have hx_Y : StrictAnti x_Y := Fin.strictAnti_iff_succ_lt.mpr fun j => by
      simpa only [x_Y, Fin.val_succ, Fin.coe_castSucc, div_lt_div_iff_of_pos_right hdPos] using hOrd j.val a
    have hy_Y : StrictAnti y_Y := Fin.strictAnti_iff_succ_lt.mpr fun j => by
      simpa only [y_Y, Fin.val_succ, Fin.coe_castSucc, div_lt_div_iff_of_pos_right hdPos] using hOrd j.val b
    have hP_pos : 0 < independentUnitBridges x_Y y_Y (unitBridgeAvoidanceEvent (fun u => (f_Y u : EReal)) (fun _ => ⊤)) := by
      have h := normalizedTopBridge_pos hab 0 (m_fb + 1) Y (blockBridgeMeasure_acceptance_pos zero_lt_one hab 0 (m_fb + 1) Y hOrd)
      have hD : Real.sqrt (b - a) = d :=
        congrArg Real.sqrt (show b - a = 4 * T from by dsimp only [a, b]; ring)
      have hEnd (s : ℝ) : normalizedEndpoint a b 0 s (m_fb + 1) Y = fun j => Y j.val s / d := by
        funext j; simp only [normalizedEndpoint, sub_zero, hD]
      have hFl : normalizedFloor a b 0 (m_fb + 1) Y = fun u => (f_Y u : EReal) := by
        funext u; simp only [normalizedFloor, sub_zero, hD, f_Y, ContinuousMap.smul_apply,
          smul_eq_mul, ContinuousMap.comp_apply, div_eq_inv_mul]
      simpa only [hEnd a, hEnd b, hFl] using h
    have hLawY : P_Y.map (scaleBridgeFamily d) = avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y :=
      tallAvoidanceBlockMeasure_eq_scaled_unitLaw hkPos (m_fb + 1) Y
    have hUnitFailure : P_Y (tallUnitInitialCouplingEvent k (m_fb + 1) (L ^ 2) (polyD : ℝ) B₂ β_in R_ice (S_in / 2) d)ᶜ =
        avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y J_iceᶜ :=
      tallInitialCouplingBlockEvent_unit_failure hkPos (m_fb + 1) Y (L ^ 2) (polyD : ℝ) B₂ β_in R_ice (S_in / 2)
    let scale := (k : ℝ) ^ (-(1 / 2 : ℝ))
    have hScaleEq : scale = (tallBridgeHeightScale k)⁻¹ := by
      dsimp only [scale]; rw [Real.rpow_neg hkR.le, ← Real.sqrt_eq_rpow, ← tallBridgeHeightScale_sq hkPos,
        Real.sqrt_sq (tallBridgeHeightScale_pos hkPos).le]
    have hScalePos : 0 < scale := by rw [hScaleEq]; exact inv_pos.mpr (tallBridgeHeightScale_pos hkPos)
    have hScale2 : 2 * scale = d / T ^ 2 := by
      rw [hScaleEq, tallBridgeHeightScale]; dsimp only [d, T]; field_simp [hdPos.ne', hT.ne']
    let δ := (B₂ / 2) / scale
    have hδScale : scale * δ = B₂ / 2 := mul_div_cancel₀ _ hScalePos.ne'
    have h2δScale : 2 * (scale * δ) = B₂ := by rw [hδScale]; ring
    let x'_Y (j : Fin (m_fb + 2)) := x_Y j + (-δ)
    let y'_Y (j : Fin (m_fb + 2)) := y_Y j + (-δ)
    have hx'_Y : StrictAnti x'_Y := fun _ _ h => add_lt_add_left (hx_Y h) _
    have hy'_Y : StrictAnti y'_Y := fun _ _ h => add_lt_add_left (hy_Y h) _
    have hEndShift (s : ℝ) (hs : s ∈ onScaleEndpoints k 2) (j : Fin (m_fb + 2)) :
        scale * (Y j.val s / d + (-δ)) ∈
          Icc (-B_fb - B_fb * (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ))
            (B_fb - (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B_fb) ∧
        scale * (Y j.val s / d + (-δ)) ≤ 0 := by
      have hLoc := hYEH.2 j.val j.isLt s hs
      have hVal : scale * (Y j.val s / d) = Y j.val s / (2 * T ^ 2) := by
        rw [hScaleEq, ← div_eq_inv_mul]; exact tallBridge_normalized_endpoint hkPos (Y j.val s)
      have hR_eq : onScaleRankHeight j.val / T ^ 2 = (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [onScaleRankHeight, onScaleTime_sq, Real.div_rpow (add_nonneg (Nat.cast_nonneg _) zero_le_one) hkR.le]
      have h2T2 : 0 < 2 * T ^ 2 := mul_pos two_pos (sq_pos_of_pos hT)
      have hLo := (div_le_div_iff_of_pos_right h2T2).mpr hLoc.1
      have hHi := (div_le_div_iff_of_pos_right h2T2).mpr hLoc.2
      have hTn : onScaleTime k ≠ 0 := hT.ne'
      have hLo' : -B₂ / 2 * (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) - B₂ / 2 ≤ Y j.val s / (2 * T ^ 2) :=
        (le_of_eq (by rw [← hR_eq]; dsimp only [T]; field_simp [hTn])).trans hLo
      have hHi' : Y j.val s / (2 * T ^ 2) ≤ B₂ / 2 - (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B_fb :=
        hHi.trans (le_of_eq (by rw [← hR_eq]; dsimp only [B_fb, T]; field_simp [hTn, (zero_lt_one.trans_le hB₂).ne']))
      rw [show scale * (Y j.val s / d + (-δ)) = Y j.val s / (2 * T ^ 2) - B₂ / 2 by rw [mul_add, hVal, mul_neg, hδScale]; ring]
      have hRnn : 0 ≤ (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hkR.le) _
      have hDivNN : 0 ≤ (((j.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B_fb := div_nonneg hRnn (by linarith only [hB_fb5])
      exact ⟨⟨by dsimp only [B_fb]; nlinarith only [hLo', hB₂, hRnn], by dsimp only [B_fb]; linarith only [hHi', hB₂]⟩,
        by linarith only [hHi', hDivNN]⟩
    obtain ⟨ν₀, r₀, hInt₀, hν₀, hFin₀, hMass₀, hr₀Bnd, hr₀Supp, hLoc₀, _, _, hFree₀⟩ :=
      hCor113 k hkKfb m_fb hk_le_m2 hm2_le_kD L' hL'_ge1 hL'_le_m2 hL'_aspect 3 le_rfl
        hx'_Y hy'_Y (fun j => ⟨(hEndShift a (mem_insert _ _) j).1, (hEndShift b (mem_insert_of_mem _ (mem_singleton _)) j).1⟩)
        ⟨(hEndShift a (mem_insert _ _) 0).2, (hEndShift b (mem_insert_of_mem _ (mem_singleton _)) 0).2⟩ τ hτPos hτLt1 hτLo hτHi
    letI : IsFiniteMeasure ν₀ := hFin₀
    have hMass₀_pos : 0 < ν₀.real univ := by rw [hMass₀]; exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hkR
    have hSupp₀ : ν₀ (Icc (-R_fb * L') (R_fb * L' ^ (3 / 4 : ℝ)))ᶜ = 0 := density_support_zero hν₀ hr₀Supp
    let φ_Y (z : ℝ) := 2 * z + B₂
    let φ_X (z : ℝ) := (2 * q_s) * z + q_s * B₂
    let ν_Y := ν₀.map φ_Y
    let ν_X := ν₀.map φ_X
    let ρ_X (w : ℝ) := (2 * q_s)⁻¹ * r₀ ((w - q_s * B₂) / (2 * q_s))
    haveI : IsFiniteMeasure ν_Y := Measure.isFiniteMeasure_map ν₀ _
    haveI : IsFiniteMeasure ν_X := Measure.isFiniteMeasure_map ν₀ _
    have hν_X_dens : ν_X = volume.withDensity (fun w => ENNReal.ofReal (ρ_X w)) := by
      dsimp only [ν_X, φ_X, ρ_X]; rw [hν₀, withDensity_map_affine' (by positivity : 0 < 2 * q_s) (q_s * B₂) r₀]
    have hInt_X : Integrable ρ_X volume := integrable_comp_affine' (by positivity : 0 < 2 * q_s) (q_s * B₂) hInt₀
    have hMass_X : ν_X.real univ = ((m_fb + 2 : ℕ) : ℝ) / (k : ℝ) := by
      have hφM : Measurable φ_X := (measurable_const.mul measurable_id).add measurable_const
      rw [show ν_X = ν₀.map φ_X from rfl, map_measureReal_apply hφM MeasurableSet.univ, preimage_univ, hMass₀]
    have hLoc_Y (l : ℤ) : finiteClassicalLocation ν_Y (m_fb + 2) l =
        (2 : EReal) * finiteClassicalLocation ν₀ (m_fb + 2) l + (B₂ : EReal) :=
      finiteClassicalLocation_map_affine' hSupp₀ hMass₀_pos (by norm_num) B₂ (Nat.succ_pos _) l
    have hLoc_X (l : ℤ) : finiteClassicalLocation ν_X (m_fb + 2) l =
        (2 * q_s : EReal) * finiteClassicalLocation ν₀ (m_fb + 2) l + ((q_s * B₂ : ℝ) : EReal) :=
      finiteClassicalLocation_map_affine' hSupp₀ hMass₀_pos (by positivity) (q_s * B₂) (Nat.succ_pos _) l
    have hLoc_XY (l : ℤ) : finiteClassicalLocation ν_X (m_fb + 2) l = (q_s : EReal) * finiteClassicalLocation ν_Y (m_fb + 2) l := by
      rw [hLoc_X l, hLoc_Y l, ereal_mul_add_coe_of_pos' hqPos, ← mul_assoc]
      rw [mul_comm (2 : EReal) (q_s : EReal), mul_assoc]
    have hρ_X_bnd (w : ℝ) : 0 ≤ ρ_X w ∧ ρ_X w ≤ D_dens * (max 1 (-w)) ^ (3 / 4 : ℝ) := by
      let x := (w - q_s * B₂) / (2 * q_s)
      have h0 := hr₀Bnd x
      refine ⟨mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le hqPos.le)) h0.1, ?_⟩
      have hInvLe : (2 * q_s)⁻¹ ≤ 1 := by rw [inv_le_one₀ (mul_pos two_pos hqPos)]; linarith only [hq1]
      have hMax : max 1 (-x) ≤ (1 + B₂) * max 1 (-w) := by
        apply max_le
        · exact one_le_mul_of_one_le_of_one_le (by linarith only [hB₂]) (le_max_left 1 (-w))
        · rw [show -x = (-w + q_s * B₂) / (2 * q_s) by dsimp only [x]; ring, div_le_iff₀ (mul_pos two_pos hqPos)]
          have hqB : q_s * B₂ ≤ (2 * q_s) * B₂ := by nlinarith only [hqPos, hB₂]
          nlinarith only [le_max_right (1 : ℝ) (-w), le_max_left (1 : ℝ) (-w), hq1, hqB, hB₂]
      have hRpow : (max 1 (-x)) ^ (3 / 4 : ℝ) ≤ (1 + B₂) * (max 1 (-w)) ^ (3 / 4 : ℝ) := by
        refine (Real.rpow_le_rpow (zero_le_one.trans (le_max_left ..)) hMax (by norm_num)).trans ?_
        rw [Real.mul_rpow (by linarith only [hB₂]) (zero_le_one.trans (le_max_left ..))]
        have hP1 : (1 + B₂) ^ (3 / 4 : ℝ) ≤ 1 + B₂ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hB₂] : 1 ≤ 1 + B₂) (by norm_num : (3 / 4 : ℝ) ≤ 1)
        exact mul_le_mul_of_nonneg_right hP1 (Real.rpow_nonneg (zero_le_one.trans (le_max_left ..)) _)
      refine ((mul_le_of_le_one_left h0.1 hInvLe).trans (h0.2.trans (mul_le_mul_of_nonneg_left hRpow (by linarith only [hR_fb])))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [D_dens]; nlinarith only [hR_fb, hB₂])
        (Real.rpow_nonneg (zero_le_one.trans (le_max_left ..)) _)
    have hρ_X_supp (w : ℝ) (hw : w ∉ Icc (-U₀ * L) (U₀ * L ^ (3 / 4 : ℝ))) : ρ_X w = 0 := by
      suffices h : (w - q_s * B₂) / (2 * q_s) ∉ Icc (-R_fb * L') (R_fb * L' ^ (3 / 4 : ℝ)) by
        dsimp only [ρ_X]; rw [hr₀Supp _ h, mul_zero]
      intro hIn; apply hw
      have hLo := (le_div_iff₀ (mul_pos two_pos hqPos)).mp hIn.1
      have hHi := (div_le_iff₀ (mul_pos two_pos hqPos)).mp hIn.2
      have hL34 := Real.rpow_le_rpow (zero_le_one.trans hL'_ge1) hL'_le_L (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hL34_1 : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      constructor
      · have h4R : 4 * R_fb ≤ U₀ := by linarith only [hU₀_RB, hB₂]
        have h1 : -U₀ * L ≤ -4 * R_fb * L := by nlinarith only [h4R, hL1]
        have h2a := mul_le_mul_of_nonneg_left (by linarith only [hq2] : 2 * q_s ≤ 4) (mul_nonneg (by linarith only [hR_fb]) (zero_le_one.trans hL'_ge1))
        have h2b := mul_le_mul_of_nonneg_left hL'_le_L (by linarith only [hR_fb] : 0 ≤ R_fb)
        nlinarith only [h1, h2a, h2b, hLo, hqPos, hB₂]
      · have h1a := mul_le_mul_of_nonneg_left (by linarith only [hq2] : 2 * q_s ≤ 4)
          (mul_nonneg (by linarith only [hR_fb]) (Real.rpow_nonneg (zero_le_one.trans hL'_ge1) (3 / 4 : ℝ)))
        have h1b := mul_le_mul_of_nonneg_left hL34 (by linarith only [hR_fb] : 0 ≤ R_fb)
        have h1c : q_s * B₂ ≤ 4 * B₂ * L ^ (3 / 4 : ℝ) :=
          (by nlinarith only [hq2, hB₂] : q_s * B₂ ≤ 4 * B₂).trans (le_mul_of_one_le_right (by linarith only [hB₂]) hL34_1)
        exact (by linarith only [hHi, h1a, h1b, h1c] : w ≤ 4 * (R_fb + B₂) * L ^ (3 / 4 : ℝ)).trans
          (mul_le_mul_of_nonneg_right hU₀_RB (zero_le_one.trans hL34_1))
    have hRank_X : ((-D_dens * (((i + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (2 / 3 : ℝ) - D_dens : ℝ) : EReal) ≤
        finiteClassicalLocation ν_X (m_fb + 2) (i + 1 : ℕ) := by
      have hPadLe : ⌊Real.log ((m_fb + 2 : ℕ) : ℝ) ^ 6⌋₊ ≤ k :=
        (Nat.floor_mono (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m_fb + 2 by omega)))
          (Real.log_le_log (by exact_mod_cast (show 0 < m_fb + 2 by omega)) (by exact_mod_cast (by omega : m_fb + 2 ≤ N))) 6)).trans hFloorLog
      have hL0 := (hLoc₀ ((i + 1 : ℕ) : ℤ) (by omega) (by omega)).1
      rw [hLoc_X ((i + 1 : ℕ) : ℤ)]
      refine le_trans ?_ ((ereal_add_le_add_coe' _ _ (q_s * B₂)).mpr ((ereal_mul_le_iff_of_pos' (mul_pos two_pos hqPos) _ _).mpr hL0))
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; simp only [Int.cast_natCast]
      have hRnn : 0 ≤ (((i + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hkR.le) _
      have h2qR : 2 * q_s * R_fb ≤ D_dens := (by nlinarith only [hq2, hR_fb] : 2 * q_s * R_fb ≤ 4 * R_fb).trans (by dsimp only [D_dens]; nlinarith only [hR_fb, hB₂])
      linarith only [mul_le_mul_of_nonneg_right h2qR hRnn, h2qR, mul_nonneg hqPos.le (zero_le_one.trans hB₂)]
    let pad (j : ℕ) := ⌈U₀ * Real.log (N : ℝ) * max (Real.sqrt ((j : ℝ) + 1)) (Real.sqrt (k : ℝ))⌉₊
    let d_fb (j : ℕ) := ⌈10 * Real.log ((m_fb + 2 : ℕ) : ℝ) * Real.sqrt (max ((j : ℝ) + 1) (k : ℝ))⌉₊
    have hd_fb_le_pad (j : ℕ) : d_fb j ≤ pad j := by
      apply Nat.ceil_mono
      have hSqrtMax : Real.sqrt (max ((j : ℝ) + 1) (k : ℝ)) = max (Real.sqrt ((j : ℝ) + 1)) (Real.sqrt (k : ℝ)) := by
        rcases le_total ((j : ℝ) + 1) (k : ℝ) with h | h
        · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h)]
        · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h)]
      rw [hSqrtMax]
      have hLogLe := Real.log_le_log
        (show (0 : ℝ) < ((m_fb + 2 : ℕ) : ℝ) by exact_mod_cast (show 0 < m_fb + 2 by omega))
        (show ((m_fb + 2 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : m_fb + 2 ≤ N))
      exact mul_le_mul_of_nonneg_right (mul_le_mul hU₀_10 hLogLe (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m_fb + 2 by omega))) (by linarith only [hU₀_10]))
        ((Real.sqrt_nonneg _).trans (le_max_left ..))
    have hErr_le : q_s * (L' ^ ζ) ^ β_out ≤ U₀ * ((i : ℝ) / (k : ℝ)) ^ (2 * β_out / 3 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (tallDensityRoundedAuxiliaryAspect_error hkPos hki hζPos hζLt1.le (hβ_out.2.trans (by norm_num))) hqPos.le
      have hPnn : 0 ≤ ((i : ℝ) / (k : ℝ)) ^ (2 * β_out / 3 : ℝ) :=
        Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg i) hkR.le) _
      exact h1.trans ((by nlinarith only [hq2, hPnn] : q_s * (2 * ((i : ℝ) / (k : ℝ)) ^ (2 * β_out / 3 : ℝ)) ≤ 4 * _).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hU₀_10]) hPnn))
    have hEval_X (p : Block (m_fb + 1)) (j : Fin (m_fb + 2)) (_hj : j.val < i) :
        F_phys (scaleBridgeFamily d p) j.val (t * T) / T ^ 2 = (q_s * (d / T ^ 2)) * p j τ := by
      rw [hF_phys_eval (scaleBridgeFamily d p) j]; simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul]; ring
    have hG_to_P : avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y G_openᶜ ≤
        P_Y ((fun p => F_phys (scaleBridgeFamily d p)) ⁻¹' tallDensityAt k N i L t β_out U₀)ᶜ := by
      rw [← hLawY, Measure.map_apply (continuous_scaleBridgeFamily d).measurable hG_open_meas.compl]
      apply measure_mono
      intro p hp ht
      exact hp (hG_open_sup ht)
    have hP_to_Q : P_Y ((fun p => F_phys (scaleBridgeFamily d p)) ⁻¹' tallDensityAt k N i L t β_out U₀)ᶜ ≤
        P_Y (finiteBridgeQuantileEvent (m_fb + 1) ⌈(L' ^ ζ) ^ (3 / 2 : ℝ) * (k : ℝ)⌉₊ τ
          (d / T ^ 2) (finiteClassicalLocation ν_Y (m_fb + 2)) pad ((L' ^ ζ) ^ β_out))ᶜ := by
      refine (measure_tallDensityAt_failure_of_unitBridgeQuantiles
        hkPos hki (by omega : i < m_fb + 2) (by omega : i ≤ (m_fb + 1) + 1)
        hD_dens hU₀_D hν_X_dens hMass_X hInt_X hρ_X_supp hρ_X_bnd hRank_X hEval_X hErr_le P_Y).trans ?_
      change P_Y (finiteBridgeQuantileEvent (m_fb + 1) i τ (q_s * (d / T ^ 2))
        (finiteClassicalLocation ν_X (m_fb + 2)) pad (q_s * (L' ^ ζ) ^ β_out))ᶜ ≤ _
      rw [show finiteClassicalLocation ν_X (m_fb + 2) = fun j => (q_s : EReal) * finiteClassicalLocation ν_Y (m_fb + 2) j from funext hLoc_XY,
        finiteBridgeQuantileEvent_scale' hqPos]
      exact measure_mono (compl_subset_compl.mpr (finiteBridgeQuantileEvent_mono_rank' hi_le_ret τ (d / T ^ 2) _ pad _))
    have hCor1211_inst := hCor1211 L' hL'_ge_C0 k (m_fb + 1) hkPos hM0_le_m1 hL'_count
      (L ^ 2) (polyD : ℝ) (S_in / 2) (one_le_pow₀ hL1) hDpolyPos.le hL'_le_kD hL2_aspect
      (by linarith only [hS_in]) hx_Y hy_Y f_Y hP_pos τ (finiteClassicalLocation ν_Y (m_fb + 2)) pad
    have hFree_transfer :
        freeOrderedBridgeMeasure x_Y y_Y
          (finiteBridgeQuantileEvent (m_fb + 1) ⌈(L' ^ ζ) ^ (3 / 2 : ℝ) * (k : ℝ)⌉₊ τ
            (d / T ^ 2) (finiteClassicalLocation ν_Y (m_fb + 2)) pad 0)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(10 ^ 2 / 96 : ℝ) * Real.log ((m_fb + 2 : ℕ) : ℝ) ^ 2)) := by
      let S_sh := unitBlockChordShift (n := m_fb + 2) (unitChord (-δ) (-δ))
      have hAnti_Y : Antitone (finiteClassicalLocation ν_Y (m_fb + 2)) := by
        have hMapM : Measurable φ_Y := (measurable_const.mul measurable_id).add measurable_const
        have hSuppY : ν_Y (Icc (2 * (-R_fb * L') + B₂) (2 * (R_fb * L' ^ (3 / 4 : ℝ)) + B₂))ᶜ = 0 := by
          rw [show ν_Y = ν₀.map φ_Y from rfl, Measure.map_apply hMapM measurableSet_Icc.compl]
          have hPre : φ_Y ⁻¹' (Icc (2 * (-R_fb * L') + B₂) (2 * (R_fb * L' ^ (3 / 4 : ℝ)) + B₂))ᶜ =
              (Icc (-R_fb * L') (R_fb * L' ^ (3 / 4 : ℝ)))ᶜ := by
            ext z; simp only [mem_preimage, mem_compl_iff, mem_Icc, φ_Y]
            constructor <;> intro h hIn <;> apply h <;> constructor <;> linarith only [hIn.1, hIn.2]
          rwa [hPre]
        have hMassY : 0 < ν_Y.real univ := by
          rwa [show ν_Y.real univ = ν₀.real univ from by rw [map_measureReal_apply hMapM MeasurableSet.univ, preimage_univ]]
        exact finiteClassicalLocation_antitone_of_compact_support (Nat.succ_pos _) hMassY hSuppY
      have hSub1 := (finiteBridgeQuantileEvent_full_subset (m := m_fb + 1) (retained := ⌈(L' ^ ζ) ^ (3 / 2 : ℝ) * (k : ℝ)⌉₊) τ (d / T ^ 2)
        (finiteClassicalLocation ν_Y (m_fb + 2)) d_fb 0).trans (finiteBridgeQuantileEvent_mono_padding' hAnti_Y fun j _ => hd_fb_le_pad j)
      have hPreEq : S_sh ⁻¹' finiteBridgeQuantileEvent (m_fb + 1) (m_fb + 2) τ scale (finiteClassicalLocation ν₀ (m_fb + 2)) d_fb 0 =
          finiteBridgeQuantileEvent (m_fb + 1) (m_fb + 2) τ (d / T ^ 2) (finiteClassicalLocation ν_Y (m_fb + 2)) d_fb 0 := by
        rw [← hScale2, show finiteClassicalLocation ν_Y (m_fb + 2) = fun l => (2 : EReal) * finiteClassicalLocation ν₀ (m_fb + 2) l + (B₂ : EReal) from funext hLoc_Y]
        exact finiteBridgeQuantileEvent_preimage_chordShift_scale' (by norm_num) h2δScale _ _
      refine (measure_mono (compl_subset_compl.mpr hSub1)).trans ?_
      rw [← hPreEq, ← preimage_compl, ← Measure.map_apply (continuous_unitBlockChordShift _).measurable
        (isClosed_finiteBridgeQuantileEvent ..).measurableSet.compl, freeOrderedBridgeMeasure_map_chordShift]
      exact hFree₀
    refine (hG_to_P.trans (hP_to_Q.trans hCor1211_inst)).trans ?_
    rw [hUnitFailure, add_assoc]
    exact add_le_add_right (add_le_add_right (mul_le_mul_right hFree_transfer 2) _) _
  -- Step E: Integrate pointwise bound over `E_Y ∩ H_Y` and pull ICE failure back to `μ`.
  have hStepC : μ_q ((E_Y ∩ H_Y) \ D_Y) ≤
      ((3 : ℝ≥0∞) ^ (250 : ℕ) + 1) * μ_q ((E_Y ∩ H_Y) \ extractBlock a b 0 (m_fb + 1) ⁻¹' J_ice) + c_err := by
    have hLhs : μ_q ((E_Y ∩ H_Y) \ D_Y) = ∫⁻ Y in E_Y ∩ H_Y, avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y G_openᶜ ∂μ_q :=
      ((hG_q.2.2 a b 0 (m_fb + 1) hab).2 G_openᶜ hG_open_meas.compl).2 (E_Y ∩ H_Y) hEH_ext
    have hRhsIce : ∫⁻ Y in E_Y ∩ H_Y, avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y J_iceᶜ ∂μ_q =
        μ_q ((E_Y ∩ H_Y) \ extractBlock a b 0 (m_fb + 1) ⁻¹' J_ice) :=
      (((hG_q.2.2 a b 0 (m_fb + 1) hab).2 J_iceᶜ hJ_ice_meas.compl).2 (E_Y ∩ H_Y) hEH_ext).symm
    have hMeasIce : Measurable (fun Y => avoidanceBlockMeasure 1 a b 0 (m_fb + 1) Y J_iceᶜ) :=
      (((hG_q.2.2 a b 0 (m_fb + 1) hab).2 J_iceᶜ hJ_ice_meas.compl).1).mono (exteriorSigma_le 0 (m_fb + 1) a b) le_rfl
    rw [hLhs]
    refine (lintegral_mono_ae hPointwise).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hMeasIce, hRhsIce, lintegral_const, Measure.restrict_apply_univ]
    exact add_le_add_right (mul_le_of_le_one_right bot_le prob_le_one) _
  have hIceBound : μ_q ((E_Y ∩ H_Y) \ extractBlock a b 0 (m_fb + 1) ⁻¹' J_ice) ≤
      ENNReal.ofReal (M_H * Real.exp (-c_H * (Real.log (k : ℝ)) ^ 2)) +
      ENNReal.ofReal (M_loc * Real.exp (-c_loc * (Real.log (k : ℝ)) ^ 2)) := by
    rw [← tallInitialCouplingEvent_eq_preimage hkPos (L ^ 2) (polyD : ℝ) B₂ β_in R_ice (S_in / 2)]
    rw [Measure.map_apply (measurable_parabolicRescale q_s)
      ((hE_Y_meas.inter hH_Y_meas).diff (isClosed_tallInitialCouplingEvent ..).measurableSet)]
    have hSub : parabolicRescale q_s ⁻¹' ((E_Y ∩ H_Y) \
        tallInitialCouplingEvent k (m_fb + 2) (L ^ 2) (polyD : ℝ) 2 B₂ β_in R_ice (S_in / 2)) ⊆
        (E_X \ polyHolderIterationEvent k r R) ∪ (E_X \ completeTallRectangleEvent N k 4 B₁ L) := by
      rintro X ⟨⟨hEX', _⟩, hNotIce⟩
      have hEX : X ∈ E_X := by simpa only [E_Y, mem_preimage, parabolicRescale_inv_left' hqPos.ne'] using hEX'
      by_cases hH : X ∈ polyHolderIterationEvent k r R
      · right; refine ⟨hEX, fun hComp => hNotIce ?_⟩
        have hIceX : X ∈ tallInitialCouplingEvent k (m_fb + 2) L (polyD : ℝ) (q_s ^ 2 * 2) B₁ β_in R S_in := by
          rw [hqA_in]
          exact ⟨tallImprovedHolderEvent_mono_rank (by omega : m_fb + 2 ≤ tallHolderRank q r k) hH,
            tallPathLocationEvent_mono_time' hA_in.2.le (tallPathLocationEvent_mono_rank (by omega : m_fb + 2 ≤ N) hComp.2)⟩
        exact tallInitialCouplingEvent_mono_B' (by positivity : 0 < q_s * B₁)
          (show q_s * B₁ ≤ B₂ by dsimp only [B₂]; nlinarith only [hq2, hB₁])
          (hRescale L hLC_res q_s 2 B₁ (polyD : ℝ) β_in R S_in hq1 hq2 le_rfl (zero_le_one.trans hB₁) hR k (m_fb + 2) X hIceX)
      · exact Or.inl ⟨hEX, hH⟩
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hHoldK hCompK))
  -- Step F: Combine all four exponential terms.
  have hExpMono (u : ℝ) (hu : c_out ≤ u) :
      Real.exp (-u * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (sq_nonneg _))
  have hExpH := hExpMono c_H (min_le_left _ _)
  have hExpL := hExpMono c_loc ((min_le_right _ _).trans (min_le_left _ _))
  have hExp1 := hExpMono 1 ((min_le_right _ _).trans (min_le_right _ _))
  have hGauss : Real.exp (-(1 / 5) * ((m_fb + 2 : ℕ) : ℝ)) ≤ Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2) :=
    (hRankExp (m_fb + 2) hk_le_m2).trans hExp1
  have hFreeExp : Real.exp (-(10 ^ 2 / 96 : ℝ) * Real.log ((m_fb + 2 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2) := by
    have hSqLe := pow_le_pow_left₀ (Real.log_nonneg hk1)
      (Real.log_le_log hkR (show (k : ℝ) ≤ ((m_fb + 2 : ℕ) : ℝ) by exact_mod_cast hk_le_m2)) 2
    exact (Real.exp_le_exp.mpr (by nlinarith only [hSqLe, sq_nonneg (Real.log (k : ℝ))])).trans hExp1
  have hΛCast : (3 : ℝ≥0∞) ^ (250 : ℕ) + 1 = ENNReal.ofReal Λ := by norm_num [Λ]
  refine (hStepA.trans (add_le_add hStepB (hStepC.trans (add_le_add_left (mul_le_mul_right hIceBound _) _)))).trans ?_
  have hc_err_le : c_err ≤ ENNReal.ofReal ((C_cor + 2) * Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2)) := by
    dsimp only [c_err]
    have h1 := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGauss hC_cor.le)
    have h2 : 2 * ENNReal.ofReal (Real.exp (-(10 ^ 2 / 96 : ℝ) * Real.log ((m_fb + 2 : ℕ) : ℝ) ^ 2)) ≤
        ENNReal.ofReal (2 * Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hFreeExp (by norm_num))
    refine (add_le_add h1 h2).trans ?_; rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  have hIce_le : ((3 : ℝ≥0∞) ^ (250 : ℕ) + 1) *
      (ENNReal.ofReal (M_H * Real.exp (-c_H * (Real.log (k : ℝ)) ^ 2)) +
       ENNReal.ofReal (M_loc * Real.exp (-c_loc * (Real.log (k : ℝ)) ^ 2))) ≤
      ENNReal.ofReal (Λ * (M_H + M_loc) * Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2)) := by
    rw [hΛCast, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hΛPos.le]
    apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_left hExpH hM_H.le
    have h2 := mul_le_mul_of_nonneg_left hExpL hM_loc.le
    let E := Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2)
    calc
      _ ≤ Λ * (M_H * E + M_loc * E) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hΛPos.le
      _ = Λ * (M_H + M_loc) * E :=
        (congrArg (fun x : ℝ => Λ * x) (add_mul M_H M_loc E).symm).trans
          (mul_assoc Λ (M_H + M_loc) E).symm
  have hB_le : ENNReal.ofReal (M_loc * Real.exp (-c_loc * (Real.log (k : ℝ)) ^ 2)) ≤
      ENNReal.ofReal (M_loc * Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExpL hM_loc.le)
  refine (add_le_add hB_le (add_le_add hIce_le hc_err_le)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hFactor (A B C D E : ℝ) :
      A * E + (B * (C + A) * E + (D + 2) * E) = (A + B * (C + A) + D + 2) * E := by ring
  exact (hFactor M_loc Λ M_H C_cor _).le

/-! ### Part 3: Mesh Transfer from Snapshots to Continuous-Time Density (Proposition 14.6) -/

private def polyDensityAtMesh (k N n : ℕ) (L A β R S : ℝ) : Set Ensemble :=
  {X | ∀ i ≤ n, L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) →
    ∀ j ∈ meshIndices (polyMeshSize k) A, X ∈ tallDensityAt k N i L ((j : ℝ) * polyMeshSize k) β R}

/-- Proposition 14.6 (Hölder-to-density step `r`) at polynomial aspect `q(k) = polyAspectBase k`. -/
theorem polyTallHolderToDensity
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {𝒜 : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (𝒜 : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((𝒜 : Measure Ensemble).map scaledParabolicAiry))
    {B : ℝ} (hB : 1 ≤ B) {r : ℕ} (hr : r < 6) {R : ℝ} (hR : 4 ≤ R)
    (hHold : PolyTallRate μ B (fun k => polyHolderIterationEvent k r R)) :
    ∃ R' ≥ 1, PolyTallRate μ B (fun k => polyHolderDensityStepEvent k r R') := by
  let A := tallHolderTime (r + 1)
  let β := 2 * tallHolderExponent r - 7 / 8
  let S := tallHolderCutoff (r + 1)
  have hA' := tallHolderTime_bounds (r := r + 1) (by omega)
  have hA₀ : A ∈ Ioo (0 : ℝ) 4 := ⟨(by norm_num : (0 : ℝ) < 2).trans_le hA'.1, hA'.2⟩
  have hA₁ : A ∈ Icc (0 : ℝ) 4 := ⟨hA₀.1.le, hA₀.2.le⟩
  have hβ : 0 ≤ β := (tallHolderExponent_density_bounds hr).1
  have hS : 0 ≤ S := by unfold S tallHolderCutoff; positivity
  obtain ⟨U, hU, M_p, hMp, c_p, hcp, hPointAll⟩ := polyTallHolderToDensitySnapshots hG hA hAG hB hr hR hHold
  obtain ⟨M₂, hM₂, c₂, hc₂, hCompAll⟩ := polyTallLocation_of_Airy hG hA hAG hB
  obtain ⟨M₃, hM₃, c₃, hc₃, hCoarseAll⟩ := polyTallCoarseHolder_on_completed hG hA₀ hB
  let c_out := min (c_p / 2) (min c₂ c₃)
  refine ⟨2 * U, by linarith only [hU], 1 + M₂ + M₃, by positivity, c_out, lt_min (half_pos hcp) (lt_min hc₂ hc₃), ?_⟩
  filter_upwards [
    hPointAll, hCompAll, hCoarseAll,
    eventually_ge_atTop (10 : ℕ),
    eventually_poly_mul_exp_neg_log_sq_le hcp (18 * M_p) (polyD + polyMeshExp)
  ] with k hPoint hComp hCoarse hk10 hAbs
  have hkPos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkPos
  let q := polyAspectBase k
  let N := polyTallRank k
  let n := tallHolderRank q (r + 1) k
  let L := polyTallAspect k
  let E := boundaryTallRectangleEvent N k 4 B L
  let H := completeTallRectangleEvent N k 4 (192 * B ^ 3) L
  let K := polyCoarseHolderEvent k N A
  let M_set := polyDensityAtMesh k N n L A β U S
  have hn : n ≤ N := tallHolderRank_le_outer (one_le_pow₀ hkPos) (r + 1) k
  have hL1 : 1 ≤ L := polyTallAspect_one_le hkPos
  have hNle : (N : ℝ) ≤ (k : ℝ) ^ polyD := by exact_mod_cast polyTallRank_le_pow hkPos
  -- Mesh union bound over `Fin (n + 1) × meshIndices`.
  have hMeshProb : μ (E \ M_set) ≤ ENNReal.ofReal (Real.exp (-(c_p / 2) * (Real.log (k : ℝ)) ^ 2)) := by
    let D_idx := meshIndices (polyMeshSize k) A
    let Idx := Fin (n + 1) × {j : ℤ // j ∈ D_idx}
    let F_z (z : Idx) : Set Ensemble :=
      if L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (z.1.val : ℝ)
      then E \ tallDensityAt k N z.1.val L ((z.2.val : ℝ) * polyMeshSize k) β U else ∅
    have hEach (z : Idx) : μ (F_z z) ≤ ENNReal.ofReal (M_p * Real.exp (-c_p * (Real.log (k : ℝ)) ^ 2)) := by
      by_cases h : L ^ (3 * S * tallRectangleChi / 2 : ℝ) * (k : ℝ) ≤ (z.1.val : ℝ)
      · simp only [F_z, if_pos h]
        exact hPoint z.1.val (Nat.lt_succ_iff.mp z.1.isLt) h _ (polyMeshPoint_scaled_mem hkPos z.2.property)
      · simp [F_z, h]
    have hSub : E \ M_set ⊆ ⋃ z : Idx, F_z z := by
      intro X hX; by_contra hBad; apply hX.2; intro i hi hI j hj; by_contra hNot
      exact hBad (mem_iUnion.mpr ⟨(⟨i, Nat.lt_succ_iff.mpr hi⟩, ⟨j, hj⟩), by simp only [F_z, if_pos hI]; exact ⟨hX.1, hNot⟩⟩)
    refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ F_z).trans ((Finset.sum_le_sum fun z _ => hEach z).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hCard : (Fintype.card Idx : ℝ) ≤ 18 * (k : ℝ) ^ (polyD + polyMeshExp) := by
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ polyD := by
        have h1 : (n : ℝ) ≤ (k : ℝ) ^ polyD := (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hn).trans hNle
        push_cast; linarith only [h1, one_le_pow₀ hk1 (n := polyD)]
      have hD' := polyMesh_card_le hkPos hA₁
      simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
      calc
        ((n + 1 : ℕ) : ℝ) * (D_idx.card : ℝ) ≤ (2 * (k : ℝ) ^ polyD) * (9 * (k : ℝ) ^ polyMeshExp) :=
          mul_le_mul hn1 hD' (Nat.cast_nonneg _) (by positivity)
        _ = 18 * ((k : ℝ) ^ polyD * (k : ℝ) ^ polyMeshExp) := by ring
        _ = 18 * (k : ℝ) ^ (polyD + polyMeshExp) := by rw [← pow_add]
    have h1 : (Fintype.card Idx : ℝ) * (M_p * Real.exp (-c_p * (Real.log (k : ℝ)) ^ 2)) ≤
        (18 * M_p) * (k : ℝ) ^ (polyD + polyMeshExp) * Real.exp (-c_p * (Real.log (k : ℝ)) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hCard (mul_nonneg hMp.le (Real.exp_nonneg (-c_p * (Real.log (k : ℝ)) ^ 2)))
      linarith only [this]
    exact h1.trans hAbs
  -- Deterministic transfer from `M_set ∩ K` to `polyHolderDensityStepEvent k r (2 * U)`.
  have hNear : (k : ℝ) ^ (polyD + 4) * (polyMeshSize k * onScaleTime k) ^ (1 / 3 : ℝ) ≤ onScaleTime k ^ 2 * U := by
    have hHle : polyMeshSize k * onScaleTime k ≤ (k : ℝ) ^ (-((6 * polyD + 99 : ℕ) : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left (onScaleTime_le_natCast k) (polyMeshSize_pos hkPos).le).trans_eq ?_
      dsimp only [polyMeshSize, polyMeshExp]
      conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hkR]; congr 1; push_cast; ring
    have hPowH : (polyMeshSize k * onScaleTime k) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ^ (-((2 * polyD + 33 : ℕ) : ℝ)) := by
      refine (Real.rpow_le_rpow (mul_nonneg (polyMeshSize_pos hkPos).le (onScaleTime_pos hkPos).le) hHle (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hkR.le]; congr 1; push_cast; ring
    calc
      (k : ℝ) ^ (polyD + 4) * (polyMeshSize k * onScaleTime k) ^ (1 / 3 : ℝ)
        ≤ (k : ℝ) ^ (polyD + 4) * (k : ℝ) ^ (-((2 * polyD + 33 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hPowH (by positivity)
      _ = (k : ℝ) ^ (-((polyD + 29 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_add hkR]; congr 1; push_cast; ring
      _ ≤ (k : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (neg_nonpos.mpr (Nat.cast_nonneg _))
      _ = 1 := Real.rpow_zero _
      _ ≤ onScaleTime k ^ 2 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_onScaleTime hkPos)) hU
  have hDet {X : Ensemble} (hM : X ∈ M_set) (hK : X ∈ K) : X ∈ polyHolderDensityStepEvent k r (2 * U) := by
    intro i hi hRank t ht
    have hχ : 0 ≤ tallRectangleChi := by unfold tallRectangleChi; positivity
    have hi' : k ≤ i := by
      have h := (mul_le_mul_of_nonneg_right (Real.one_le_rpow hL1 (by positivity : 0 ≤ 3 * S * tallRectangleChi / 2)) hkR.le).trans hRank
      rw [one_mul] at h; exact_mod_cast h
    have ht' : t * onScaleTime k ∈ onScaleInterval k A :=
      ⟨mul_le_mul_of_nonneg_right ht.1 (onScaleTime_pos hkPos).le, mul_le_mul_of_nonneg_right ht.2 (onScaleTime_pos hkPos).le⟩
    obtain ⟨p, hp, hδ⟩ := exists_meshPoint_near (polyMeshSize_pos hkPos) hkPos (interval_abs_le ht')
    refine tallDensityAt_change_time hkPos hi' (hi.trans hn) (zero_le_one.trans hL1) hβ hU (hM i hi hRank p hp) fun j hj => ?_
    rw [show (p : ℝ) * polyMeshSize k * onScaleTime k = meshPoint (polyMeshSize k) k p from mul_assoc ..]
    exact ((polyCoarseHolderEvent_abs hK (hj.trans_le (hi.trans hn)) (polyMeshPoint_mem hkPos hp) ht').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hδ (by norm_num)) (by positivity))).trans hNear
  have hSub : E \ polyHolderDensityStepEvent k r (2 * U) ⊆ (E \ M_set) ∪ ((E \ H) ∪ ((E ∩ H) \ K)) := by
    rintro X ⟨hE, hBad⟩
    by_cases hM : X ∈ M_set
    · by_cases hH : X ∈ H
      · exact Or.inr (Or.inr ⟨⟨hE, hH⟩, fun hK => hBad (hDet hM hK)⟩)
      · exact Or.inr (Or.inl ⟨hE, hH⟩)
    · exact Or.inl ⟨hE, hM⟩
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hMeshProb ((measure_union_le _ _).trans (add_le_add hComp hCoarse))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hExp (d : ℝ) (hd : c_out ≤ d) : Real.exp (-d * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_out * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg _))
  have h1 := hExp (c_p / 2) (min_le_left _ _)
  have h2 := mul_le_mul_of_nonneg_left (hExp c₂ ((min_le_right _ _).trans (min_le_left _ _))) hM₂.le
  have h3 := mul_le_mul_of_nonneg_left (hExp c₃ ((min_le_right _ _).trans (min_le_right _ _))) hM₃.le
  linarith only [h1, h2, h3]

/-! ### Part 4: Six-Step Induction Yielding Final `r = 6` Improved Hölder + Completed Rectangle -/

/-- Full 6-step Hölder–density induction at polynomial aspect `q(k) = polyAspectBase k`,
exporting both `completeTallRectangleEvent` and `polyHolderIterationEvent k 6 R` (`β = 3/8`,
window `[-2 k^(1/3), 2 k^(1/3)]`, padding `k^(-polyD)`) outside `M * exp(-c * (log k)^2)`. -/
theorem eventually_tallPolyImprovedHolder_and_completed
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ R ≥ 4, ∃ M > 0, ∃ c > 0, ∀ᶠ k : ℕ in atTop,
      μ (boundaryTallRectangleEvent (polyTallRank k) k 4 B (polyTallAspect k) \
         (completeTallRectangleEvent (polyTallRank k) k 4 (192 * B ^ 3) (polyTallAspect k) ∩
          polyHolderIterationEvent k 6 R)) ≤
        ENNReal.ofReal (M * Real.exp (-c * (Real.log (k : ℝ)) ^ 2)) := by
  obtain ⟨𝒜, hA, hAG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  have hAll (r : ℕ) (hr : r ≤ 6) : ∃ R ≥ 4, PolyTallRate μ B (fun k => polyHolderIterationEvent k r R) := by
    induction r with
    | zero =>
      refine ⟨8, by norm_num, ?_⟩
      obtain ⟨M, hM, c, hc, hFirst⟩ := polyTallFirstHolder_of_Airy hG hA hAG hB
      refine ⟨M, hM, c, hc, ?_⟩
      filter_upwards [hFirst, eventually_gt_atTop (0 : ℕ)] with k hk hK
      have hR8 : 4 + Real.sqrt (2 * tallHolderTime 0) ≤ 8 := by
        have hA0 := (tallHolderTime_bounds (r := 0) (by decide)).2
        have hS : Real.sqrt (2 * tallHolderTime 0) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hA0]⟩
        linarith only [hS]
      have hEq := tallImprovedHolderEvent_eq_first_at_threeQuarters (n := tallHolderRank (polyAspectBase k) 0 k)
        (D := (polyD : ℝ)) hK (polyTallAspect_one_le hK) (S := tallHolderCutoff 0) (by norm_num [tallHolderCutoff]) hR8
      unfold polyHolderIterationEvent
      rw [show tallHolderExponent 0 = (3 / 4 : ℝ) by norm_num [tallHolderExponent], hEq, tallHolderRank_first]
      exact hk
    | succ r ih =>
      obtain ⟨R, hR, hIHR⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨D_r, hDr, hDEN⟩ := polyTallHolderToDensity hG hA hAG hB (Nat.lt_of_succ_le hr) hR hIHR
      obtain ⟨R', hR', hFinal⟩ := polyTallDensityToHolder_of_Airy hG hA hAG hB (Nat.lt_of_succ_le hr) hDr
      exact ⟨R', hR', polyTallRate_of_relative hDEN hFinal⟩
  obtain ⟨R, hR, M₁, hM₁, c₁, hc₁, hIter6⟩ := hAll 6 le_rfl
  obtain ⟨M₂, hM₂, c₂, hc₂, hComp⟩ := polyTallLocation_of_Airy hG hA hAG hB
  let c := min c₁ c₂
  refine ⟨R, hR, M₁ + M₂, add_pos hM₁ hM₂, c, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [hIter6, hComp] with k h6 hC
  let E := boundaryTallRectangleEvent (polyTallRank k) k 4 B (polyTallAspect k)
  have hSub : E \ (completeTallRectangleEvent (polyTallRank k) k 4 (192 * B ^ 3) (polyTallAspect k) ∩
      polyHolderIterationEvent k 6 R) ⊆
      (E \ polyHolderIterationEvent k 6 R) ∪
      (E \ completeTallRectangleEvent (polyTallRank k) k 4 (192 * B ^ 3) (polyTallAspect k)) := by
    rintro X ⟨hE, hBad⟩
    by_cases hIn : X ∈ polyHolderIterationEvent k 6 R
    · exact Or.inr ⟨hE, fun hIn2 => hBad ⟨hIn2, hIn⟩⟩
    · exact Or.inl ⟨hE, hIn⟩
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add h6 hC).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hExp (d : ℝ) (hd : c ≤ d) : Real.exp (-d * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c * (Real.log (k : ℝ)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg _))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hExp c₁ (min_le_left ..)) hM₁.le)
    (mul_le_mul_of_nonneg_left (hExp c₂ (min_le_right ..)) hM₂.le)

end

end AggarwalHuang

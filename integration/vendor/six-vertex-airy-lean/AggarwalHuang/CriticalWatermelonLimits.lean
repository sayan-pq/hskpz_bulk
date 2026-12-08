import AHPortCompat
import AggarwalHuang.CriticalWatermelonReference

/-!
# Combining the watermelon gap limit and wall rigidity
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def criticalWatermelonLowerCount (m : ℕ) (δ : ℝ) : ℕ :=
  criticalSemicircleCount m δ-(m+1)-1

theorem criticalWatermelonLowerCount_spec {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    criticalSemicircleCount m δ = (m+1)+(criticalWatermelonLowerCount m δ+1) := by
  have h := (criticalSemicircleRank_le (m := m) hδ).2
  have hh : ((2*(m+1):ℕ):ℝ) ≤ (criticalSemicircleCount m δ:ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,criticalCount] using h
  have hN : 2*(m+1) ≤ criticalSemicircleCount m δ := by exact_mod_cast hh
  unfold criticalWatermelonLowerCount
  omega

def criticalWatermelonGapLaw (m : ℕ) (δ t : ℝ) (k : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
  if hk : k ≤ m then
    let l := criticalWatermelonLowerCount m δ
    let T := criticalRadius m δ
    let d := Real.sqrt (T-(-T))
    let u := criticalUnitTime (-T) T t
    (closedWatermelonLaw ((m+1)+l)).map
      (blockGapObservation (Real.sqrt 2*d) u hk ∘ watermelonTop (n := m) (m := l))
  else diracProba 0

def criticalWatermelonFloorFailure (m : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  let l := criticalWatermelonLowerCount m δ
  let T := criticalRadius m δ
  let d := Real.sqrt (T-(-T))
  let f := normalizedSemicircleWall T (criticalSemicircleCoefficient m δ) 0 d
  let ε := criticalCount m^(-(1/6:ℝ))
  (closedWatermelonLaw ((m+1)+l) : Measure (Block ((m+1)+l)))
    {p | ε/d ≤ ‖watermelonLowerWall (n := m) (m := l) p-f‖}

/-- The gap consequence of the soft-edge limit for the reference
watermelon in Lemma 4.33. -/
def HasCriticalWatermelonGapLimit (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ δ : ℕ → ℝ, Antitone δ → (∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) →
    Tendsto δ atTop (𝓝 0) →
    (∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) →
    ∀ t k, Tendsto (fun m => criticalWatermelonGapLaw m (δ m) t k) atTop
      (𝓝 ⟨airyGapLaw A k,Measure.isProbabilityMeasure_map
        (measurable_gapObservation 1 0 k).aemeasurable⟩)

/-- The reference instance of the uniform rigidity in Lemma 4.32. -/
def HasCriticalWatermelonFloorRigidity : Prop :=
  ∀ δ : ℕ → ℝ, Antitone δ → (∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) →
    Tendsto δ atTop (𝓝 0) →
    (∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) →
    Tendsto (fun m => criticalWatermelonFloorFailure m (δ m)) atTop (𝓝 0)

theorem hasCriticalWatermelonJointApprox_of_limits
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hGap : HasCriticalWatermelonGapLimit A) (hRigid : HasCriticalWatermelonFloorRigidity) :
    HasCriticalWatermelonJointApprox A := by
  intro δ hAnti hδ hδ₀ hMin t k r q hq
  let P : ProbabilityMeasure (Fin k → ℝ) :=
    ⟨airyGapLaw A k,Measure.isProbabilityMeasure_map (measurable_gapObservation 1 0 k).aemeasurable⟩
  let ε (m : ℕ) := criticalCount m^(-(1/6:ℝ))
  let e (m : ℕ) := 2*Real.sqrt 2*Real.sqrt (δ m)+2*Real.sqrt 2*Real.sqrt (ε m)
  let err (m : ℕ) := 2*((k:ℝ)+1)*Real.sqrt (δ m)+4*((k:ℝ)+1)*Real.sqrt (ε m)
  let p (m : ℕ) := (criticalWatermelonGapLaw m (δ m) t k : Measure (Fin k → ℝ))
    (Ici (fun j => r j+(e m+1/criticalCount m)))
  let bad (m : ℕ) := criticalWatermelonFloorFailure m (δ m)
  have hN : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hε : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp hN
  have hδS : Tendsto (fun m => Real.sqrt (δ m)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hδ₀
  have hεS : Tendsto (fun m => Real.sqrt (ε m)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,e] using
      (hδS.const_mul (2*Real.sqrt 2)).add (hεS.const_mul (2*Real.sqrt 2))
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,err] using
      (hδS.const_mul (2*((k:ℝ)+1))).add (hεS.const_mul (4*((k:ℝ)+1)))
  have hInv := tendsto_inv_atTop_zero.comp hN
  have hShift : Tendsto (fun m => e m+1/criticalCount m) atTop (𝓝 0) := by
    simpa only [one_div, add_zero, Function.comp_def] using he.add hInv
  have hNull : ∀ j, (P : Measure (Fin k → ℝ)) {x | x j = r j} = 0 :=
    fun j => gapObservationLaw_Airy_coordinate_eq_zero hA 0 j (r j)
  have hTail : Tendsto p atTop (𝓝 (airyGapLaw A k (Ici r))) :=
    tendsto_upperOrthants_add (hGap δ hAnti hδ hδ₀ hMin t k) hShift hNull
  have hBad : Tendsto bad atTop (𝓝 0) := hRigid δ hAnti hδ hδ₀ hMin
  have hSmall : Tendsto (fun m => q+ENNReal.ofReal (err m)+bad m) atTop (𝓝 q) := by
    have hErr' : Tendsto (fun m => ENNReal.ofReal (err m)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hErr
    simpa only [add_zero] using (tendsto_const_nhds.add hErr').add hBad
  obtain ⟨a,haq,ha⟩ := exists_between hq
  have hEventually : ∀ᶠ m in atTop, q+ENNReal.ofReal (err m)+bad m < p m := by
    filter_upwards [hSmall.eventually_lt_const haq,hTail.eventually_const_lt ha] with m hs hp
    exact hs.trans hp
  filter_upwards [hEventually] with m hm
  intro hk
  let l := criticalWatermelonLowerCount m (δ m)
  let T := criticalRadius m (δ m)
  let d := Real.sqrt (T-(-T))
  let f := normalizedSemicircleWall T (criticalSemicircleCoefficient m (δ m)) 0 d
  let u := criticalUnitTime (-T) T t
  let W : Measure (Block ((m+1)+l)) := closedWatermelonLaw ((m+1)+l)
  let G := watermelonReferenceOpenEvent (m := l) hk f (ε m/d) u (Real.sqrt 2*d)
    (fun j => r j+e m)
  let H := (blockGapObservation (Real.sqrt 2*d) u hk ∘ watermelonTop (m := l)) ⁻¹'
    Ici (fun j => r j+(e m+1/criticalCount m))
  let B : Set (Block ((m+1)+l)) :=
    {p | ε m/d ≤ ‖watermelonLowerWall (n := m) (m := l) p-f‖}
  have hP : p m = W H := by
    unfold p criticalWatermelonGapLaw
    rw [dif_pos hk,ProbabilityMeasure.toMeasure_map,Measure.map_apply
      ((measurable_blockGapObservation _ _ hk).comp (continuous_watermelonTop m l).measurable)
      measurableSet_Ici]
  have hSub : H ⊆ G ∪ B := by
    intro p hp
    by_cases hb : p ∈ B
    · exact Or.inr hb
    · left
      have hh : ∀ j, r j+(e m+1/criticalCount m) ≤
          blockGapObservation (Real.sqrt 2*d) u hk (watermelonTop (m := l) p) j := hp
      have hDif : 0 < 1/criticalCount m := one_div_pos.mpr (criticalCount_pos m)
      exact ⟨lt_of_not_ge hb,fun j => (by linarith : r j+e m < r j+(e m+1/criticalCount m)).trans_le (hh j)⟩
  have hM : p m ≤ W G+bad m := by
    rw [hP]
    exact (measure_mono hSub).trans (measure_union_le G B)
  have hFin : bad m ≠ ⊤ := measure_ne_top W B
  have hCmp := (ENNReal.add_lt_add_iff_right hFin).mp (hm.trans_le hM)
  refine ⟨l,criticalWatermelonLowerCount_spec (hδ m),?_⟩
  simpa only [W,G,T,d,f,u,ε,e,err,add_assoc] using hCmp

end

end AggarwalHuang

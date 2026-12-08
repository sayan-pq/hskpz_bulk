import AHPortCompat
import AggarwalHuang.CriticalWatermelonLimits

/-!
# One-time watermelon gaps are scaled GUE gaps
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def gueGapScale (m : ℕ) : ℝ := criticalCount m^(1/6:ℝ)

/-- The top adjacent gaps of the time-one Dyson law from a coalesced
initial state, with the standard soft-edge scaling. -/
def standardGUEGapLaw (m k : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
  if hk : k ≤ m then
    (dysonMotionLaw zero_lt_one (zeroChamberPoint (m+1))).map
      (dysonGapObservation (gueGapScale m) hk)
  else diracProba 0

/-- Weak convergence for the GUE soft-edge gaps. -/
def HasStandardGUEGapLimit (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ k, Tendsto (fun m => standardGUEGapLaw m k) atTop
    (𝓝 ⟨airyGapLaw A k,Measure.isProbabilityMeasure_map
      (measurable_gapObservation 1 0 k).aemeasurable⟩)

def scaleGapVector {k : ℕ} (c : ℝ) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => c*x i

theorem continuous_scaleGapVector (k : ℕ) :
    Continuous (fun z : ℝ × (Fin k → ℝ) => scaleGapVector z.1 z.2) :=
  continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)

def scaleGapProbability {k : ℕ} (c : ℝ) (μ : ProbabilityMeasure (Fin k → ℝ)) :
    ProbabilityMeasure (Fin k → ℝ) :=
  μ.map (scaleGapVector c)

theorem continuous_scaleGapProbability (k : ℕ) :
    Continuous (fun z : ℝ × ProbabilityMeasure (Fin k → ℝ) => scaleGapProbability z.1 z.2) := by
  let E (z : ℝ × (Fin k → ℝ)) := scaleGapVector z.1 z.2
  have hE := continuous_scaleGapVector k
  have hC : Continuous (fun z : ℝ × ProbabilityMeasure (Fin k → ℝ) =>
      ((diracProba z.1).prod z.2).map E) :=
    (ProbabilityMeasure.continuous_map hE).comp (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd))
  apply hC.congr
  intro z
  apply Subtype.ext
  change ((Measure.dirac z.1).prod (z.2 : Measure (Fin k → ℝ))).map E = _
  have hM : Measurable (Prod.mk z.1 : (Fin k → ℝ) → ℝ × (Fin k → ℝ)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod,Measure.map_map (show Measurable E from hE.measurable) hM]
  rfl

@[simp] theorem scaleGapProbability_one {k : ℕ} (P : ProbabilityMeasure (Fin k → ℝ)) :
    scaleGapProbability 1 P = P := by
  apply Subtype.ext
  change (P : Measure (Fin k → ℝ)).map (scaleGapVector 1) = _
  have h : scaleGapVector (k := k) 1 = id := by funext x i; exact one_mul _
  rw [h,Measure.map_id]
  rfl

theorem closedWatermelon_map_gapObservation {m k : ℕ} (hk : k ≤ m)
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (scale : ℝ) :
    (closedWatermelonLaw m : Measure (Block m)).map (blockGapObservation scale u hk) =
      (dysonMotionMeasure ((u:ℝ)*(1-(u:ℝ))) (zeroChamberPoint (m+1))).map
        (dysonGapObservation scale hk) := by
  let Z := zeroChamberPoint (m+1)
  let P := closedNonintersectingUnitBridgeLaw Z Z
  let M := dysonBridgeMarginalMeasure u (1-(u:ℝ)) Z Z
  have hC := (continuous_reverseBlock m).measurable
  have hB := measurable_blockGapObservation scale u hk
  have hO := (continuous_observeBridgeFamily (n := m+1) u).measurable
  have hD := measurable_dysonGapObservation scale hk
  have hEq : blockGapObservation scale u hk ∘ reverseBlock =
      dysonGapObservation scale hk ∘ observeBridgeFamily u := rfl
  have hObs := closedBridge_map_interiorTime Z Z u hu hu'
  have hLaw : M = dysonMotionMeasure ((u:ℝ)*(1-(u:ℝ))) Z := by
    unfold M
    rw [dysonBridgeMarginalMeasure_zero_eq_motion hu (sub_pos.mpr hu')]
    have hSum : (u:ℝ)+(1-(u:ℝ)) = 1 := by ring
    have hInitial : scaleChamberPoint
        ((1-(u:ℝ))/((u:ℝ)+(1-(u:ℝ))))
        (div_nonneg (sub_nonneg.mpr hu'.le) (add_nonneg hu.le (sub_nonneg.mpr hu'.le))) Z = Z := by
      apply Subtype.ext
      funext i
      simp [scaleChamberPoint,Z,zeroChamberPoint]
    rw [hInitial,hSum,div_one]
  change ((P : Measure (Block m)).map reverseBlock).map (blockGapObservation scale u hk) = _
  rw [Measure.map_map hB hC,hEq,← Measure.map_map hD hO,hObs]
  exact congrArg (fun μ : Measure (Fin (m+1) → ℝ) => μ.map (dysonGapObservation scale hk)) hLaw

theorem closedWatermelon_gap_eq_scaled_GUE {m k : ℕ} (hk : k ≤ m)
    {u : UnitTime} (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) (scale : ℝ) :
    (closedWatermelonLaw m).map (blockGapObservation scale u hk) =
      scaleGapProbability (scale*Real.sqrt ((u:ℝ)*(1-(u:ℝ)))/gueGapScale m)
        (standardGUEGapLaw m k) := by
  apply Subtype.ext
  change (closedWatermelonLaw m : Measure (Block m)).map (blockGapObservation scale u hk) = _
  rw [closedWatermelon_map_gapObservation hk hu hu',standardGUEGapLaw,dif_pos hk]
  let c := Real.sqrt ((u:ℝ)*(1-(u:ℝ)))
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos hu (sub_pos.mpr hu'))
  let Z := zeroChamberPoint (m+1)
  have hM := dysonMotionMeasure_map_mul hc (show (0:ℝ)<1 by norm_num) Z
  have hZ : scaleChamberPoint c hc.le Z = Z := by
    apply Subtype.ext
    funext i
    simp [scaleChamberPoint,Z,zeroChamberPoint]
  rw [mul_one,show c^2 = (u:ℝ)*(1-(u:ℝ)) from
    Real.sq_sqrt (mul_nonneg hu.le (sub_nonneg.mpr hu'.le)),hZ] at hM
  rw [← hM]
  let a := scale*c/gueGapScale m
  have hG : Measurable (scaleGapVector (k := k) a) :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hT : Measurable (fun (z : Fin (m+1) → ℝ) i => c*z i) :=
    Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)
  change ((dysonMotionMeasure 1 Z).map (fun z i => c*z i)).map (dysonGapObservation scale hk) =
    ((dysonMotionMeasure 1 Z).map (dysonGapObservation (gueGapScale m) hk)).map (scaleGapVector a)
  rw [Measure.map_map (measurable_dysonGapObservation _ _) hT,
    Measure.map_map hG (measurable_dysonGapObservation _ _)]
  congr 1
  funext z i
  have hm : gueGapScale m ≠ 0 := (Real.rpow_pos_of_pos (criticalCount_pos m) _).ne'
  change scale*(c*z (Fin.castLE hk i).castSucc.rev-c*z (Fin.castLE hk i).succ.rev) =
    scale*c/gueGapScale m*(gueGapScale m*(z (Fin.castLE hk i).castSucc.rev-z (Fin.castLE hk i).succ.rev))
  field_simp [hm]

/-- The number of paths is `m+1` above the reference wall, plus the
paths below those ranks. -/
def criticalWatermelonIndex (m : ℕ) (δ : ℝ) : ℕ :=
  (m+1)+criticalWatermelonLowerCount m δ

def criticalWatermelonScale (m : ℕ) (δ t : ℝ) : ℝ :=
  let T := criticalRadius m δ
  let u : ℝ := criticalUnitTime (-T) T t
  Real.sqrt 2*Real.sqrt (T-(-T))*Real.sqrt (u*(1-u)) /
    gueGapScale (criticalWatermelonIndex m δ)

theorem criticalWatermelonGapLaw_eq_scaled_GUE {m k : ℕ} (hk : k ≤ m)
    {δ t : ℝ} (ht : t ∈ Ioo (-criticalRadius m δ) (criticalRadius m δ)) :
    criticalWatermelonGapLaw m δ t k = scaleGapProbability (criticalWatermelonScale m δ t)
      (standardGUEGapLaw (criticalWatermelonIndex m δ) k) := by
  let T := criticalRadius m δ
  let l := criticalWatermelonLowerCount m δ
  let M := criticalWatermelonIndex m δ
  let u := criticalUnitTime (-T) T t
  let s := Real.sqrt 2*Real.sqrt (T-(-T))
  have hT : -T < T := ht.1.trans ht.2
  have hU : (u : ℝ) = (t-(-T))/(T-(-T)) := by
    dsimp only [u]
    rw [criticalUnitTime,dif_pos hT,dif_pos ⟨ht.1.le,ht.2.le⟩,
      unitTimeOfInterval_val]
  have hu : 0 < (u:ℝ) := by
    rw [hU]
    exact div_pos (sub_pos.mpr ht.1) (sub_pos.mpr hT)
  have hu' : (u:ℝ) < 1 := by
    rw [hU,div_lt_one (sub_pos.mpr hT)]
    exact sub_lt_sub_right ht.2 _
  have hM : m ≤ M := by dsimp only [M,criticalWatermelonIndex]; omega
  have hObs : blockGapObservation s u hk ∘ (watermelonTop (n := m) (m := l)) =
      blockGapObservation s u (hk.trans hM) := by
    funext p j
    have h₀ : Fin.castAdd (l+1) (Fin.castLE hk j).castSucc =
        (Fin.castLE (hk.trans hM) j).castSucc := Fin.ext (by rfl)
    have h₁ : Fin.castAdd (l+1) (Fin.castLE hk j).succ =
        (Fin.castLE (hk.trans hM) j).succ := Fin.ext (by rfl)
    change s*(p _ u-p _ u) = s*(p _ u-p _ u)
    rw [h₀,h₁]
  rw [criticalWatermelonGapLaw,dif_pos hk]
  have hLaw : (closedWatermelonLaw M).map
      (blockGapObservation s u hk ∘ watermelonTop (n := m) (m := l)) =
      (closedWatermelonLaw M).map
        (blockGapObservation s u (hk.trans hM)) := by
    apply Subtype.ext
    change (closedWatermelonLaw M : Measure (Block M)).map
      (blockGapObservation s u hk ∘ watermelonTop) =
      (closedWatermelonLaw M : Measure (Block M)).map (blockGapObservation s u (hk.trans hM))
    rw [hObs]
    rfl
  change (closedWatermelonLaw M).map
    (blockGapObservation s u hk ∘ watermelonTop (n := m) (m := l)) =
    scaleGapProbability (criticalWatermelonScale m δ t) (standardGUEGapLaw M k)
  rw [hLaw]
  exact closedWatermelon_gap_eq_scaled_GUE (hk.trans hM) hu hu' s

theorem tendsto_criticalWatermelonScale {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun m => criticalWatermelonScale m (δ m) t) atTop (𝓝 1) := by
  let T (m : ℕ) := criticalRadius m (δ m)
  let M (m : ℕ) : ℝ := criticalSemicircleCount m (δ m)
  let u (m : ℕ) : ℝ := criticalUnitTime (-T m) (T m) t
  let σ (m : ℕ) := criticalSemicircleStretch (δ m)
  have hTpos (m : ℕ) : 0 < T m := div_pos (criticalTimeScale_pos m) (hδ m).1
  have hσone (m : ℕ) : 1 ≤ σ m := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hCount : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hTime : Tendsto criticalTimeScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp hCount
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono (fun m =>
    (le_div_iff₀ (hδ m).1).mpr (mul_le_of_le_one_right (criticalTimeScale_pos m).le
      ((hδ m).2.le.trans (by norm_num : (1/4:ℝ) ≤ 1)))) hTime
  have hU : Tendsto u atTop (𝓝 (1/2)) := by
    have hHalf : Tendsto (fun m => 1/2+(t/2)/T m) atTop (𝓝 (1/2)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1/2:ℝ))).add
          ((tendsto_const_nhds (x := t/2)).div_atTop hT)
    refine hHalf.congr' ?_
    filter_upwards [hT.eventually_gt_atTop |t|] with m hm
    have ht := abs_lt.mp hm
    have ha : -T m < T m := ht.1.trans ht.2
    dsimp only [u]
    rw [criticalUnitTime,dif_pos ha,dif_pos ⟨ht.1.le,ht.2.le⟩,unitTimeOfInterval_val]
    field_simp [(hTpos m).ne']
    ring
  have hσ : Tendsto σ atTop (𝓝 1) := by
    simpa [σ,criticalSemicircleStretch] using
      (tendsto_const_nhds (x := (1:ℝ))).add ((Real.continuous_sqrt.tendsto 0).comp hδ₀)
  have hPow : Tendsto (fun m => T m^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hT
  have hProduct : Tendsto (fun m => σ m^2*T m^3) atTop atTop :=
    tendsto_atTop_mono (fun m =>
      le_mul_of_one_le_left (pow_nonneg (hTpos m).le _) (one_le_pow₀ (hσone m))) hPow
  have hFloor : Tendsto (fun m => M m/(σ m^2*T m^3)) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp hProduct
  have hMdivide : Tendsto (fun m => M m/T m^3) atTop (𝓝 1) := by
    have h := hFloor.mul (hσ.pow 2)
    simp only [one_pow,one_mul] at h
    refine h.congr' (Eventually.of_forall fun m => ?_)
    have hσm : 0 < σ m := zero_lt_one.trans_le (hσone m)
    field_simp [hσm.ne',(hTpos m).ne']
  have hR : Tendsto (fun m => (T m^3/M m)^(1/6:ℝ)) atTop (𝓝 1) := by
    have hRatio : Tendsto (fun m => T m^3/M m) atTop (𝓝 1) := by
      simpa only [inv_one,inv_div] using hMdivide.inv₀ one_ne_zero
    simpa only [Real.one_rpow] using hRatio.rpow_const (p := (1/6:ℝ)) (.inl one_ne_zero)
  have hS : Tendsto (fun m => 2*Real.sqrt (u m*(1-u m))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto _).comp
      (hU.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hU))
    norm_num [show Real.sqrt (1/4:ℝ) = 1/2 from by
      rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h
    simpa using h.const_mul (2:ℝ)
  have h := hS.mul hR
  simp only [one_mul] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  have hC : criticalCount (criticalWatermelonIndex m (δ m)) = M m := by
    have hc := criticalWatermelonLowerCount_spec (m := m) (hδ m)
    have he : criticalWatermelonIndex m (δ m)+1 = criticalSemicircleCount m (δ m) := by
      unfold criticalWatermelonIndex
      omega
    change (criticalWatermelonIndex m (δ m):ℝ)+1 = (criticalSemicircleCount m (δ m):ℝ)
    exact_mod_cast he
  have hM : 0 < M m := hC ▸ criticalCount_pos _
  have hP : (T m^3)^(1/6:ℝ) = Real.sqrt (T m) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (hTpos m).le,Real.sqrt_eq_rpow]
    norm_num
  change _ = Real.sqrt 2*Real.sqrt (T m-(-T m))*Real.sqrt (u m*(1-u m)) /
    criticalCount (criticalWatermelonIndex m (δ m))^(1/6:ℝ)
  rw [hC,Real.div_rpow (pow_nonneg (hTpos m).le _) hM.le,hP,
    show T m-(-T m) = 2*T m by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    ← mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem hasCriticalWatermelonGapLimit_of_standardGUE
    {A : ProbabilityMeasure Ensemble} (hA : HasStandardGUEGapLimit A) :
    HasCriticalWatermelonGapLimit A := by
  intro δ _ hδ hδ₀ hMin t k
  let M (m : ℕ) := criticalWatermelonIndex m (δ m)
  have hM : Tendsto M atTop atTop := tendsto_atTop_mono (fun m => by
    change m ≤ (m+1)+criticalWatermelonLowerCount m (δ m)
    omega) tendsto_id
  have hLimit := (continuous_scaleGapProbability k).continuousAt.tendsto.comp
    ((tendsto_criticalWatermelonScale hδ hδ₀ t).prodMk_nhds ((hA k).comp hM))
  rw [scaleGapProbability_one] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [eventually_ge_atTop k,eventually_criticalLowerWindow hδ hMin t] with m hm ht
  exact (criticalWatermelonGapLaw_eq_scaled_GUE hm ht.1).symm

end

end AggarwalHuang

module

public import HalfSpaceKPZ.Polymer.BoundPhaseBrownianMass
public import HalfSpaceKPZ.Polymer.BoundPhaseFromIntegrated
public import HalfSpaceKPZ.Polymer.BoundPhaseTightRemainder

/-! # The integrated bound-phase limit from the wall-mass law and tightness -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The wall-mass law (3.21) with the initial Brownian path independent of
full-space SHE noise. -/
@[expose] noncomputable def IntegratedRobinWallLaw {b t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (x : ℝ) : Prop :=
  HasLaw (robinWallTail ht R x)
    (brownianNoiseLaw.map (fun z ↦ 2*fullHalfBrownianMass ht F b (-x) z)) whiteNoiseLaw

/-- The scaled half-Brownian masses in the tightness input CQ. -/
@[expose] noncomputable def halfBrownianHeightScale {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) : ℝ :=
  (log (fullHalfBrownianMass ht F 0 0 z)+t/24)/t^(1/3:ℝ)

private theorem hasLaw_brownian_eval_div_sqrt (a : ℝ≥0) (ha : 0 < a) :
    HasLaw (fun z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ) ↦ z.1 a/sqrt (a : ℝ))
      (gaussianReal 0 1) brownianNoiseLaw := by
  have h₀ := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw_eval a
  have h := gaussianReal_div_const h₀ (sqrt (a : ℝ))
  have hvar : NNReal.mk ((sqrt (a : ℝ))^2) (sq_nonneg _) = a := NNReal.eq (sq_sqrt a.property)
  rw [zero_div,hvar,div_self ha.ne'] at h
  exact h.fun_comp (measurePreserving_fst (μ := brownianPathLaw) (ν := whiteNoiseLaw)).hasLaw

/-- The integrated limit (3.20) follows from the exact integrated wall law
and uniform tightness of the scaled zero-drift half-Brownian height. -/
theorem tendstoInDistribution_boundPhaseIntegrated (b t x : ℕ → ℝ)
    (ht₀ : ∀ N, 0 < t N) (ht : Tendsto t atTop atTop)
    (hb : ∀ᶠ N in atTop, 0 < b N) (hbt : Tendsto (fun N ↦ b N*(t N)^(1/3:ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η) (hgap : ∀ᶠ N in atTop, η*(b N*t N) ≤ b N*t N-x N)
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (-b N)) (Ici 0))
    (mR : ∀ N, Measurable (Function.uncurry (R N).kernel))
    (F : ℕ → ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : ∀ N, Measurable (Function.uncurry (F N).kernel))
    (hIntegrated : ∀ᶠ N in atTop, IntegratedRobinWallLaw (ht₀ N) (R N) (F N) (x N))
    (hCQ : IsTightMeasureSet (range fun N ↦ brownianNoiseLaw.map (halfBrownianHeightScale (ht₀ N) (F N)))) :
    TendstoInDistribution
      (fun N ω ↦ boundPhaseNormalize (b N) (t N) (x N) (log (robinWallTail (ht₀ N) (R N) (x N) ω)))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  let Ω := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let a (N : ℕ) := (b N*t N-x N).toNNReal
  let d (N : ℕ) := sqrt (b N*t N-x N)
  let A (N : ℕ) := boundPhaseFullMass (ht₀ N) (F N) (a N) (Ioi (-(a N : ℝ)))
  let P (N : ℕ) := boundPhaseFullMass (ht₀ N) (F N) (a N) (Ioi 0)
  let Q (N : ℕ) := boundPhaseFullMass (ht₀ N) (F N) (a N) (Iic 0)
  let U (N : ℕ) (z : Ω) := z.1 (a N)/d N
  let E (N : ℕ) (z : Ω) := (log (2*A N z)+t N/24)/d N
  let Y (N : ℕ) (z : Ω) := U N z+E N z
  let G (N : ℕ) (w : ℝ) := boundPhaseNormalize (b N) (t N) (x N) (log w)
  let X (N : ℕ) := G N ∘ robinWallTail (ht₀ N) (R N) (x N)
  have mG N : Measurable (G N) := by unfold G boundPhaseNormalize; fun_prop
  have mX N : Measurable (X N) := (mG N).comp (measurable_robinWallTail (ht₀ N) (R N) (mR N) (x N))
  have mA N : Measurable (A N) := measurable_boundPhaseFullMass (ht₀ N) (F N) (mF N) _ _
  have mP N : Measurable (P N) := measurable_boundPhaseFullMass (ht₀ N) (F N) (mF N) _ _
  have mQ N : Measurable (Q N) := measurable_boundPhaseFullMass (ht₀ N) (F N) (mF N) _ _
  have mU N : Measurable (U N) := ((ContinuousMap.measurable_eval (Y := ℝ) (a N)).comp measurable_fst).div_const _
  have mE N : Measurable (E N) := ((measurable_log.comp ((mA N).const_mul 2)).add_const _).div_const _
  have hgap₀ : ∀ᶠ N in atTop, 0 < b N*t N-x N := by
    filter_upwards [hb,hgap] with N hbn hN
    exact (mul_pos hη (mul_pos hbn (ht₀ N))).trans_le hN
  have hGaus : TendstoInDistribution U atTop id (fun _ ↦ brownianNoiseLaw) (gaussianReal 0 1) := by
    refine ⟨fun N ↦ (mU N).aemeasurable,aemeasurable_id,
      (tendstoInDistribution_const (l := (atTop : Filter ℕ))
        (μ' := gaussianReal 0 1) aemeasurable_id).tendsto.congr' ?_⟩
    filter_upwards [hgap₀] with N hN
    have h := hasLaw_brownian_eval_div_sqrt (a N) (Real.toNNReal_pos.mpr hN)
    have ha : (a N : ℝ) = b N*t N-x N := Real.coe_toNNReal _ hN.le
    simpa only [Measure.toProbabilityMeasure_inj,Measure.map_id,ha,U,d] using h.map_eq.symm
  have hHalf N := boundPhaseHalfMasses (ht₀ N) (F N) (mF N) (a N)
  have hcompare : ∀ N, ∀ᵐ z ∂brownianNoiseLaw, 0 < P N z ∧ 0 < Q N z ∧
      P N z ≤ A N z ∧ A N z ≤ P N z+Q N z := fun N ↦ (hHalf N).2.2
  have htight {V : ℕ → Ω → ℝ} (mV : ∀ N, Measurable (V N))
      (hV : ∀ N, HasLaw (V N) (brownianNoiseLaw.map (fullHalfBrownianMass (ht₀ N) (F N) 0 0)) brownianNoiseLaw) :
      IsTightMeasureSet (range fun N ↦ brownianNoiseLaw.map (fun z ↦ (log (V N z)+t N/24)/(t N)^(1/3:ℝ))) := by
    convert hCQ using 2
    funext N
    let g (u : ℝ) := (log u+t N/24)/(t N)^(1/3:ℝ)
    have mg : Measurable g := by unfold g; fun_prop
    change brownianNoiseLaw.map (g ∘ V N) = brownianNoiseLaw.map (g ∘ fullHalfBrownianMass (ht₀ N) (F N) 0 0)
    rw [← Measure.map_map mg (mV N),(hV N).map_eq,Measure.map_map mg (measurable_fullHalfBrownianMass (ht₀ N) (F N) (mF N) 0 0)]
  have hd := (movingBoundPhaseRatioScales b t x hη ht hb hbt hgap).1
  have hscale := tendsto_boundPhaseScale_div_cuberoot b t x hη (Eventually.of_forall ht₀) hbt hgap
  have hRem : TendstoInMeasure brownianNoiseLaw E atTop 0 :=
    tendstoInMeasure_boundPhase_log_remainder (A := A) mP mQ t d (Eventually.of_forall ht₀) hd hscale
      (Eventually.of_forall hcompare) (htight mP fun N ↦ (hHalf N).1) (htight mQ fun N ↦ (hHalf N).2.1)
  have hY := hGaus.add_of_tendstoInMeasure_const hRem (fun N ↦ (mE N).aemeasurable)
  have hY' : TendstoInDistribution Y atTop id (fun _ ↦ brownianNoiseLaw) (gaussianReal 0 1) :=
    hY.congr (fun _ ↦ EventuallyEq.rfl) (Eventually.of_forall fun _ ↦ add_zero _)
  refine ⟨fun N ↦ (mX N).aemeasurable,aemeasurable_id,hY'.tendsto.congr' ?_⟩
  filter_upwards [hgap₀,hIntegrated] with N hN hLaw
  let D (z : Ω) := 2*fullHalfBrownianMass (ht₀ N) (F N) (b N) (-x N) z
  let V (z : Ω) := 2*exp (b N^2*t N/2-b N*x N+z.1 (a N))*A N z
  have hVN : HasLaw V (brownianNoiseLaw.map D) brownianNoiseLaw :=
    hasLaw_boundPhaseFullMass_shear (ht₀ N) (F N) (mF N) (b N) (x N) hN.le
  have hNorm : HasLaw (G N) ((brownianNoiseLaw.map D).map (G N)) (brownianNoiseLaw.map D) :=
    ⟨(mG N).aemeasurable,rfl⟩
  have hXlaw : HasLaw (X N) _ whiteNoiseLaw := hNorm.comp hLaw
  have hYlaw : HasLaw (Y N) ((brownianNoiseLaw.map D).map (G N)) brownianNoiseLaw := by
    refine (hNorm.fun_comp hVN).congr ?_
    filter_upwards [hcompare N] with z hz
    have hAz := hz.1.trans_le hz.2.2.1
    have hp : 0 < 2*A N z := mul_pos two_pos hAz
    change U N z+E N z = G N (V z)
    unfold G V boundPhaseNormalize U E
    rw [show 2*exp (b N^2*t N/2-b N*x N+z.1 (a N))*A N z =
      exp (b N^2*t N/2-b N*x N+z.1 (a N))*(2*A N z) by ring,
      log_mul (exp_ne_zero _) hp.ne',log_exp,← add_div]
    congr 1
    ring
  apply Subtype.ext
  exact hYlaw.map_eq.trans hXlaw.map_eq.symm

/-- Proposition 3.5 follows from the integrated wall law and half-Brownian
tightness. The same assumptions give both integrated limits needed for
the stationary comparison. -/
theorem tendstoInDistribution_boundPhase_of_wallLaw_and_tightness
    (b t : ℕ → ℝ) (x : ℕ → ℝ≥0)
    (ht₀ : ∀ N, 0 < t N) (ht : Tendsto t atTop atTop) (hx : Tendsto x atTop atTop)
    (hb : ∀ᶠ N in atTop, 0 < b N) (hbt : Tendsto (fun N ↦ b N*(t N)^(1/3:ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η) (hgap : ∀ᶠ N in atTop, η*(b N*t N) ≤ b N*t N-(x N : ℝ))
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (-b N)) (Ici 0))
    (mR : ∀ N, Measurable (Function.uncurry (R N).kernel))
    (cR : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ (R N).kernel e ω))
    (F : ℕ → ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : ∀ N, Measurable (Function.uncurry (F N).kernel))
    (hIntegrated : ∀ᶠ N in atTop, ∀ z ≥ 0, IntegratedRobinWallLaw (ht₀ N) (R N) (F N) z)
    (hCQ : IsTightMeasureSet (range fun N ↦ brownianNoiseLaw.map (halfBrownianHeightScale (ht₀ N) (F N)))) :
    TendstoInDistribution
      (fun N ω ↦ boundPhaseNormalize (b N) (t N) (x N)
        (log (stationaryRobinSHEKernel (ht₀ N) (R N) 0 (x N) ω)))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  apply tendstoInDistribution_boundPhase_of_integrated b t x ht₀ ht hx hb hbt hη hgap R mR cR
  · exact tendstoInDistribution_boundPhaseIntegrated b t (fun N ↦ (x N : ℝ)) ht₀ ht hb hbt hη hgap R mR F mF
      (hIntegrated.mono fun N hN ↦ hN (x N) (x N).property) hCQ
  · let y (N : ℕ) := (x N : ℝ)-stationaryRatioWindow (b N)
    have hy : ∀ᶠ N in atTop, 0 ≤ y N := by
      filter_upwards [hb,hx.eventually_ge_atTop 1] with N hbn hxn
      exact sub_nonneg.mpr ((stationaryRatioWindow_le_one hbn).trans hxn)
    have hgap' : ∀ᶠ N in atTop, η*(b N*t N) ≤ b N*t N-y N := by
      filter_upwards [hb,hgap] with N hbn hg
      have hN := stationaryRatioWindow_pos hbn
      dsimp [y]
      linarith
    exact tendstoInDistribution_boundPhaseIntegrated b t y ht₀ ht hb hbt hη hgap' R mR F mF
      (by filter_upwards [hIntegrated,hy] with N hN hyN; exact hN (y N) hyN) hCQ

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.DirichletSpatialNoiseSupport
public import HalfSpaceKPZ.Polymer.FullSpaceMovingSlabLaw
public import HalfSpaceKPZ.Polymer.FullSpaceTemporalStartCut
import HalfSpaceKPZ.Polymer.IndependentSpatialWindow
import Mathlib.Tactic.FieldSimp

/-! # Two restored narrow-wedge heights on separated slabs -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem landscape_scale_sq {T : ℝ} (hT : 0 < T) :
    landscapeSHESpatialScale T ^ 2 = 2*T*landscapeSHEInverseTemperature T := by
  let γ := (2:ℝ)^(1/3:ℝ)
  have hγ : 0 < γ := rpow_pos_of_pos two_pos _
  have hγ₃ : γ^3 = 2 := by
    unfold γ
    rw [← rpow_mul_natCast two_pos.le,show (1/3:ℝ)*↑(3:ℕ)=1 by norm_num,rpow_one]
  change (γ*T^(2/3:ℝ))^2 = 2*T*(T^(1/3:ℝ)/γ)
  rw [mul_pow,← rpow_mul_natCast hT.le,show (2/3:ℝ)*↑(2:ℕ)=1+1/3 by norm_num,
    rpow_add hT,rpow_one,← hγ₃]
  field_simp [hγ.ne']

private theorem ae_fullSHEParabolicHeightAfterCut_eq_opposed
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    {T δ y z : ℝ} (hT : 0 < T) (hδ : δ < 1) :
    let σ := landscapeSHESpatialScale T
    let β := landscapeSHEInverseTemperature T
    let v := σ*y/T
    let s := δ*T
    let hst : s < T := by dsimp only [s]; nlinarith only [mul_pos hT (sub_pos.mpr hδ)]
    let e : SHEEndpointDomain univ := ⟨((z,s),(z,T)),mem_univ _,mem_univ _,hst⟩
    let ηL := reindexWhiteNoise (measurePreserving_spatialAffineOnTime (by norm_num : (-1:ℝ)^2=1) 0 z)
    let ηR := reindexWhiteNoise (measurePreserving_spatialAffineOnTime (by norm_num : (1:ℝ)^2=1) (-v) z)
    ∀ᵐ ω ∂whiteNoiseLaw,
      fullSHEParabolicHeightAfterCut F hT δ 0 hδ ω =
        (log (F.kernel e (ηL ω))+(T-s)/24)/β ∧
      fullSHEParabolicHeightAfterCut F hT δ y hδ ω =
        (log (F.kernel e (ηR ω))+(T-s)/24)/β := by
  intro σ β v s hst e ηL ηR
  let q (y' : ℝ) := bulkRescaledEndpoints hT 0 (narrowWedgeStartCutEndpoint δ y' hδ)
  have hs : T*(1-δ) = T-s := by unfold s; ring
  have hvS : v*(T*δ) = σ*(δ*y) := by
    dsimp only [v]
    field_simp
  have hvT : v*T = σ*y := by dsimp only [v]; rw [div_mul_cancel₀ _ hT.ne']
  have hL : spatialAffineSHEEndpoint (-1) 0 z (q 0) = e := by
    apply Subtype.ext
    simp [q, e, spatialAffineSHEEndpoint, spatialAffineOnTime, bulkRescaledEndpoints,
      narrowWedgeStartCutEndpoint, bulkRescaledPosition, s, mul_comm]
  have hR : spatialAffineSHEEndpoint 1 (-v) z (q y) = e := by
    have hpos (x : ℝ) : bulkRescaledPosition T 0 x = σ*x := by
      unfold bulkRescaledPosition σ landscapeSHESpatialScale
      ring
    apply Subtype.ext
    simp only [q,e,spatialAffineSHEEndpoint,spatialAffineOnTime,bulkRescaledEndpoints,
      narrowWedgeStartCutEndpoint,hpos,one_mul,neg_mul,hvS,hvT,mul_one,s]
    simp [mul_comm δ T]
  filter_upwards [
    F.ae_spatialAffineOnTime (by norm_num : (-1:ℝ)^2=1) 0 z,
    F.ae_spatialAffineOnTime (by norm_num : (1:ℝ)^2=1) (-v) z,
    F.ae_pos_full] with ω hωL hωR hPos
  have hleft := hωL (q 0)
  have hright := hωR (q y)
  rw [hL] at hleft
  rw [hR] at hright
  have hleft' : F.kernel e (ηL ω) = F.kernel (q 0) ω := by simpa using hleft
  have hr₀ : v^2*(T-s)/2/β = (y-δ*y)^2/(1-δ) := by
    have hTem : σ^2 = 2*T*β := landscape_scale_sq hT
    have hβ : β ≠ 0 := (landscapeSHEInverseTemperature_pos hT).ne'
    dsimp only [v]
    rw [div_pow,mul_pow,hTem,← hs]
    field_simp [hT.ne',hβ,(sub_pos.mpr hδ).ne']
  have hvsub : (q y).val.2.1-(q y).val.1.1 = v*(T-s) := by
    change bulkRescaledPosition T 0 y - bulkRescaledPosition T 0 (δ*y) = _
    have hpos (x : ℝ) : bulkRescaledPosition T 0 x = σ*x := by
      unfold bulkRescaledPosition σ landscapeSHESpatialScale
      ring
    rw [hpos,hpos,mul_sub,← hvS,← hvT]
    unfold s
    ring
  have hright' : F.kernel e (ηR ω) =
      exp (v^2*(T-s)/2) * F.kernel (q y) ω := by
    rw [hright,hvsub]
    congr 2
    have hTime : (q y).val.2.2 - (q y).val.1.2 = T - s := by
      change T*1-T*δ = _
      simp [s,mul_comm]
    rw [hTime]
    ring
  constructor
  · rw [hleft']
    change (log (F.kernel (q 0) ω)+T*(1-δ)/24)/β + (0-δ*0)^2/(1-δ) = _
    rw [hs]
    simp
  · rw [hright',log_mul (exp_pos _).ne' (hPos _).ne',log_exp]
    change (log (F.kernel (q y) ω)+T*(1-δ)/24)/β + (y-δ*y)^2/(1-δ) = _
    rw [hs,← hr₀]
    ring

private theorem tendstoInDistribution_pair_of_indep
    {X Y : ℕ → (NoiseTests → ℝ) → ℝ} {g : ℝ → ℝ} (mg : Measurable g)
    (mX : ∀ N, Measurable (X N)) (mY : ∀ N, Measurable (Y N))
    (hX : TendstoInDistribution X atTop g (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure)
    (hY : TendstoInDistribution Y atTop g (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure)
    (hI : ∀ N, IndepFun (X N) (Y N) whiteNoiseLaw) :
    TendstoInDistribution (fun N ω ↦ (X N ω,Y N ω)) atTop (fun p : ℝ × ℝ ↦ (g p.1,g p.2))
      (fun _ ↦ whiteNoiseLaw) (gueTracyWidomMeasure.prod gueTracyWidomMeasure) := by
  have h := tendstoInDistribution_prod_sources hX hY mX mg mY mg
  refine ⟨fun N ↦ ((mX N).prodMk (mY N)).aemeasurable, h.aemeasurable_limit,
    h.tendsto.congr' (Eventually.of_forall fun N ↦ ?_)⟩
  apply Subtype.ext
  exact (Measure.map_prod_map _ _ (mX N) (mY N)).symm.trans
    ((hI N).map_prod_eq_prod_map_map (mX N).aemeasurable (mY N).aemeasurable).symm

/-- At any fixed cut fraction, restored heights in two diverging directions
converge jointly to independent Tracy–Widom laws scaled by the retained
duration. The two killed approximants use disjoint noise regions. -/
theorem tendstoInDistribution_fullSHEParabolicHeight_cut_pair_of_divergingTarget
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (T y : ℕ → ℝ)
    (hT : ∀ N, 0 < T N) (hy : ∀ N, 0 < y N) (hScale : Tendsto T atTop atTop)
    (hFar : Tendsto y atTop atTop) {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < 1) :
    TendstoInDistribution (fun N ω ↦
      (fullSHEParabolicHeightAfterCut F (hT N) δ 0 hδ ω,
        fullSHEParabolicHeightAfterCut F (hT N) δ (y N) hδ ω))
      atTop (fun p : ℝ × ℝ ↦ (p.1*(1-δ)^(1/3:ℝ),p.2*(1-δ)^(1/3:ℝ)))
      (fun _ ↦ whiteNoiseLaw) (gueTracyWidomMeasure.prod gueTracyWidomMeasure) := by
  let σ (N : ℕ) := landscapeSHESpatialScale (T N)
  let β (N : ℕ) := landscapeSHEInverseTemperature (T N)
  let v (N : ℕ) := σ N*y N/T N
  let s (N : ℕ) := δ*T N
  let z (N : ℕ) := δ*σ N*y N/3
  let hz (N : ℕ) : 0 < z N := by
    have hσ : 0 < σ N := landscapeSHESpatialScale_pos (hT N)
    exact div_pos (mul_pos (mul_pos hδ₀ hσ) (hy N)) (by norm_num)
  let hst (N : ℕ) : s N < T N := by dsimp only [s]; nlinarith only [mul_pos (hT N) (sub_pos.mpr hδ)]
  let u (N : ℕ) := T N-s N
  let c := (1-δ)^(1/3:ℝ)
  have hc : 0 < c := rpow_pos_of_pos (sub_pos.mpr hδ) _
  have hu (N : ℕ) : u N = T N*(1-δ) := by unfold u s; ring
  have hU : Tendsto u atTop atTop := by
    exact (hScale.atTop_mul_const (sub_pos.mpr hδ)).congr (fun N ↦ (hu N).symm)
  have hβ : Tendsto β atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hScale).atTop_div_const
      (rpow_pos_of_pos two_pos _)
  have hr (N : ℕ) : z N / (u N)^(2/3:ℝ) =
      (δ*2^(1/3:ℝ)/(3*(1-δ)^(2/3:ℝ)))*y N := by
    rw [hu,mul_rpow (hT N).le (sub_pos.mpr hδ).le]
    dsimp only [z,σ,landscapeSHESpatialScale]
    field_simp [(rpow_pos_of_pos (hT N) (2/3:ℝ)).ne',
      (rpow_pos_of_pos (sub_pos.mpr hδ) (2/3:ℝ)).ne']
  have hRatio : Tendsto (fun N ↦ z N / (u N)^(2/3:ℝ)) atTop atTop := by
    simp_rw [hr]
    exact hFar.const_mul_atTop (by positivity)
  let ηL (N : ℕ) := reindexWhiteNoise
    (measurePreserving_spatialAffineOnTime (by norm_num : (-1:ℝ)^2=1) 0 (z N))
  let ηR (N : ℕ) := reindexWhiteNoise
    (measurePreserving_spatialAffineOnTime (by norm_num : (1:ℝ)^2=1) (-v N) (z N))
  have hL N : MeasurePreserving (ηL N) whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise _
  have hR N : MeasurePreserving (ηR N) whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise _
  let d (N : ℕ) : SHEEndpointDomain (Ici 0) :=
    ⟨((z N,s N),(z N,T N)),(hz N).le,(hz N).le,hst N⟩
  let e (N : ℕ) : SHEEndpointDomain univ :=
    ⟨((z N,s N),(z N,T N)),mem_univ _,mem_univ _,hst N⟩
  let g (N : ℕ) (p : ℝ) := (log p+u N/24)/β N
  let X (η : ℕ → (NoiseTests → ℝ) → (NoiseTests → ℝ)) (N : ℕ) (ω : NoiseTests → ℝ) :=
    g N (D.kernel (d N) (η N ω))
  have mg N : Measurable (g N) := (measurable_log.add_const _).div_const _
  have md N : Measurable (D.kernel (d N)) := mD.comp (measurable_const.prodMk measurable_id)
  have mX η (hη : ∀ N, MeasurePreserving (η N) whiteNoiseLaw whiteNoiseLaw) N :
      Measurable (X η N) := (mg N).comp ((md N).comp (hη N).measurable)
  have hXD η (hη : ∀ N, MeasurePreserving (η N) whiteNoiseLaw whiteNoiseLaw) :
      TendstoInDistribution (X η) atTop (fun p : ℝ ↦ p*c) (fun _ ↦ whiteNoiseLaw)
        gueTracyWidomMeasure := by
    have h := tendstoInDistribution_dirichlet_diagonal_slab_of_crossoverLaw
      D F mD mF hLaw z s T hz hst hU hRatio η hη
    have h' := tendstoInDistribution_affine_deterministic h (tendsto_const_nhds (x := c))
      (tendsto_const_nhds (x := (0:ℝ)))
    refine h'.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun p ↦ add_zero _)
    have hβu : landscapeSHEInverseTemperature (u N) = β N*c := by
      rw [hu,landscapeSHEInverseTemperature,mul_rpow (hT N).le (sub_pos.mpr hδ).le]
      dsimp only [β,c,landscapeSHEInverseTemperature]
      ring
    change (log (D.kernel (d N) (η N ω))+u N/24)/landscapeSHEInverseTemperature (u N)*c+0 =
      (log (D.kernel (d N) (η N ω))+u N/24)/β N
    rw [hβu,add_zero,div_mul_eq_div_div,div_mul_cancel₀ _ hc.ne']
  have hI (N : ℕ) : IndepFun (X ηL N) (X ηR N) whiteNoiseLaw := by
    have hv : 0 ≤ v N := by
      exact (div_pos (mul_pos (landscapeSHESpatialScale_pos (hT N)) (hy N)) (hT N)).le
    have hsep : 2*z N < v N*s N := by
      have hEq : v N*s N = 3*z N := by
        dsimp only [v,s,z]
        field_simp [(hT N).ne']
      rw [hEq]
      linarith only [hz N]
    exact (indepFun_dirichlet_opposedWalls D (hz N).le (hst N) hv hsep).comp (mg N) (mg N)
  have hi := tendstoInDistribution_pair_of_indep (measurable_id.mul_const c) (mX ηL hL) (mX ηR hR)
    (hXD ηL hL) (hXD ηR hR) hI
  let Y (y' : ℕ → ℝ) (N : ℕ) := fullSHEParabolicHeightAfterCut F (hT N) δ (y' N) hδ
  let L0 (_ : ℕ) : ℝ := 0
  have mY (y' : ℕ → ℝ) N : Measurable (Y y' N) :=
    measurable_fullSHEParabolicHeightAfterCut F mF (hT N) δ (y' N) hδ
  have hDiff η y' (hη : ∀ N, MeasurePreserving (η N) whiteNoiseLaw whiteNoiseLaw)
      (hEq : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, Y y' N ω = g N (F.kernel (e N) (η N ω))) :
      TendstoInMeasure whiteNoiseLaw (X η - Y y') atTop (fun _ ↦ 0) := by
    have h := tendstoInMeasure_log_dirichlet_sub_full_of_crossoverLaw D F mD mF hLaw
      z s T β hz hst hU hβ hRatio η hη
    refine TendstoInMeasure.congr_left ?_ h
    intro N
    filter_upwards [hEq N] with ω hw
    simp only [Pi.sub_apply,hw,X,g,← sub_div,add_sub_add_right_eq_sub,d,e]
  have hEq N := ae_fullSHEParabolicHeightAfterCut_eq_opposed F (hT N) hδ (y := y N) (z := z N)
  have hDl := hDiff ηL L0 hL (fun N ↦ (hEq N).mono fun _ hw ↦ hw.1)
  have hDr := hDiff ηR y hR (fun N ↦ (hEq N).mono fun _ hw ↦ hw.2)
  refine tendstoInDistribution_of_coupled_dist hi (fun N ↦ (mX ηL hL N).prodMk (mX ηR hR N))
    (fun N ↦ (mY L0 N).prodMk (mY y N)) ?_
  intro ε hε
  have hNear η y' (h : TendstoInMeasure whiteNoiseLaw (X η - Y y') atTop (fun _ ↦ 0)) :
      Tendsto (fun N ↦ whiteNoiseLaw.real {ω | ε ≤ dist (X η N ω) (Y y' N ω)}) atTop
        (𝓝 0) := by
    simpa only [Pi.sub_apply, Real.dist_eq, sub_zero] using
      (tendstoInMeasure_iff_measureReal_dist.mp h) ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using (hNear _ _ hDl).add (hNear _ _ hDr))
    (fun _ ↦ measureReal_nonneg) fun N ↦ by
      rw [show {ω | ε ≤ dist (X ηL N ω, X ηR N ω) (Y L0 N ω, Y y N ω)} =
        {ω | ε ≤ dist (X ηL N ω) (Y L0 N ω)} ∪ {ω | ε ≤ dist (X ηR N ω) (Y y N ω)} by
          ext ω
          simp only [Prod.dist_eq,le_max_iff,mem_ofPred_eq,mem_union]]
      exact measureReal_union_le _ _

end HalfSpaceKPZ.Polymer

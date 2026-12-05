module

public import HalfSpaceKPZ.Polymer.FullSpaceTemporalStartCut
public import HalfSpaceKPZ.Polymer.DirichletMovingSlabApproximation
import HalfSpaceKPZ.Polymer.KPZRankedLargeDuration

/-! # A Dirichlet approximation on either side of an endpoint ray -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The canonical coordinate map for the half-space with its wall a distance
`z` from the straight ray to the target. The sign chooses a side. -/
@[expose] noncomputable def rayDirichletCoordinates (ε T y z : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  spatialAffineOnTime ε (-ε*(landscapeSHESpatialScale T*y/T)) z

theorem measurePreserving_rayDirichletCoordinates {ε : ℝ} (hε : ε^2 = 1) (T y z : ℝ) :
    MeasurePreserving (rayDirichletCoordinates ε T y z) volume volume :=
  measurePreserving_spatialAffineOnTime hε _ _

theorem rayDirichlet_cut_time_lt {T δ : ℝ} (hT : 0 < T) (hδ : δ < 1) : δ*T < T := by
  simpa only [one_mul] using mul_lt_mul_of_pos_right hδ hT

/-- The ray-restored cut height expressed as a centered log kernel on the
time slab, using the noise on either side of the ray. -/
theorem ae_fullSHEParabolicHeightAfterCut_eq_ray
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    {T δ y z ε : ℝ} (hT : 0 < T) (hδ : δ < 1) (hε : ε^2 = 1) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      fullSHEParabolicHeightAfterCut F hT δ y hδ ω =
      (log (F.kernel ⟨((z,δ*T),(z,T)),mem_univ _,mem_univ _,rayDirichlet_cut_time_lt hT hδ⟩
        (reindexWhiteNoise (measurePreserving_rayDirichletCoordinates hε T y z) ω))+
        (T-δ*T)/24)/landscapeSHEInverseTemperature T := by
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  let v := σ*y/T
  let s := δ*T
  let u := T-s
  let q := bulkRescaledEndpoints hT 0 (narrowWedgeStartCutEndpoint δ y hδ)
  let e : SHEEndpointDomain univ :=
    ⟨((z,s),(z,T)),mem_univ _,mem_univ _,rayDirichlet_cut_time_lt hT hδ⟩
  let η := reindexWhiteNoise (measurePreserving_rayDirichletCoordinates hε T y z)
  have hs : u = T*(1-δ) := by unfold u s; ring
  have hvS : v*s = σ*(δ*y) := by dsimp only [v,s]; field_simp
  have hvT : v*T = σ*y := by dsimp only [v]; rw [div_mul_cancel₀ _ hT.ne']
  have hpos (x : ℝ) : bulkRescaledPosition T 0 x = σ*x := by
    unfold bulkRescaledPosition σ landscapeSHESpatialScale
    ring
  have hQ : q.val = ((v*s,s),(v*T,T)) := by
    simp only [q,bulkRescaledEndpoints,narrowWedgeStartCutEndpoint,hpos,hvS,hvT,mul_one,s]
    rw [mul_comm T δ]
  have hA : spatialAffineSHEEndpoint ε (-ε*v) z q = e := by
    apply Subtype.ext
    change (spatialAffineOnTime ε (-ε*v) z q.val.1,spatialAffineOnTime ε (-ε*v) z q.val.2) = _
    rw [hQ]
    unfold spatialAffineOnTime e
    congr 2 <;> ring
  filter_upwards [F.ae_spatialAffineOnTime hε (-ε*v) z,F.ae_pos_full] with ω hω hP
  have heq := hω q
  rw [hA,hQ] at heq
  have hExp : -ε*(-ε*v)*(v*T-v*s)-(-ε*v)^2*(T-s)/2 = v^2*u/2 := by
    have hf : -ε*(-ε*v)*(v*T-v*s)-(-ε*v)^2*(T-s)/2 = ε^2*(v^2*u/2) := by
      unfold u
      ring
    rw [hf,hε,one_mul]
  rw [hExp] at heq
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hScale : σ^2 = 2*T*β :=
    (div_eq_iff (mul_ne_zero two_ne_zero hT.ne')).mp (landscapeSHESpatialScale_sq_div hT) |>.trans
      (by ring)
  have hr : v^2*u/2/β = (y-δ*y)^2/(1-δ) := by
    dsimp only [v]
    rw [div_pow,mul_pow,hScale,hs]
    field_simp [hT.ne',hβ.ne',(sub_pos.mpr hδ).ne']
  change (log (F.kernel q ω) + T*(1-δ)/24)/β + (y-δ*y)^2/(1-δ) =
    (log (F.kernel e (η ω))+u/24)/β
  have hK : F.kernel e (η ω) = exp (v^2*u/2)*F.kernel q ω := heq
  rw [hK,log_mul (exp_pos _).ne' (hP q).ne',log_exp,hs,← hr,hs]
  ring

/-- A normalized killed-kernel proxy for a restored cut height, using only
the noise on a specified side of its straight ray. -/
@[expose] noncomputable def dirichletRayHeight
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    {T δ z ε : ℝ} (hT : 0 < T) (hδ : δ < 1) (hz : 0 ≤ z) (hε : ε^2 = 1) (y : ℝ) :
    (NoiseTests → ℝ) → ℝ := fun ω ↦
  (log (D.kernel ⟨((z,δ*T),(z,T)),hz,hz,rayDirichlet_cut_time_lt hT hδ⟩
    (reindexWhiteNoise (measurePreserving_rayDirichletCoordinates hε T y z) ω))+
      (T-δ*T)/24)/landscapeSHEInverseTemperature T

theorem measurable_dirichletRayHeight
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel))
    {T δ z ε : ℝ} (hT : 0 < T) (hδ : δ < 1) (hz : 0 ≤ z) (hε : ε^2 = 1) (y : ℝ) :
    Measurable (dirichletRayHeight D hT hδ hz hε y) := by
  let e : SHEEndpointDomain (Ici 0) :=
    ⟨((z,δ*T),(z,T)),hz,hz,rayDirichlet_cut_time_lt hT hδ⟩
  have hm : Measurable (D.kernel e) := mD.comp (measurable_const.prodMk measurable_id)
  have hn := (measurePreserving_reindexWhiteNoise
    (measurePreserving_rayDirichletCoordinates hε T y z)).measurable
  exact (((measurable_log.comp (hm.comp hn)).add_const _).div_const _)

/-- For a positive fixed cut fraction and walls far away in bridge units,
the normalized Dirichlet proxy is close in probability to the actual
restored height at the same cut. There is no assumption on target motion. -/
theorem tendstoInMeasure_dirichletRayHeight_sub_cut_of_crossoverLaw
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (T y z : ℕ → ℝ)
    (hT : ∀ N, 0 < T N) (hz : ∀ N, 0 < z N) (hScale : Tendsto T atTop atTop)
    {δ ε : ℝ} (hδ : δ < 1) (hε : ε^2 = 1)
    (hRatio : Tendsto (fun N ↦ z N / (T N-δ*T N)^(2/3:ℝ)) atTop atTop) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦
      dirichletRayHeight D (hT N) hδ (hz N).le hε (y N) ω -
        fullSHEParabolicHeightAfterCut F (hT N) δ (y N) hδ ω) atTop (fun _ ↦ 0) := by
  let s (N : ℕ) := δ*T N
  let β (N : ℕ) := landscapeSHEInverseTemperature (T N)
  let η (N : ℕ) := reindexWhiteNoise (measurePreserving_rayDirichletCoordinates hε (T N) (y N) (z N))
  have hU : Tendsto (fun N ↦ T N-s N) atTop atTop :=
    (hScale.atTop_mul_const (sub_pos.mpr hδ)).congr (fun N ↦ by unfold s; ring)
  have hβ : Tendsto β atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hScale).atTop_div_const
      (rpow_pos_of_pos two_pos _)
  have h := tendstoInMeasure_log_dirichlet_sub_full_of_crossoverLaw D F mD mF hLaw
    z s T β hz (fun N ↦ rayDirichlet_cut_time_lt (hT N) hδ) hU hβ hRatio η
    (fun _ ↦ measurePreserving_reindexWhiteNoise _)
  refine TendstoInMeasure.congr_left ?_ h
  intro N
  filter_upwards [ae_fullSHEParabolicHeightAfterCut_eq_ray F (hT N) hδ hε (y := y N) (z := z N)]
    with ω hw
  simp only [hw,dirichletRayHeight,← sub_div,add_sub_add_right_eq_sub,s,β,η]

end HalfSpaceKPZ.Polymer

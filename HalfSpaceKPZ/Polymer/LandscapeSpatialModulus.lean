module

public import HalfSpaceKPZ.Polymer.FullSpaceSpatialTails
public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition

/-! # Spatial window estimates on the landscape scaling -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A fixed source space-time point is translated to the origin on the
same white-noise probability space. The profile carries the exact duration
and inverse-temperature factors. -/
theorem exists_measurePreserving_landscapeSHE_spatial_recenter
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    {T : ℝ} (hT : 0 < T) (a s t : ℝ) (hst : s < t) :
    let σ := landscapeSHESpatialScale T
    let β := landscapeSHEInverseTemperature T
    let d := T*(t-s)
    let S := d^(1/3:ℝ)
    let hd : 0 < d := mul_pos hT (sub_pos.mpr hst)
    ∃ η : (NoiseTests → ℝ) → (NoiseTests → ℝ),
      MeasurePreserving η whiteNoiseLaw whiteNoiseLaw ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : ℝ,
        landscapeSHEHeight F hT ⟨((a,s),(a+S^2*u/σ,t)),mem_univ _,mem_univ _,hst⟩ (η ω) =
          S/β*fullSHEFixedTimeSpatialHeight hd F u ω := by
  intro σ β d S hd
  have hS : 0 < S := rpow_pos_of_pos hd _
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  let e (u : ℝ) : SHEEndpointDomain univ := ⟨((0,0),(S^2*u,d)),mem_univ _,mem_univ _,hd⟩
  let e' (u : ℝ) : SHEEndpointDomain univ := ⟨((a,s),(a+S^2*u/σ,t)),mem_univ _,mem_univ _,hst⟩
  let A := spatialAffineSHEEndpoint 1 0 (σ*a)
  let B := shiftSHEEndpointTime (S := univ) (T*s)
  let ps := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) 0 (σ*a)
  let pt := measurePreserving_shiftTime (T*s)
  let φ := reindexWhiteNoise ps
  let ψ := reindexWhiteNoise pt
  have hφ := measurePreserving_reindexWhiteNoise ps
  have hψ := measurePreserving_reindexWhiteNoise pt
  refine ⟨ψ ∘ φ,hψ.comp hφ,?_⟩
  filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) 0 (σ*a),
    hφ.quasiMeasurePreserving.ae (F.ae_shiftTime (T*s))] with ω hs ht u
  have hsp (x : ℝ) : bulkRescaledPosition T 0 x = σ*x := by
    unfold bulkRescaledPosition σ landscapeSHESpatialScale
    ring
  have ht' : d+T*s = T*t := by unfold d; ring
  have hA : σ*(a+S^2*u/σ) = S^2*u+σ*a := by field_simp [hσ.ne']; ring
  have he : B (A (e u)) = bulkRescaledEndpoints hT 0 (e' u) := by
    apply Subtype.ext
    simp [A,B,e,e',spatialAffineSHEEndpoint,spatialAffineOnTime,shiftSHEEndpointTime,shiftTime,
      bulkRescaledEndpoints,hsp,ht',hA,add_comm]
  have h1 : F.kernel (A (e u)) (φ ω) = F.kernel (e u) ω := by
    simpa only [A,φ,ps,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_div,
      sub_zero,neg_zero,exp_zero,one_mul] using hs (e u)
  have h2 : F.kernel (bulkRescaledEndpoints hT 0 (e' u)) (ψ (φ ω)) =
      F.kernel (A (e u)) (φ ω) := by
    simpa only [B,ψ,pt,he] using ht (A (e u))
  change (log (F.kernel (bulkRescaledEndpoints hT 0 (e' u)) (ψ (φ ω)))+d/24)/β =
    S/β*((log (F.kernel (e u) ω)+d/24)/S)
  rw [h2,h1]
  field_simp [hS.ne']

/-- The terminal spatial modulus on the landscape scaling. The window has
length `S²/(σ*A⁴)`, and the failure probability is exponentially small
in `L*A`. On time slabs with duration bounded below this bound is summable
over polynomially many windows. -/
theorem exists_landscapeSHE_terminalSpatialWindow_modulus_exp_bound_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c B L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < L₀ ∧
      ∀ {T : ℝ} (hT : 0 < T) (a s t x R A L : ℝ) (hst : s < t),
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let d := T*(t-s)
      let S := d^(1/3:ℝ)
      4 ≤ (d/2)^(1/3:ℝ) → |σ*(x-a)/S^2|+1 ≤ R → 1 ≤ A → L₀ ≤ L → 64*(R+1) ≤ L →
      let H (y : ℝ) := landscapeSHEHeight F hT ⟨((a,s),(y,t)),mem_univ _,mem_univ _,hst⟩
      whiteNoiseLaw {ω | ∃ y ∈ Icc x (x+S^2/(σ*A^4)), S/β*(B*L/A) < |H y ω-H x ω|} ≤
      ENNReal.ofReal (C*exp (-c*L*A)) := by
  obtain ⟨C,c,B,L₀,hC,hc,hB,hL₀,hWindow⟩ :=
    exists_fullSHESpatialWindow_modulus_exp_bound_of_crossoverLaw F mF hLaw
  refine ⟨C,c,B,L₀,hC,hc,hB,hL₀,?_⟩
  intro T hT a s t x R A L hst σ β d S hκ hR hA hL hRL H
  have hd : 0 < d := mul_pos hT (sub_pos.mpr hst)
  have hS : 0 < S := rpow_pos_of_pos hd _
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  let c₁ := S/β
  have hc₁ : 0 < c₁ := div_pos hS hβ
  let w := S^2/σ
  have hw : 0 < w := div_pos (sq_pos_of_pos hS) hσ
  have hA₀ : 0 < A := by linarith
  let z := σ*(x-a)/S^2
  let G := fullSHEFixedTimeSpatialHeight hd F
  let U := {ω | ∃ y ∈ Icc x (x+S^2/(σ*A^4)), c₁*(B*L/A) < |H y ω-H x ω|}
  let V := {ω | ∃ u ∈ Icc z (z+1/A^4), B*L/A < |G u ω-G z ω|}
  obtain ⟨η,hη,hShift⟩ := exists_measurePreserving_landscapeSHE_spatial_recenter F hT a s t hst
  have mH (y : ℝ) : Measurable (H y) := by
    unfold H landscapeSHEHeight
    exact (((mF.comp (measurable_const.prodMk measurable_id)).log).add_const _).div_const _
  have hcH : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun y => H y ω) := by
    let e (y : ℝ) : SHEEndpointDomain univ := ⟨((a,s),(y,t)),mem_univ _,mem_univ _,hst⟩
    have he : Continuous e := (continuous_const.prodMk (continuous_id.prodMk continuous_const)).subtype_mk _
    have hE : Continuous (fun y => bulkRescaledEndpoints hT 0 (e y)) :=
      (continuous_bulkRescaledEndpoints hT 0).comp he
    filter_upwards [F.ae_continuous_and_holder,F.ae_pos_full] with ω hCω hp
    change Continuous (fun y => (log (F.kernel (bulkRescaledEndpoints hT 0 (e y)) ω)+d/24)/β)
    exact ((((hCω.1.comp hE).log (fun y => (hp _).ne')).add_const _).div_const _)
  have hAB : x ≤ x+S^2/(σ*A^4) := le_add_of_nonneg_right (by positivity)
  have mU : NullMeasurableSet U whiteNoiseLaw := nullMeasurableSet_spatial_exists_gt _
    (fun y ω => |H y ω-H x ω|) (fun y => continuous_abs.measurable.comp ((mH y).sub (mH x)))
    (hcH.mono fun ω hω => (hω.sub continuous_const).abs) hAB _
  have hW (v : ℝ) : w*v = S^2*v/σ := by unfold w; ring
  have hX : a+w*z = x := by unfold w z; field_simp [hσ.ne',hS.ne']; ring
  have hWidth : w*(1/A^4) = S^2/(σ*A^4) := by unfold w; ring
  have hEq : η ⁻¹' U =ᵐ[whiteNoiseLaw] V := by
    filter_upwards [hShift] with ω hω
    have h (v : ℝ) : H (a+w*v) (η ω) = c₁*G v ω := by rw [hW]; exact hω v
    have h' : H x (η ω) = c₁*G z ω := hX ▸ h z
    constructor
    · rintro ⟨y,hy,hy'⟩
      let v := (y-a)/w
      have hY : a+w*v = y := by unfold v; field_simp [hw.ne']; ring
      have hY₁ : z ≤ v := le_of_mul_le_mul_left (by linarith [hy.1] : w*z ≤ w*v) hw
      have hY₂ : v ≤ z+1/A^4 := le_of_mul_le_mul_left (by
        rw [mul_add,hWidth]
        linarith [hy.2] : w*v ≤ w*(z+1/A^4)) hw
      have hh := h v
      rw [hY] at hh
      rw [hh,h',← mul_sub,abs_mul,abs_of_pos hc₁] at hy'
      exact ⟨v,⟨hY₁,hY₂⟩,(mul_lt_mul_iff_of_pos_left hc₁).mp hy'⟩
    · rintro ⟨v,hv,hv'⟩
      have hv₁ := mul_le_mul_of_nonneg_left hv.1 hw.le
      have hv₂ := mul_le_mul_of_nonneg_left hv.2 hw.le
      rw [mul_add,hWidth] at hv₂
      refine ⟨a+w*v,⟨by linarith,by linarith⟩,?_⟩
      rw [h,h',← mul_sub,abs_mul,abs_of_pos hc₁]
      exact mul_lt_mul_of_pos_left hv' hc₁
  calc
    whiteNoiseLaw U = whiteNoiseLaw (η ⁻¹' U) := (hη.measure_preimage mU).symm
    _ = whiteNoiseLaw V := measure_congr hEq
    _ ≤ _ := hWindow hd hκ z R A L hR hA hL hRL

end HalfSpaceKPZ.Polymer

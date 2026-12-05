module

public import HalfSpaceKPZ.Polymer.LandscapeSpatialModulus

/-! # Exact shear invariance after the landscape parabolic correction -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The deterministic parabolic cost in the landscape normalization. -/
@[expose] def landscapeParabolicCost (e : SHEEndpointDomain univ) : ℝ :=
  (e.val.2.1-e.val.1.1)^2/(e.val.2.2-e.val.1.2)

/-- The landscape-scaled SHE log height with this parabolic cost removed. -/
@[expose] def landscapeParabolicSHEHeight
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (e : SHEEndpointDomain univ) (ω : NoiseTests → ℝ) : ℝ :=
  landscapeSHEHeight Z hT e ω+landscapeParabolicCost e

theorem continuous_landscapeParabolicCost : Continuous landscapeParabolicCost := by
  unfold landscapeParabolicCost
  exact ((continuous_subtypeVal.snd.fst.sub continuous_subtypeVal.fst.fst).pow 2).div
    (continuous_subtypeVal.snd.snd.sub continuous_subtypeVal.fst.snd)
    (fun e => (sub_pos.mpr e.property.2.2).ne')

/-- In the manuscript normalization the multiplicative shear correction
is exactly canceled by the deterministic parabolic cost. The noise
transformation works simultaneously over all endpoints. -/
theorem exists_measurePreserving_landscapeParabolicSHEHeight_shear
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T) (v r : ℝ) :
    ∃ η : (NoiseTests → ℝ) → (NoiseTests → ℝ),
      MeasurePreserving η whiteNoiseLaw whiteNoiseLaw ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        landscapeParabolicSHEHeight Z hT
          (spatialAffineSHEEndpoint 1 v r e) (η ω) = landscapeParabolicSHEHeight Z hT e ω := by
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  let u := σ*v/T
  let p := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) u (σ*r)
  let η := reindexWhiteNoise p
  have hη := measurePreserving_reindexWhiteNoise p
  refine ⟨η,hη,?_⟩
  filter_upwards [Z.ae_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) u (σ*r),Z.ae_pos_full]
    with ω hK hPos e
  let e' := spatialAffineSHEEndpoint 1 v r e
  let B := bulkRescaledEndpoints hT 0
  let x := e.val.1.1
  let y := e.val.2.1
  let s := e.val.1.2
  let t := e.val.2.2
  let d := t-s
  have hd : 0 < d := sub_pos.mpr e.property.2.2
  have hRes (x : ℝ) : bulkRescaledPosition T 0 x = σ*x := by
    unfold bulkRescaledPosition σ landscapeSHESpatialScale
    ring
  have hA : spatialAffineSHEEndpoint 1 u (σ*r) (B e) = B e' := by
    have hf (z t : ℝ) : σ*z+u*(T*t)+σ*r = σ*(z+v*t+r) := by
      unfold u
      rw [show σ*v/T*(T*t) = σ*v*t by field_simp [hT.ne']]
      ring
    apply Subtype.ext
    simp [B,e',bulkRescaledEndpoints,spatialAffineSHEEndpoint,spatialAffineOnTime,hRes,hf]
  have hTy : σ^2 = 2*T*β := by
    let γ := (2:ℝ)^(1/3:ℝ)
    have hγ : 0 < γ := rpow_pos_of_pos two_pos _
    have hγ₃ : γ^3 = 2 := by
      unfold γ
      rw [← rpow_mul_natCast two_pos.le,show (1/3:ℝ)*↑(3:ℕ)=1 by norm_num,rpow_one]
    change (γ*T^(2/3:ℝ))^2 = 2*T*(T^(1/3:ℝ)/γ)
    rw [mul_pow,← rpow_mul_natCast hT.le,show (2/3:ℝ)*↑(2:ℕ)=1+1/3 by norm_num,
      rpow_add hT,rpow_one,← hγ₃]
    field_simp [hγ.ne']
  have hFormula := hK (B e)
  rw [hA] at hFormula
  have hK' : Z.kernel (B e') (η ω) =
      exp (-u*(σ*y-σ*x)-u^2*(T*d)/2)*Z.kernel (B e) ω := by
    have ht : T*t-T*s = T*d := by unfold d; ring
    simpa only [B,η,p,x,y,s,t,bulkRescaledEndpoints,Prod.fst,Prod.snd,hRes,ht,neg_one_mul] using hFormula
  have hH : landscapeSHEHeight Z hT e' (η ω) =
      landscapeSHEHeight Z hT e ω + (-2*v*(y-x)-v^2*d) := by
    change (log (Z.kernel (B e') (η ω))+T*d/24)/β =
      (log (Z.kernel (B e) ω)+T*d/24)/β + (-2*v*(y-x)-v^2*d)
    rw [hK',log_mul (exp_pos _).ne' (hPos _).ne',log_exp]
    have hFac : (-u*(σ*y-σ*x)-u^2*(T*d)/2)/β = -2*v*(y-x)-v^2*d := by
      have hNum : -u*(σ*y-σ*x)-u^2*(T*d)/2 =
          (σ^2/T)*(-v*(y-x)-v^2*d/2) := by
        unfold u
        field_simp [hT.ne']
      rw [hNum,hTy]
      field_simp [hT.ne',hβ.ne']
    rw [← hFac]
    ring
  have hCost : landscapeParabolicCost e' = landscapeParabolicCost e+2*v*(y-x)+v^2*d := by
    have he : (y+v*t+r)-(x+v*s+r) = (y-x)+v*d := by unfold d; ring
    unfold landscapeParabolicCost e'
    simp only [spatialAffineSHEEndpoint,spatialAffineOnTime,one_mul]
    change ((y+v*t+r)-(x+v*s+r))^2/d = (y-x)^2/d+2*v*(y-x)+v^2*d
    rw [he]
    field_simp [hd.ne']
    ring
  unfold landscapeParabolicSHEHeight
  rw [hH,hCost]
  ring

end HalfSpaceKPZ.Polymer

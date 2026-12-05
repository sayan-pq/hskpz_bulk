module

public import HalfSpaceKPZ.Polymer.FullSpaceOnePointTails

/-! # One-point tail estimates at the equal-space bridge endpoints -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Translation in space and time preserves the law of the full-space
diagonal kernel at its observation duration. -/
theorem map_full_diagonal_eq_origin_duration (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) {s t : ℝ} (hst : s < t) :
    whiteNoiseLaw.map (F.kernel ⟨((x,s),(x,t)),mem_univ _,mem_univ _,hst⟩) =
      whiteNoiseLaw.map (F.kernel ⟨((0,0),(0,t-s)),mem_univ _,mem_univ _,sub_pos.mpr hst⟩) := by
  let e₀ : SHEEndpointDomain univ := ⟨((x,0),(x,t-s)),mem_univ _,mem_univ _,sub_pos.mpr hst⟩
  let e : SHEEndpointDomain univ := ⟨((x,s),(x,t)),mem_univ _,mem_univ _,hst⟩
  let ν := measurePreserving_shiftTime s
  let η := reindexWhiteNoise ν
  have hp : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise ν
  have he : shiftSHEEndpointTime s e₀ = e := by
    apply Subtype.ext
    simp [shiftSHEEndpointTime,shiftTime,e₀,e]
  have hae : F.kernel e ∘ η =ᵐ[whiteNoiseLaw] F.kernel e₀ := by
    filter_upwards [F.ae_shiftTime s] with ω hω
    simpa only [Function.comp_apply,η,ν,← he] using hω e₀
  have hm : Measurable (F.kernel e) := mF.comp (measurable_const.prodMk measurable_id)
  change whiteNoiseLaw.map (F.kernel e) = _
  calc
    _ = whiteNoiseLaw.map (F.kernel e ∘ η) := by rw [← Measure.map_map hm hp.measurable,hp.map_eq]
    _ = whiteNoiseLaw.map (F.kernel e₀) := Measure.map_congr hae
    _ = _ := map_full_diagonal_eq_origin F mF (sub_pos.mpr hst) x

/-- The inverse-square endpoint tails used by the annealed increment
estimate follow from the exact finite-time narrow-wedge Laplace law. -/
theorem exists_fullSHE_endpoint_height_tails_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x s t : ℝ), s < t → 4 ≤ ((t-s)/2)^(1/3:ℝ) → ∀ z : ℝ, 0 < z →
      let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω (x,s) (x,t)
      whiteNoiseLaw {ω | Q ω < ENNReal.ofReal (exp (-(t-s)/24-z*(t-s)^(1/3:ℝ)))} +
        whiteNoiseLaw {ω | ENNReal.ofReal (exp (-(t-s)/24+z*(t-s)^(1/3:ℝ))) < Q ω} ≤
          ENNReal.ofReal (C/z^2) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHE_origin_height_exp_tails_of_crossoverLaw F mF hLaw
  refine ⟨2*C/c^2,by positivity,?_⟩
  intro x s t hst hκ z hz
  let T := t-s
  let S := T^(1/3:ℝ)
  let e₀ : SHEEndpointDomain univ := ⟨((0,0),(0,T)),mem_univ _,mem_univ _,sub_pos.mpr hst⟩
  let e : SHEEndpointDomain univ := ⟨((x,s),(x,t)),mem_univ _,mem_univ _,hst⟩
  let X (ω : NoiseTests → ℝ) := F.kernel e₀ ω
  let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω (x,s) (x,t)
  let L := exp (-T/24-z*S)
  let U := exp (-T/24+z*S)
  have hS : 0 < S := rpow_pos_of_pos (sub_pos.mpr hst) _
  have hLU : L < U := Real.exp_lt_exp.mpr (show -T/24-z*S < -T/24+z*S by linarith [mul_pos hz hS])
  have hQ : Q = fun ω ↦ ENNReal.ofReal (F.kernel e ω) := by
    funext ω
    unfold Q
    rw [quenchedSpaceTimeKernel,dite_eq_left hst]
  have mK (p : SHEEndpointDomain univ) : Measurable (F.kernel p) := mF.comp (measurable_const.prodMk measurable_id)
  have hMap : whiteNoiseLaw.map Q = whiteNoiseLaw.map (fun ω ↦ ENNReal.ofReal (X ω)) := by
    rw [hQ]
    change whiteNoiseLaw.map (ENNReal.ofReal ∘ F.kernel e) = whiteNoiseLaw.map (ENNReal.ofReal ∘ F.kernel e₀)
    rw [← Measure.map_map ENNReal.measurable_ofReal (mK e),← Measure.map_map ENNReal.measurable_ofReal (mK e₀)]
    exact congrArg (fun μ : Measure ℝ ↦ μ.map ENNReal.ofReal) (map_full_diagonal_eq_origin_duration F mF x hst)
  let A : Set ℝ≥0∞ := Iio (ENNReal.ofReal L)
  let B : Set ℝ≥0∞ := Ioi (ENNReal.ofReal U)
  have mQ : Measurable Q := by rw [hQ]; exact (mK e).ennreal_ofReal
  have mX : Measurable (fun ω ↦ ENNReal.ofReal (X ω)) := (mK e₀).ennreal_ofReal
  have hsum : whiteNoiseLaw {ω | Q ω < ENNReal.ofReal L} + whiteNoiseLaw {ω | ENNReal.ofReal U < Q ω} =
      whiteNoiseLaw {ω | z < |(log (X ω)+T/24)/S|} := by
    change whiteNoiseLaw (Q ⁻¹' A) + whiteNoiseLaw (Q ⁻¹' B) = _
    rw [← Measure.map_apply mQ measurableSet_Iio,← Measure.map_apply mQ measurableSet_Ioi,hMap]
    let Y := fun ω ↦ ENNReal.ofReal (X ω)
    have hdis : Disjoint (Y ⁻¹' A) (Y ⁻¹' B) := by
      apply disjoint_left.mpr
      intro ω h₁ h₂
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hLU.le) (h₂.trans h₁)
    rw [Measure.map_apply mX measurableSet_Iio,Measure.map_apply mX measurableSet_Ioi,
      ← measure_union hdis (mX measurableSet_Ioi)]
    apply measure_congr
    filter_upwards [F.ae_pos_full] with ω hp
    have hX : 0 < X ω := hp e₀
    change (ENNReal.ofReal (X ω) < ENNReal.ofReal L ∨ ENNReal.ofReal U < ENNReal.ofReal (X ω)) ↔
      z < |(log (X ω)+T/24)/S|
    rw [ENNReal.ofReal_lt_ofReal_iff (exp_pos _),ENNReal.ofReal_lt_ofReal_iff hX,
      lt_abs,lt_div_iff₀ hS,lt_neg,div_lt_iff₀ hS]
    have h₁ : X ω < L ↔ log (X ω) < -T/24-z*S := by
      rw [← exp_log hX,show L = exp (-T/24-z*S) from rfl,exp_lt_exp,exp_log hX]
    have h₂ : U < X ω ↔ -T/24+z*S < log (X ω) := by
      rw [← exp_log hX,show U = exp (-T/24+z*S) from rfl,exp_lt_exp,exp_log hX]
    rw [h₁,h₂]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  change whiteNoiseLaw {ω | Q ω < ENNReal.ofReal L} + whiteNoiseLaw {ω | ENNReal.ofReal U < Q ω} ≤ _
  rw [hsum]
  refine (hTail T (sub_pos.mpr hst) hκ z hz.le).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hp := Real.pow_div_factorial_le_exp (c*z) (mul_nonneg hc.le hz.le) 2
  norm_num at hp
  rw [show -c*z = -(c*z) by ring,exp_neg]
  have hI : (exp (c*z))⁻¹ ≤ (2:ℝ)/(c*z)^2 := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hp
  refine (mul_le_mul_of_nonneg_left hI hC.le).trans_eq ?_
  field_simp [hc.ne',hz.ne']

end HalfSpaceKPZ.Polymer

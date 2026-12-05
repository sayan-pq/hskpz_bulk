module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgePositiveHalfLine
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Occupied Hermite soft-edge convergence from the bilateral heat transforms -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem integrableOn_Ioi_exp_nonpos {μ : Measure ℝ} [IsFiniteMeasure μ] {d : ℝ} (hd : d ≤ 0) :
    IntegrableOn (fun r : ℝ => exp (d*r)) (Ioi 0) μ := by
  have hM : Continuous (fun r : ℝ => exp (d*r)) := by fun_prop
  refine (integrable_const (μ := μ.restrict (Ioi 0)) (1:ℝ)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with r hr
  change 0 < r at hr
  change ‖exp (d*r)‖ ≤ 1
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hd hr.le)

private theorem integralOn_Ioi_hermiteTiltedSpectralMeasure (n : ℕ) {a : ℝ} (ha : 0 < a)
    (x y c d : ℝ) (hd : d ≤ 0) :
    (∫ r in Ioi (0:ℝ),exp (d*r) ∂hermiteTiltedSpectralMeasure n a x y c) =
      ∑ i ∈ range (n+1), hermiteSoftEdgeSpatialMesh (n+1)*exp ((a+d)*hermiteSoftEdgeSpectralCoordinate n i)*
        hermiteSoftEdgeSpectralSquare n i x y c := by
  have := isFiniteMeasure_hermiteTiltedSpectralMeasure n ha x y c
  let G := (Ioi (0:ℝ)).indicator (fun r : ℝ => exp (d*r))
  let w (i : ℕ) := hermiteSoftEdgeSpatialMesh (n+1)*exp (a*hermiteSoftEdgeSpectralCoordinate n i)*
    hermiteSoftEdgeSpectralSquare n i x y c
  have hI : Integrable G (hermiteTiltedSpectralMeasure n a x y c) :=
    integrable_indicator_iff measurableSet_Ioi |>.2 (integrableOn_Ioi_exp_nonpos hd)
  have hw (i : ℕ) : 0 ≤ w i := by unfold w hermiteSoftEdgeSpectralSquare hermiteSoftEdgeSpatialMesh; positivity
  rw [←integral_indicator measurableSet_Ioi]
  change (∫ r,G r ∂Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (hermiteSoftEdgeSpectralCoordinate n i))) = _
  have hTerm (i : ℕ) : (∫ r,G r ∂(ENNReal.ofReal (w i) • Measure.dirac (hermiteSoftEdgeSpectralCoordinate n i))) =
      w i*G (hermiteSoftEdgeSpectralCoordinate n i) := by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i),smul_eq_mul]
  refine (integral_sum_measure (μ := fun i => ENNReal.ofReal (w i) •
    Measure.dirac (hermiteSoftEdgeSpectralCoordinate n i)) hI).trans ((tsum_congr hTerm).trans ?_)
  rw [tsum_eq_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    have he := (hermiteSoftEdgeSpectralCoordinate_pos_iff n i).2 (mem_range.mp hi)
    dsimp only [G,w]
    rw [indicator_of_mem (show hermiteSoftEdgeSpectralCoordinate n i ∈ Set.Ioi (0:ℝ) from he),add_mul,exp_add]
    ring
  · intro i hi
    have he : hermiteSoftEdgeSpectralCoordinate n i ∉ Set.Ioi (0:ℝ) :=
      fun h => hi (mem_range.mpr ((hermiteSoftEdgeSpectralCoordinate_pos_iff n i).1 h))
    dsimp only [G]
    rw [indicator_of_notMem he,mul_zero]

private theorem airyTilted_density_times_exp (a x y c d r : ℝ) :
    airyTiltedSpectralDensity a x y c r*exp (d*r) = airyTiltedSpectralDensity (a+d) x y c r := by
  simp only [airyTiltedSpectralDensity,add_mul,exp_add]
  ring

private theorem integrableOn_Ioi_airyTiltedDensity {a : ℝ} (ha : 0 < a) (x y c d : ℝ) (hd : d ≤ 0) :
    IntegrableOn (airyTiltedSpectralDensity (a+d) x y c) (Ioi 0) := by
  have := isFiniteMeasure_airyTiltedSpectralMeasure ha x y c
  have h : IntegrableOn (fun r : ℝ => exp (d*r)) (Ioi 0) (airyTiltedSpectralMeasure a x y c) := integrableOn_Ioi_exp_nonpos hd
  unfold IntegrableOn airyTiltedSpectralMeasure at h
  rw [restrict_withDensity measurableSet_Ioi] at h
  have hm : Measurable fun r => ENNReal.ofReal (airyTiltedSpectralDensity a x y c r) :=
    (continuous_airyTiltedSpectralDensity a x y c).measurable.ennreal_ofReal
  have hI := (integrable_withDensity_iff_integrable_smul' (μ := volume.restrict (Ioi (0:ℝ))) hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 h
  have h₀ (r : ℝ) : 0 ≤ airyTiltedSpectralDensity a x y c r := by unfold airyTiltedSpectralDensity; positivity
  simp_rw [ENNReal.toReal_ofReal (h₀ _),smul_eq_mul,airyTilted_density_times_exp] at hI
  exact hI

private theorem integralOn_Ioi_airyTiltedSpectralMeasure (a x y c d : ℝ) :
    (∫ r in Ioi (0:ℝ),exp (d*r) ∂airyTiltedSpectralMeasure a x y c) =
      ∫ r in Ioi (0:ℝ),airyTiltedSpectralDensity (a+d) x y c r := by
  unfold airyTiltedSpectralMeasure
  rw [restrict_withDensity measurableSet_Ioi,integral_withDensity_eq_integral_toReal_smul
    (continuous_airyTiltedSpectralDensity a x y c).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h₀ (r : ℝ) : 0 ≤ airyTiltedSpectralDensity a x y c r := by unfold airyTiltedSpectralDensity; positivity
  simp_rw [ENNReal.toReal_ofReal (h₀ _),smul_eq_mul,airyTilted_density_times_exp]

/-- The occupied Hermite sum converges pointwise to the positive spectral
Airy integral at every pair of space-time points. -/
theorem tendsto_hermiteSoftEdgeOccupiedKernel {k : ℕ} (t : Fin k → ℝ) (p q : Fin k × ℝ) :
    Tendsto (fun n => hermiteSoftEdgeOccupiedKernel n t p q) atTop
      (𝓝 (∫ r in Ioi (0:ℝ),exp ((t q.1-t p.1)*r)*airyAi (p.2+r)*airyAi (q.2+r))) := by
  let x := p.2
  let y := q.2
  let d := t q.1-t p.1
  let a := |d|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hda : d-a ≤ 0 := by dsimp [a]; linarith [le_abs_self d]
  let e := d-a
  have he : a+e=d := by dsimp [e]; ring
  let H (n : ℕ) (c : ℝ) := ∫ r in Ioi (0:ℝ),exp (e*r) ∂hermiteTiltedSpectralMeasure n a x y c
  let A (c : ℝ) := ∫ r in Ioi (0:ℝ),exp (e*r) ∂airyTiltedSpectralMeasure a x y c
  have h (c : ℝ) : Tendsto (fun n => H n c) atTop (𝓝 (A c)) :=
    tendsto_integralOn_Ioi_exp_hermiteTiltedSpectralMeasure a ha x y c e hda
  have hH (n : ℕ) : (H n 1-H n (-1))/4 = hermiteSoftEdgeOccupiedKernel n t p q := by
    unfold H
    rw [integralOn_Ioi_hermiteTiltedSpectralMeasure n ha _ _ _ _ hda,
      integralOn_Ioi_hermiteTiltedSpectralMeasure n ha _ _ _ _ hda,he,←Finset.sum_sub_distrib,Finset.sum_div]
    unfold hermiteSoftEdgeOccupiedKernel
    let f (i : ℕ) := exp (((i:ℝ)-(n+1:ℕ))*(hermiteSoftEdgeTimeMesh (n+1)*t p.1-
      hermiteSoftEdgeTimeMesh (n+1)*t q.1))*gaussianHermiteFunction i (hermiteSoftEdgePosition (n+1) x)*
        gaussianHermiteFunction i (hermiteSoftEdgePosition (n+1) y)
    change (∑ i ∈ range (n+1), _) = hermiteSoftEdgeSpatialMesh (n+1)*(∑ i : Fin (n+1), f i.val)
    rw [Fin.sum_univ_eq_sum_range f,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he' : d*hermiteSoftEdgeSpectralCoordinate n i = ((i:ℝ)-(n+1:ℕ))*(hermiteSoftEdgeTimeMesh (n+1)*t p.1-
      hermiteSoftEdgeTimeMesh (n+1)*t q.1) := by unfold hermiteSoftEdgeSpectralCoordinate d; ring
    unfold f hermiteSoftEdgeSpectralSquare
    rw [he']
    ring
  have hA : (A 1-A (-1))/4 = ∫ r in Ioi (0:ℝ),exp (d*r)*airyAi (x+r)*airyAi (y+r) := by
    have h1 := integrableOn_Ioi_airyTiltedDensity ha x y 1 e hda
    have h2 := integrableOn_Ioi_airyTiltedDensity ha x y (-1) e hda
    unfold A
    rw [integralOn_Ioi_airyTiltedSpectralMeasure,integralOn_Ioi_airyTiltedSpectralMeasure,
      ←integral_sub h1 h2,←integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      change (airyTiltedSpectralDensity (a+e) x y 1 r-airyTiltedSpectralDensity (a+e) x y (-1) r)/4 = _
      rw [he]
      unfold airyTiltedSpectralDensity
      ring
  have hLim := ((h 1).sub (h (-1))).div_const 4
  rw [hA] at hLim
  exact hLim.congr hH

/-- The occupied Hermite upper-edge convergence required by the extended
Airy Fredholm limit, including its common integrable row envelope. -/
theorem hermiteOccupiedSoftEdgeConvergence {k : ℕ} (t : Fin k → ℝ) : HermiteOccupiedSoftEdgeConvergence t :=
  ⟨tendsto_hermiteSoftEdgeOccupiedKernel t,exists_hermiteSoftEdgeOccupiedKernel_rowEnvelope t⟩

end HalfSpaceKPZ.Polymer

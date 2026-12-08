import AggarwalHuang.SmallSupportDysonExteriorCircle
import AggarwalHuang.SmallSupportDysonExteriorPhase
import AggarwalHuang.SmallSupportDysonExteriorVertical
import AggarwalHuang.DysonExteriorCircleKernelBound
import AggarwalHuang.DeformedDysonRankFromCounts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An exterior upper-tail bound for the small-support deformed Dyson law
-/

namespace AggarwalHuang

open Set MeasureTheory Complex
open SixVertexJams.Dyson

noncomputable section

/-- The diagonal of the kernel beyond the small-support right edge is
controlled by two separated contours and an explicit exponential bound. -/
theorem abs_smallSupport_dysonKernel_diag_exterior {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) (hX : ∀ i, |x i| ≤ (1/100:ℝ)) {b d h : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : finiteDysonReciprocalMoment x b 2=criticalCount m)
    (hd : 0 < d) (hh : 0 < h) (hh₁ : h ≤ 1/10) (hh₂ : h^2 ≤ d/4) :
    let N := criticalCount m
    let t := N⁻¹
    let E := dysonGraphEdge t x b 0
    let y := E+d
    |dysonDeformedKernel t x y y| ≤
      ((Real.sqrt (2*Real.pi*t))⁻¹)^2*((b-h)/(2*h))*
        Real.sqrt (Real.pi/(N*h/4))*Real.exp (-N*d*h) := by
  intro N t E y
  let r := b-h
  let c := b+h
  have hN : 0 < N := criticalCount_pos m
  have hT : 0 < t := inv_pos.mpr hN
  have hr : 0 < r := by unfold r; linarith [hb.1]
  have hc : r < c := by unfold r c; linarith
  have hInside (i : Fin (m+1)) : |x i| < r :=
    (hX i).trans_lt (by unfold r; linarith [hb.1])
  have hPhase (a : ℝ) (z : ℂ) (hz : ‖z‖=r) :
      (finiteDysonPhase t y x ((c:ℂ)+(a:ℂ)*I)).re-
        (finiteDysonPhase t y x z).re ≤ -N*d*h-(N*h/4)*a^2 := by
    have hCircle : z.re^2+z.im^2 = (b-h)^2 := by
      rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
    have hCircle' := smallSupport_dysonExteriorPhase_circle hX hb hMass hh.le hh₁
      (show dysonGraphEdge N⁻¹ x b 0 ≤ y from le_add_of_nonneg_right hd.le) hCircle
    have hVert := smallSupport_dysonExteriorPhase_vertical hX hb hMass hh.le hh₁ y a
    have hReal := smallSupport_dysonExteriorPhase_real_gap hX hb hMass hd hh hh₁ hh₂
    change dysonHeightPhase t y x (b+h) 0-dysonHeightPhase t y x (b-h) 0 ≤ -N*d*h at hReal
    change dysonHeightPhase t y x c a-dysonHeightPhase t y x c 0 ≤ -N*h*a^2/4 at hVert
    rw [dysonHeightPhase_eq_phase_re,dysonHeightPhase_eq_phase_re] at hCircle' hVert hReal
    simp only [Complex.ofReal_zero,mul_zero,add_zero] at hCircle' hVert hReal
    rw [mul_comm I (z.im:ℂ),Complex.re_add_im] at hCircle'
    rw [mul_comm I (a:ℂ)] at hVert
    linear_combination hCircle' + hVert + hReal
  have hK := abs_dysonDeformedKernel_diag_le_of_circle_phase hx hT hr hc hInside y (N*d*h)
    (by positivity : 0 < N*h/4) (fun a z hz => by simpa only [neg_mul] using hPhase a z hz)
  simpa only [show c-r=2*h by unfold c r; ring,r,neg_mul] using hK

/-- Outside the right edge one can use the expected number of particles
in the half-line. This estimate is valid even for the top particle. -/
theorem smallSupport_dysonCountMean_right_edge_tail {m : ℕ}
    {x : strictChamber (m+1)} (hX : ∀ i, |x.val i| ≤ (1/100:ℝ)) {b d h : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : finiteDysonReciprocalMoment x.val b 2=criticalCount m)
    (hd : 0 < d) (hh : 0 < h) (hh₁ : h ≤ 1/10) (hh₂ : h^2 ≤ d/4) :
    let N := criticalCount m
    let t := N⁻¹
    let E := dysonGraphEdge t x.val b 0
    deformedDysonCountMean t x.val (E+d) ≤
      ((Real.sqrt (2*Real.pi*t))⁻¹)^2*((b-h)/(2*h))*
        Real.sqrt (Real.pi/(N*h/4))/(N*h)*Real.exp (-N*d*h) := by
  intro N t E
  let K := ((Real.sqrt (2*Real.pi*t))⁻¹)^2*((b-h)/(2*h))*Real.sqrt (Real.pi/(N*h/4))
  let M := Set.Ioi (E+d)
  let a := -(N*h)
  have hN : 0 < N := criticalCount_pos m
  have hA : a < 0 := neg_neg_of_pos (mul_pos hN hh)
  have hT : 0 < t := inv_pos.mpr hN
  have hPoint (y : ℝ) (hy : y ∈ M) :
      dysonDeformedKernel t x.val y y ≤ K*Real.exp (a*(y-E)) := by
    have hPos : d ≤ y-E := by linarith [show E+d < y from hy]
    have hδ : 0 < y-E := hd.trans_le hPos
    have hK := abs_smallSupport_dysonKernel_diag_exterior x.property hX hb hMass hδ hh hh₁
      (hh₂.trans (by linarith only [hPos]))
    have hEq : E+(y-E)=y := by ring
    have he : -N*(y-E)*h = a*(y-E) := by unfold a; ring
    have h' : |dysonDeformedKernel t x.val (E+(y-E)) (E+(y-E))| ≤ K*Real.exp (-N*(y-E)*h) := hK
    rw [hEq,he] at h'
    exact (le_abs_self _).trans h'
  have hInt : Integrable (fun y => dysonDeformedKernel t x.val y y) (volume.restrict M) := by
    simp only [dysonDeformedKernel_eq_dual_sum]
    have hAll (i : Fin (m+1)) : Integrable (fun y => dysonDualPolynomial t x.val i y*
        heatDensity t (y-x.val i)) (volume : Measure ℝ) := by
      simpa only [mul_comm] using integrable_heatDensity_mul_dysonDual hT x.val i i
    exact (integrable_finsetSum _ (fun i _ => hAll i)).restrict
  have hExp (y : ℝ) : Real.exp (a*(y-E)) = Real.exp (-(a*E))*Real.exp (a*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hTest : Integrable (fun y => K*Real.exp (a*(y-E))) (volume.restrict M) := by
    simp_rw [hExp,← mul_assoc]
    exact (integrableOn_exp_mul_Ioi hA (E+d)).const_mul _
  rw [deformedDysonCountMean,dysonCountCompression_trace_eq_kernel hT]
  refine (integral_mono_ae hInt hTest ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := E+d))] with y hy
    exact hPoint y hy
  · change (∫ y in Ioi (E+d), K*Real.exp (a*(y-E))) = _
    simp_rw [hExp,← mul_assoc]
    rw [integral_const_mul,integral_exp_mul_Ioi hA]
    have he : Real.exp (-(a*E))*Real.exp (a*(E+d)) = Real.exp (-N*d*h) := by
      rw [← Real.exp_add]
      congr 1
      unfold a
      ring
    change K*Real.exp (-(a*E)) * (-Real.exp (a*(E+d))/a) = K/(N*h)*Real.exp (-N*d*h)
    unfold a
    simp only [div_neg,neg_div,neg_neg]
    calc
      _ = (K/(N*h))*(Real.exp (-(- (N*h)*E))*Real.exp (-(N*h)*(E+d))) := by ring
      _ = _ := by rw [he]

end
end AggarwalHuang

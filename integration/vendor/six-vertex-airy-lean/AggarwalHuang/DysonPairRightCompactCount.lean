import AggarwalHuang.DysonPairRightCountSymmetry
import AggarwalHuang.GaussianGraphRemainderSplit
import AggarwalHuang.DysonTiltedContourCrossings

/-!
# The complete compact descent contribution on the actual right ascent segments
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

theorem smallSupport_right_compact_count_bounds {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v a : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v < 1/16)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3)
    (Γ : DysonEnclosingContour a (u+v/2)) (has : a ≤ u-1/16+v/2)
    (hRight : ∀ q ∈ Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q = (q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hLeft : ∀ q ∈ Icc a (u-1/16+v/2), (Γ.upper.path q).re ≤ u-1/16+v/2)
    (hConj : Γ.lower.path = fun q => conj (Γ.upper.path q)) :
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let G := gaussianGraphSimplePoleRemainderOn (dysonPairDescentGraph u v)
      (dysonStartingPolynomial x) t y (Ioc (-1/8:ℝ) (1/8))
    (IntegrableOn (fun q => Γ.lower.velocity q*G (Γ.lower.path q)) (Ioc (u-1/16+v/2) (u+v/2)) ∧
      ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), Γ.lower.velocity q*G (Γ.lower.path q)‖ ≤ 441600*Real.pi) ∧
    (IntegrableOn (fun q => Γ.upper.velocity q*G (Γ.upper.path q)) (Ioc (u-1/16+v/2) (u+v/2)) ∧
      ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), Γ.upper.velocity q*G (Γ.upper.path q)‖ ≤ 441600*Real.pi) := by
  intro t y G
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
  let γ := dysonPairDescentGraph u v
  let s := u-1/16+v/2
  let b := u+v/2
  let P (z : ℂ) := (F z)⁻¹*(∫ A in (0:ℝ)..(1/8:ℝ), γ.velocity A*(deriv F (γ.path A)/(γ.path A-z)))
  let M (z : ℂ) := (F z)⁻¹*(∫ A in (-1/8:ℝ)..0, γ.velocity A*(deriv F (γ.path A)/(γ.path A-z)))
  have ht : 0 < t := inv_pos.mpr (criticalCount_pos m)
  have hv8 : v ≤ 1/8 := by linarith only [hv']
  have hVel : AEStronglyMeasurable γ.velocity volume :=
    ((Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I).aestronglyMeasurable
  have hSplit (z : ℂ) (hz : (γ.path z.im).re ≠ z.re) : G z = M z+P z := by
    let f (A : ℝ) := γ.velocity A*(deriv F (γ.path A)/(γ.path A-z))
    have hI : Integrable f := γ.integrable_gaussian_deriv_singlePole
      (abs_re_dysonPairDescentGraph_path_le u v) hVel (norm_dysonPairDescentGraph_velocity_le u v)
      (dysonStartingPolynomial x) ht y z hz
    have hAdj := intervalIntegral.integral_add_adjacent_intervals
      (hI.intervalIntegrable (a := (-1/8:ℝ)) (b := 0))
      (hI.intervalIntegrable (a := (0:ℝ)) (b := (1/8:ℝ)))
    change (F z)⁻¹*(∫ A in Ioc (-1/8:ℝ) (1/8), f A) = _
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1/8:ℝ) ≤ 1/8),← hAdj]
    dsimp only [M,P,f]
    ring
  have hCross := dysonTiltedContour_crossings_ae_ne hv hv' Γ hLeft hRight (fun q => congrFun hConj q)
  have hSub : Ioc s b ⊆ Ioc a b := Ioc_subset_Ioc has (le_refl b)
  have hArc (δ : DysonContourArc a b)
      (hOff : ∀ᵐ q ∂volume.restrict (Ioc s b), (γ.path (δ.path q).im).re ≠ (δ.path q).re)
      {BP BM : ℝ}
      (hP : IntegrableOn (fun q => δ.velocity q*P (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*P (δ.path q)‖ ≤ BP)
      (hM : IntegrableOn (fun q => δ.velocity q*M (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*M (δ.path q)‖ ≤ BM) :
      IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*G (δ.path q)‖ ≤ BM+BP := by
    have hEq : (fun q => δ.velocity q*G (δ.path q)) =ᵐ[volume.restrict (Ioc s b)]
        (fun q => δ.velocity q*M (δ.path q)+δ.velocity q*P (δ.path q)) := by
      filter_upwards [hOff] with q hq
      rw [hSplit _ hq,mul_add]
    refine ⟨(hM.1.add hP.1).congr hEq.symm,?_⟩
    rw [integral_congr_ae hEq,integral_add hM.1 hP.1]
    exact (norm_add_le _ _).trans (add_le_add hM.2 hP.2)
  have hPU := smallSupport_right_upper_positive_count_bound hx hu hv hv8 hM hNv Γ has hRight
  have hPL := smallSupport_right_lower_positive_count_bound hx hu hv hv8 hM hNv Γ has hRight hConj
  have hMU := smallSupport_right_upper_negative_count_bound hx hu hv hv8 hM hNv Γ has hRight hConj
  have hML := smallSupport_right_lower_negative_count_bound hx hu hv hv8 hM hNv Γ has hRight hConj
  have hL := hArc Γ.lower (ae_restrict_of_ae_restrict_of_subset hSub hCross.1) hPL hML
  have hU := hArc Γ.upper (ae_restrict_of_ae_restrict_of_subset hSub hCross.2) hPU hMU
  refine ⟨⟨hL.1,?_⟩,⟨hU.1,?_⟩⟩
  · nlinarith only [hL.2]
  · nlinarith only [hU.2]

end
end AggarwalHuang

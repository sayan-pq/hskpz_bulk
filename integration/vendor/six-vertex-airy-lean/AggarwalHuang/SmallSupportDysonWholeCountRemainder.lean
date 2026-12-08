import AggarwalHuang.SmallSupportDysonNonlocalArcBounds
import AggarwalHuang.GaussianGraphRemainderSplit
import AggarwalHuang.DysonTiltedVelocityBounds
import AggarwalHuang.DysonTiltedContourCrossings

/-!
# Assembling the full two-saddle count remainder
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped ComplexConjugate Interval

noncomputable section

set_option maxHeartbeats 2000000

/-- The checked circle and tail estimates reduce the full remainder to
the two compact right-hand local contributions. -/
theorem norm_smallSupport_graphContour_remainder_le_of_local_bounds {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v r α : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v<(1/16:ℝ)) (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : 0<r) (hrHi : r≤2) (hs : 0<u-1/16+v/2) (hb : u+v/2≤2)
    (hα : α∈Icc 0 Real.pi) (Γ : DysonEnclosingContour (-r) (u+v/2))
    (hPath : Γ.upper.path=joinedContourPath (u-1/16+v/2)
      (fun q => circleMap (0:ℂ) r (Real.pi-(Real.pi-α)*(q+r)/(u-1/16+v/2+r)))
      (fun q => (q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I))
    (hConj : Γ.lower.path=(fun q => conj (Γ.upper.path q)))
    (hRight : ∀ q∈Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q=(q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hLeft : ∀ q∈Icc (-r) (u-1/16+v/2), (Γ.upper.path q).re≤u-1/16+v/2)
    (hGeomL : ∀ q∈Icc (-r) (u+v/2), dysonPairAscentPoint u v (Γ.lower.path q))
    (hGeomU : ∀ q∈Icc (-r) (u+v/2), dysonPairAscentPoint u v (Γ.upper.path q))
    (hLocalL :
      let P := dysonStartingPolynomial x
      let t := (criticalCount m)⁻¹
      let y := dysonGraphEdge t x u v
      let G := gaussianGraphSimplePoleRemainderOn (dysonPairDescentGraph u v) P t y (Ioc (-1/8:ℝ) (1/8))
      IntegrableOn (fun q => Γ.lower.velocity q*G (Γ.lower.path q)) (Ioc (u-1/16+v/2) (u+v/2)) ∧
        ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), Γ.lower.velocity q*G (Γ.lower.path q)‖≤441600*Real.pi)
    (hLocalU :
      let P := dysonStartingPolynomial x
      let t := (criticalCount m)⁻¹
      let y := dysonGraphEdge t x u v
      let G := gaussianGraphSimplePoleRemainderOn (dysonPairDescentGraph u v) P t y (Ioc (-1/8:ℝ) (1/8))
      IntegrableOn (fun q => Γ.upper.velocity q*G (Γ.upper.path q)) (Ioc (u-1/16+v/2) (u+v/2)) ∧
        ‖∫ q in Ioc (u-1/16+v/2) (u+v/2), Γ.upper.velocity q*G (Γ.upper.path q)‖≤441600*Real.pi) :
    let P := dysonStartingPolynomial x
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    ‖Γ.integral (gaussianGraphSimplePoleRemainder (dysonPairDescentGraph u v) P t y)‖≤3000000000 := by
  intro P t y
  dsimp only at hLocalL hLocalU
  let s := u-1/16+v/2
  let b := u+v/2
  let γ := dysonPairDescentGraph u v
  let G := gaussianGraphSimplePoleRemainder γ P t y
  let GN := gaussianGraphSimplePoleRemainderOn γ P t y (Iic (-1/8:ℝ))
  let GC := gaussianGraphSimplePoleRemainderOn γ P t y (Ioc (-1/8:ℝ) (1/8))
  let GP := gaussianGraphSimplePoleRemainderOn γ P t y (Ioi (1/8:ℝ))
  have hAS : -r≤s := by change -r≤u-1/16+v/2; linarith only [hr,hs]
  have hSB : s≤b := by unfold s b; linarith
  have hWidth : s+r≤4 := by
    have hsB : s≤b := hSB
    have hb' : b≤2 := hb
    change s+r≤4
    linarith only [hsB,hb',hrHi]
  have hN : 0<criticalCount m := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hVelMeas : Measurable γ.velocity :=
    (Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I
  have hVels := tiltedEnclosingContour_velocity_ae_le hr hs hα Γ hPath hConj
  have hCross := dysonTiltedContour_crossings_ae_ne hv hv' Γ hLeft hRight (fun q => congrFun hConj q)
  have hLowerLeft (q : ℝ) (hq : q∈Icc (-r) s) : (Γ.lower.path q).re≤s := by
    rw [hConj,Complex.conj_re]
    exact hLeft q hq
  have hSide {δ : DysonContourArc (-r) b}
      (hGeom : ∀ q∈Icc (-r) b, dysonPairAscentPoint u v (δ.path q))
      (hLC : ∀ q∈Icc (-r) s, (δ.path q).re≤s)
      (hV : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) b)), ‖δ.velocity q‖≤4)
      (hCrossδ : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) b)),
        (γ.path (δ.path q).im).re≠(δ.path q).re)
      (hLocal : IntegrableOn (fun q => δ.velocity q*GC (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*GC (δ.path q)‖≤441600*Real.pi) :
      ‖δ.integral G‖≤1470341120+441600*Real.pi := by
    have hVelLeft := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (le_refl (-r)) hSB) hV
    have hVelRight := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hAS (le_refl b)) hV
    have hGeoLeft (q : ℝ) (hq : q∈Ioc (-r) s) : dysonPairAscentPoint u v (δ.path q) :=
      hGeom q ⟨hq.1.le,hq.2.trans hSB⟩
    have hGeoRight (q : ℝ) (hq : q∈Ioc s b) : dysonPairAscentPoint u v (δ.path q) :=
      hGeom q ⟨hAS.trans hq.1.le,hq.2⟩
    have hCircle := norm_integral_smallSupport_circle_arc_piece_le hx hu hv hv'.le hMass δ hAS hWidth
      hGeoLeft (fun q hq => hLC q (Ioc_subset_Icc_self hq)) hVelLeft
    have hPos := norm_integral_smallSupport_tail_arc_piece_le hx hu hv hv'.le hMass δ hAS hGeoRight
      hVelRight (volume.restrict (Ioi (1/8:ℝ))) (Or.inl rfl)
    have hNeg := norm_integral_smallSupport_tail_arc_piece_le hx hu hv hv'.le hMass δ hAS hGeoRight
      hVelRight (volume.restrict (Iic (-1/8:ℝ))) (Or.inr rfl)
    dsimp only at hCircle hPos hNeg
    have hCI : IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc (-r) s) := hCircle.1
    have hCNorm : ‖∫ q in Ioc (-r) s, δ.velocity q*G (δ.path q)‖≤1449656320 := hCircle.2
    have hPI : IntegrableOn (fun q => δ.velocity q*GP (δ.path q)) (Ioc s b) := hPos.1
    have hNI : IntegrableOn (fun q => δ.velocity q*GN (δ.path q)) (Ioc s b) := hNeg.1
    have hPNorm : ‖∫ q in Ioc s b, δ.velocity q*GP (δ.path q)‖≤10342400 := hPos.2
    have hNNorm : ‖∫ q in Ioc s b, δ.velocity q*GN (δ.path q)‖≤10342400 := hNeg.2
    have hCrossRight := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hAS (le_refl b)) hCrossδ
    have hAE : (fun q => δ.velocity q*G (δ.path q)) =ᶠ[ae ((volume : Measure ℝ).restrict (Ioc s b))]
        (fun q => (δ.velocity q*GN (δ.path q)+δ.velocity q*GC (δ.path q))+δ.velocity q*GP (δ.path q)) := by
      filter_upwards [hCrossRight] with q hq
      have hSplit := gaussianGraphSimplePoleRemainder_split γ
        (abs_re_dysonPairDescentGraph_path_le u v) hVelMeas.aestronglyMeasurable
        (norm_dysonPairDescentGraph_velocity_le u v) P ht y (δ.path q) hq
      change G (δ.path q)=(GN (δ.path q)+GC (δ.path q))+GP (δ.path q) at hSplit
      rw [hSplit]
      ring
    have hRI : IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc s b) :=
      ((hNI.add hLocal.1).add hPI).congr hAE.symm
    have hRightEq : (∫ q in Ioc s b, δ.velocity q*G (δ.path q))=
        ((∫ q in Ioc s b, δ.velocity q*GN (δ.path q))+
          (∫ q in Ioc s b, δ.velocity q*GC (δ.path q)))+
            (∫ q in Ioc s b, δ.velocity q*GP (δ.path q)) := by
      rw [integral_congr_ae hAE]
      exact (integral_add (hNI.add hLocal.1) hPI).trans
        (congrArg (fun z : ℂ => z+(∫ q in Ioc s b, δ.velocity q*GP (δ.path q)))
          (integral_add hNI hLocal.1))
    have hRightNorm : ‖∫ q in Ioc s b, δ.velocity q*G (δ.path q)‖≤20684800+441600*Real.pi := by
      rw [hRightEq]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      linarith only [hNNorm,hLocal.2,hPNorm]
    have hLI : IntervalIntegrable (fun q => δ.velocity q*G (δ.path q)) volume (-r) s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hAS).2 hCI
    have hRII : IntervalIntegrable (fun q => δ.velocity q*G (δ.path q)) volume s b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hSB).2 hRI
    unfold DysonContourArc.integral
    rw [← intervalIntegral.integral_add_adjacent_intervals hLI hRII,
      intervalIntegral.integral_of_le hAS,intervalIntegral.integral_of_le hSB]
    exact (norm_add_le _ _).trans (by linarith only [hCNorm,hRightNorm])
  have hL := hSide hGeomL hLowerLeft hVels.1 hCross.1 hLocalL
  have hU := hSide hGeomU hLeft hVels.2 hCross.2 hLocalU
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  exact (norm_sub_le _ _).trans (by
    have hπ := Real.pi_lt_four.le
    linarith only [hL,hU,hπ])

end
end AggarwalHuang

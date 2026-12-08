import AggarwalHuang.SmallSupportDysonTwoSaddleKernelArcBounds
import AggarwalHuang.DysonTwoSaddleUnequalRightCompactKernel
import AggarwalHuang.DysonTiltedVelocityBounds

/-!
# The complete normalized two-observation contour remainder near the right edge
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped ComplexConjugate Interval

noncomputable section

set_option maxHeartbeats 2000000
attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand
attribute [local irreducible] dysonTwoSaddleGraphKernelRemainder

theorem norm_smallSupport_twoSaddle_graphContour_remainder_unequal_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ r α : ℝ} (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4))
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<1/16) (hv₂' : v₂<1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hY : dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁≠dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂)
    (hr : 0<r) (hrHi : r≤2) (hs : 0<u₂-1/16+v₂/2) (hb : u₂+v₂/2≤2)
    (hα : α∈Icc 0 Real.pi) (Γ : DysonEnclosingContour (-r) (u₂+v₂/2))
    (hPath : Γ.upper.path=joinedContourPath (u₂-1/16+v₂/2)
      (fun q => circleMap (0:ℂ) r (Real.pi-(Real.pi-α)*(q+r)/(u₂-1/16+v₂/2+r)))
      (fun q => (q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I))
    (hConj : Γ.lower.path=(fun q => conj (Γ.upper.path q)))
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hLeft : ∀ q∈Icc (-r) (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hGeomL : ∀ q∈Icc (-r) (u₂+v₂/2), dysonPairAscentPoint u₂ v₂ (Γ.lower.path q))
    (hGeomU : ∀ q∈Icc (-r) (u₂+v₂/2), dysonPairAscentPoint u₂ v₂ (Γ.upper.path q)) :
    let t := (criticalCount m)⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖Γ.integral (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume)‖≤
      3000000000+10200*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
  intro t y₁ y₂
  let s := u₂-1/16+v₂/2
  let b := u₂+v₂/2
  let γ := dysonPairDescentGraph u₁ v₁
  let G := dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume
  let GN := dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Iic (-1/8:ℝ)))
  let GC := dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioc (-1/8:ℝ) (1/8)))
  let GP := dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioi (1/8:ℝ)))
  obtain ⟨hLocalL,hLocalU⟩ := smallSupport_twoSaddle_right_compact_unequal_kernel_bounds hx hu₁ hu₂ hv₁ hv₂
    hv₁' hv₂' hMass₁ hMass₂ hY Γ (by linarith only [hr,hs]) hRight hLeft hConj
  have hAS : -r≤s := by change -r≤u₂-1/16+v₂/2; linarith only [hr,hs]
  have hSB : s≤b := by unfold s b; linarith
  have hWidth : s+r≤4 := by
    have hsB : s≤b := hSB
    have hb' : b≤2 := hb
    linarith only [hsB,hb',hrHi]
  have ht : 0<t := inv_pos.mpr (criticalCount_pos m)
  have hVels := tiltedEnclosingContour_velocity_ae_le hr hs hα Γ hPath hConj
  have hCross := smallSupport_twoSaddle_contour_crossings_ae_ne hx hu₁.1 hu₂.1 hv₁ hv₂ hv₁' hv₂'
    (hMass₁.trans hMass₂.symm) Γ hLeft hRight (fun q => congrFun hConj q)
  have hLowerLeft (q : ℝ) (hq : q∈Icc (-r) s) : (Γ.lower.path q).re≤s := by
    rw [hConj,Complex.conj_re]
    exact hLeft q hq
  have hSide {δ : DysonContourArc (-r) b}
      (hGeom : ∀ q∈Icc (-r) b, dysonPairAscentPoint u₂ v₂ (δ.path q))
      (hLC : ∀ q∈Icc (-r) s, (δ.path q).re≤s)
      (hV : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) b)), ‖δ.velocity q‖≤4)
      (hCrossδ : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) b)),
        (γ.path (δ.path q).im).re≠(δ.path q).re)
      (hLocal : IntegrableOn (fun q => δ.velocity q*GC (δ.path q)) (Ioc s b) ∧
        ‖∫ q in Ioc s b, δ.velocity q*GC (δ.path q)‖≤5100*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁|) :
      ‖δ.integral G‖≤1360240640+5100*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
    have hVelLeft := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (le_refl (-r)) hSB) hV
    have hVelRight := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hAS (le_refl b)) hV
    have hGeoLeft (q : ℝ) (hq : q∈Ioc (-r) s) : dysonPairAscentPoint u₂ v₂ (δ.path q) :=
      hGeom q ⟨hq.1.le,hq.2.trans hSB⟩
    have hGeoRight (q : ℝ) (hq : q∈Ioc s b) : dysonPairAscentPoint u₂ v₂ (δ.path q) :=
      hGeom q ⟨hAS.trans hq.1.le,hq.2⟩
    have hCircle := norm_integral_smallSupport_twoSaddle_circle_arc_le hx hu₁.1 hu₂.1 hv₁ hv₂ hv₁'.le hv₂'.le hMass₁ hMass₂ δ hAS
      (by simpa only [sub_neg_eq_add] using hWidth)
      hGeoLeft (fun q hq => hLC q (Ioc_subset_Icc_self hq)) hVelLeft
    have hPos := norm_integral_smallSupport_twoSaddle_tail_arc_le hx hu₁.1 hu₂.1 hv₁ hv₂ hv₁'.le hv₂'.le hMass₁ hMass₂ δ hAS hGeoRight
      hVelRight (volume.restrict (Ioi (1/8:ℝ))) (Or.inl rfl)
    have hNeg := norm_integral_smallSupport_twoSaddle_tail_arc_le hx hu₁.1 hu₂.1 hv₁ hv₂ hv₁'.le hv₂'.le hMass₁ hMass₂ δ hAS hGeoRight
      hVelRight (volume.restrict (Iic (-1/8:ℝ))) (Or.inr rfl)
    dsimp only at hCircle hPos hNeg
    have hCI : IntegrableOn (fun q => δ.velocity q*G (δ.path q)) (Ioc (-r) s) := hCircle.1
    have hCNorm : ‖∫ q in Ioc (-r) s, δ.velocity q*G (δ.path q)‖≤1339555840 := hCircle.2
    have hPI : IntegrableOn (fun q => δ.velocity q*GP (δ.path q)) (Ioc s b) := hPos.1
    have hNI : IntegrableOn (fun q => δ.velocity q*GN (δ.path q)) (Ioc s b) := hNeg.1
    have hPNorm : ‖∫ q in Ioc s b, δ.velocity q*GP (δ.path q)‖≤10342400 := hPos.2
    have hNNorm : ‖∫ q in Ioc s b, δ.velocity q*GN (δ.path q)‖≤10342400 := hNeg.2
    have hCrossRight := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hAS (le_refl b)) hCrossδ
    have hAE : (fun q => δ.velocity q*G (δ.path q)) =ᶠ[ae ((volume : Measure ℝ).restrict (Ioc s b))]
        (fun q => (δ.velocity q*GN (δ.path q)+δ.velocity q*GC (δ.path q))+δ.velocity q*GP (δ.path q)) := by
      filter_upwards [hCrossRight] with q hq
      have hSplit := smallSupport_twoSaddleGraphKernelRemainder_split (u₂:=u₂) (v₂:=v₂) hx ht hu₁.1
        (hv₁'.le.trans (by norm_num : (1/16:ℝ)≤1/8)) (δ.path q) hq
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
    have hRightNorm : ‖∫ q in Ioc s b, δ.velocity q*G (δ.path q)‖≤20684800+5100*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by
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
  refine (norm_sub_le _ _).trans ((add_le_add hL hU).trans ?_)
  calc
    _ = 2720481280+10200*Real.pi*((v₁+v₂)/min v₁ v₂)/|y₂-y₁| := by ring
    _ ≤ _ := by linarith

end
end AggarwalHuang

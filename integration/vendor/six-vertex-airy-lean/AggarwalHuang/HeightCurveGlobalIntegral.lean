import AggarwalHuang.PositiveHeightCurveReparam
import AggarwalHuang.LowerHeightCurveReparam
import AggarwalHuang.VerticalGraphPole
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Global height changes of variables for genuine contour graphs

The path identity determines the graph velocity from its actual right
derivative. The one-dimensional Jacobian formula then transfers both
absolute integrability and the full open-interval integral.
-/
namespace AggarwalHuang
open Set Filter MeasureTheory Complex
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

theorem VerticalGraph.velocity_eq_of_eventuallyEq_path (G : VerticalGraph)
    {P : ℝ → ℂ} {y : ℝ} {V : ℂ} (hEq : G.path =ᶠ[𝓝 y] P) (hD : HasDerivAt P V y) :
    G.velocity y = V := by
  have h : HasDerivWithinAt G.path V (Ioi y) y :=
    hD.hasDerivWithinAt.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.self_of_nhds
  exact UniqueDiffWithinAt.eq_deriv (Ioi y) (uniqueDiffWithinAt_Ioi y) (G.hasDerivWithinAt_path y) h

theorem positiveHeightInverseParameter_height (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) (q : Ioi (0:ℝ)) :
    positiveHeightInverseParameter W hStrict hEnd hTop (W q).im = q.val := by
  let H := positiveHeightOrderIso W hStrict hEnd hTop
  change positiveHeightInverseParameter W hStrict hEnd hTop (H q).val = q.val
  rw [positiveHeightInverseParameter_of_gt W hStrict hEnd hTop (H q).property]
  change (H.symm (H q)).val = q.val
  exact congrArg Subtype.val (H.symm_apply_apply q)

theorem lowerHeightInverseParameter_height (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) (q : Ioi (0:ℝ)) :
    lowerHeightInverseParameter W hStrict hEnd hTop (W q).im = q.val := by
  let H := lowerHeightOrderIso W hStrict hEnd hTop
  change lowerHeightInverseParameter W hStrict hEnd hTop (H q).val = q.val
  rw [lowerHeightInverseParameter_of_mem W hStrict hEnd hTop (H q).property]
  change (H.symm (H q)).val = q.val
  exact congrArg (fun x : (Ioi (0:ℝ))ᵒᵈ => x.val)
    (H.symm_apply_apply (OrderDual.toDual q))

theorem VerticalGraph.integrable_and_integral_positiveHeight_phase
    (G : VerticalGraph) (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) (s : ℂ) (V : ℝ → ℂ)
    (hD : ∀ q, 0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q, 0 < q → 0 < (V q).im)
    (hPath : EqOn G.path (positiveHeightCurvePath W hStrict hEnd hTop s) (Ioi v))
    (f : ℂ → ℂ) (hI : IntegrableOn (fun y => G.velocity y*f (G.path y)) (Ioi v)) :
    IntegrableOn (fun q => V q*f (positiveCurveExtension W s q)) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi v, G.velocity y*f (G.path y)) =
        ∫ q in Ioi (0:ℝ), V q*f (positiveCurveExtension W s q) := by
  let H := positiveHeightOrderIso W hStrict hEnd hTop
  let P := positiveCurveExtension W s
  let h (q : ℝ) := (P q).im
  have hAt (q : ℝ) (hq : 0 < q) : P q = W ⟨q,hq⟩ := positiveCurveExtension_of_pos W s hq
  have hHeight (q : ℝ) (hq : 0 < q) : v < h q := by
    rw [show h q = (W ⟨q,hq⟩).im by dsimp only [h]; rw [hAt q hq]]
    exact (H ⟨q,hq⟩).property
  have hInv (q : ℝ) (hq : 0 < q) : positiveHeightInverseParameter W hStrict hEnd hTop (h q) = q := by
    dsimp only [h]
    rw [hAt q hq]
    exact positiveHeightInverseParameter_height W hStrict hEnd hTop ⟨q,hq⟩
  have hPathAt (q : ℝ) (hq : 0 < q) : G.path (h q) = P q := by
    rw [hPath (hHeight q hq)]
    dsimp only [positiveHeightCurvePath]
    rw [hInv q hq]
  have hVelAt (q : ℝ) (hq : 0 < q) : G.velocity (h q) = V q/((V q).im:ℂ) := by
    have hMem : ∀ᶠ y in 𝓝 (h q), y ∈ Ioi v := Ioi_mem_nhds (hHeight q hq)
    have hEq : G.path =ᶠ[𝓝 (h q)] positiveHeightCurvePath W hStrict hEnd hTop s :=
      Filter.Eventually.mono hMem (fun _ hy => hPath hy)
    rw [G.velocity_eq_of_eventuallyEq_path hEq
      (hasDerivAt_positiveHeightCurvePath W hStrict hEnd hTop s V hD hVIm (hHeight q hq))]
    dsimp only [positiveHeightCurveVelocity]
    rw [hInv q hq]
  have hImage : h '' Ioi (0:ℝ) = Ioi v := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hHeight q hq
    · intro hy
      let q := H.symm ⟨y,hy⟩
      refine ⟨q.val,q.property,?_⟩
      rw [show h q.val = (W q).im by dsimp only [h]; rw [hAt q.val q.property]]
      exact congrArg Subtype.val (H.apply_symm_apply ⟨y,hy⟩)
  have hDeriv (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : HasDerivWithinAt h (V q).im (Ioi 0) q :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt q (hD q hq)).hasDerivWithinAt
  have hMono : MonotoneOn h (Ioi (0:ℝ)) := by
    intro q hq r hr hqr
    rw [show h q = (W ⟨q,hq⟩).im by dsimp only [h]; rw [hAt q hq],
      show h r = (W ⟨r,hr⟩).im by dsimp only [h]; rw [hAt r hr]]
    exact hStrict.monotone hqr
  have hWeight (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) :
      (V q).im • (G.velocity (h q)*f (G.path (h q))) = V q*f (P q) := by
    rw [hVelAt q hq,hPathAt q hq]
    simp only [real_smul,div_eq_mul_inv]
    field_simp [Complex.ofReal_ne_zero.mpr (hVIm q hq).ne']
  have hInt := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hDeriv hMono (fun y => G.velocity y*f (G.path y))).mp
      (by rwa [hImage])
  have hEq := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hDeriv hMono
    (fun y => G.velocity y*f (G.path y))
  rw [hImage] at hEq
  exact ⟨hInt.congr_fun hWeight measurableSet_Ioi,
    hEq.trans (setIntegral_congr_fun measurableSet_Ioi hWeight)⟩

theorem VerticalGraph.integrable_and_integral_lowerHeight_phase
    (G : VerticalGraph) (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) (s : ℂ) (V : ℝ → ℂ)
    (hD : ∀ q, 0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q, 0 < q → (V q).im < 0)
    (hPath : EqOn G.path (lowerHeightCurvePath W hStrict hEnd hTop s) (Ioo 0 v))
    (f : ℂ → ℂ) (hI : IntegrableOn (fun y => G.velocity y*f (G.path y)) (Ioo 0 v)) :
    IntegrableOn (fun q => V q*f (positiveCurveExtension W s q)) (Ioi (0:ℝ)) ∧
      (∫ y in Ioo 0 v, G.velocity y*f (G.path y)) =
        -(∫ q in Ioi (0:ℝ), V q*f (positiveCurveExtension W s q)) := by
  let H := lowerHeightOrderIso W hStrict hEnd hTop
  let P := positiveCurveExtension W s
  let h (q : ℝ) := (P q).im
  have hAt (q : ℝ) (hq : 0 < q) : P q = W ⟨q,hq⟩ := positiveCurveExtension_of_pos W s hq
  have hHeight (q : ℝ) (hq : 0 < q) : h q ∈ Ioo 0 v := by
    rw [show h q = (W ⟨q,hq⟩).im by dsimp only [h]; rw [hAt q hq]]
    exact (H ⟨q,hq⟩).property
  have hInv (q : ℝ) (hq : 0 < q) : lowerHeightInverseParameter W hStrict hEnd hTop (h q) = q := by
    dsimp only [h]
    rw [hAt q hq]
    exact lowerHeightInverseParameter_height W hStrict hEnd hTop ⟨q,hq⟩
  have hPathAt (q : ℝ) (hq : 0 < q) : G.path (h q) = P q := by
    rw [hPath (hHeight q hq)]
    dsimp only [lowerHeightCurvePath]
    rw [hInv q hq]
  have hVelAt (q : ℝ) (hq : 0 < q) : G.velocity (h q) = V q/((V q).im:ℂ) := by
    have hMem : ∀ᶠ y in 𝓝 (h q), y ∈ Ioo 0 v := Ioo_mem_nhds (hHeight q hq).1 (hHeight q hq).2
    have hEq : G.path =ᶠ[𝓝 (h q)] lowerHeightCurvePath W hStrict hEnd hTop s :=
      Filter.Eventually.mono hMem (fun _ hy => hPath hy)
    rw [G.velocity_eq_of_eventuallyEq_path hEq
      (hasDerivAt_lowerHeightCurvePath W hStrict hEnd hTop s V hD hVIm (hHeight q hq))]
    dsimp only [lowerHeightCurveVelocity]
    rw [hInv q hq]
  have hImage : h '' Ioi (0:ℝ) = Ioo 0 v := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hHeight q hq
    · intro hy
      let q := H.symm ⟨y,hy⟩
      refine ⟨q.val,q.property,?_⟩
      rw [show h q.val = (W q).im by dsimp only [h]; rw [hAt q.val q.property]; rfl]
      exact congrArg Subtype.val (H.apply_symm_apply ⟨y,hy⟩)
  have hDeriv (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : HasDerivWithinAt h (V q).im (Ioi 0) q :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt q (hD q hq)).hasDerivWithinAt
  have hMono : AntitoneOn h (Ioi (0:ℝ)) := by
    intro q hq r hr hqr
    rw [show h q = (W ⟨q,hq⟩).im by dsimp only [h]; rw [hAt q hq],
      show h r = (W ⟨r,hr⟩).im by dsimp only [h]; rw [hAt r hr]]
    exact hStrict.antitone hqr
  have hWeight (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) :
      (-(V q).im) • (G.velocity (h q)*f (G.path (h q))) = -(V q*f (P q)) := by
    rw [hVelAt q hq,hPathAt q hq]
    simp only [real_smul,Complex.ofReal_neg,div_eq_mul_inv]
    field_simp [Complex.ofReal_ne_zero.mpr (hVIm q hq).ne]
  have hInt := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi hDeriv hMono (fun y => G.velocity y*f (G.path y))).mp
      (by rwa [hImage])
  have hNegInt : IntegrableOn (fun q => -(V q*f (P q))) (Ioi (0:ℝ)) :=
    hInt.congr_fun hWeight measurableSet_Ioi
  have hPhaseInt : IntegrableOn (fun q => V q*f (P q)) (Ioi (0:ℝ)) := by
    apply hNegInt.neg.congr
    exact ae_of_all _ fun q => neg_neg (V q*f (P q))
  have hEq := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hDeriv hMono
    (fun y => G.velocity y*f (G.path y))
  rw [hImage] at hEq
  exact ⟨hPhaseInt,hEq.trans ((setIntegral_congr_fun measurableSet_Ioi hWeight).trans
    (by rw [integral_neg]))⟩

end
end AggarwalHuang

import AggarwalHuang.NativeReflectedOppositeSideJump
import AggarwalHuang.DysonGaussianLogDerivativeOffNodes
import AggarwalHuang.DysonGraphCountCauchyReciprocity
import AggarwalHuang.DysonRadialCoreVerticalCountBound
import AggarwalHuang.NonnegativeGraphStraddlingSlit

/-! # The true two-color opposite-arm exterior difference has a finite endpoint formula -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem dyson_exterior_count_two_graph_difference_on_common_cut {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b c : ℝ) (GA GB : VerticalGraph)
    {BA BB MA MB : ℝ} (hBA : ∀ y,|(GA.path y).re| ≤ BA)
    (hVA : AEStronglyMeasurable GA.velocity volume) (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB)
    (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    {z : ℂ} (hNodes : ∀ i,z ≠ (x i:ℂ)) (hcz : z.re < c)
    (hSepA : (GA.path z.im).re ≠ z.re) (hSepB : (GB.path z.im).re ≠ z.re)
    (right : Prop) [Decidable right]
    (hCutA : (GA.path z.im).re < z.re ↔ right) (hCutB : (GB.path z.im).re < z.re ↔ right) :
    I*dysonVerticalCountKernel x t a c z-I*dysonVerticalCountKernel x t b c z=
      dysonGraphCountIntegrand x t a GA z-dysonGraphCountIntegrand x t b GB z+
        (if right then (2*Real.pi*I:ℂ)*(((b-a)/t:ℝ):ℂ) else 0) := by
  have hA := dysonGraphCountIntegrand_eq_extension_of_separated x ht a c GA hBA hVA hMA hSepA hcz
  have hB := dysonGraphCountIntegrand_eq_extension_of_separated x ht b c GB hBB hVB hMB hSepB hcz
  have hLogA := gaussianInverseHeat_log_derivative_off_nodes x ht a hNodes
  have hLogB := gaussianInverseHeat_log_derivative_off_nodes x ht b hNodes
  have hDiff :
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a) z-
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b) z=(((b-a)/t:ℝ):ℂ) := by
    rw [hLogA,hLogB]
    push_cast
    ring
  unfold dysonGraphCountExtension dysonGraphCutLogDerivative at hA hB
  simp only [hCutA,hCutB] at hA hB
  by_cases h : right
  · rw [if_pos h] at hA hB ⊢
    linear_combination -hA+hB+(2*Real.pi*I:ℂ)*hDiff
  · rw [if_neg h] at hA hB ⊢
    linear_combination -hA+hB

theorem dyson_hybrid_capped_opposite_count_difference_eq_endpoint_logs_add_jump
    {m : ℕ} {x : Fin (m+1) → ℝ} {t ua va ub vb c : ℝ}
    {ht : 0 < t} {hva : 0 < va} {hvb : 0 < vb}
    {hMassa : dysonHeightMass x ua va=t⁻¹} {hMassb : dysonHeightMass x ub vb=t⁻¹}
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    {a b j k : ℝ} (hab : a ≤ b) (hjk : j ≤ k)
    (L : DysonContourArc a b) (R : DysonContourArc j k)
    (hUpperL : ∀ z ∈ L.path '' Icc a b,0 ≤ z.im)
    (hUpperR : ∀ z ∈ R.path '' Icc j k,0 ≤ z.im)
    (hLeft : ∀ z ∈ L.path '' Icc a b,(∀ i,z ≠ (x i:ℂ)) ∧ z.re < c ∧
      z.re < (DA.graph.path z.im).re ∧ z.re < (DB.graph.path z.im).re)
    (hRight : ∀ z ∈ R.path '' Icc j k,(∀ i,z ≠ (x i:ℂ)) ∧ z.re < c ∧
      (DA.graph.path z.im).re < z.re ∧ (DB.graph.path z.im).re < z.re)
    (hRealL : (L.path a).im=0) (hRealR : (R.path k).im=0) :
    let Ea := dysonGraphEdge t x ua va
    let Eb := dysonGraphEdge t x ub vb
    let Q := fun z => I*dysonVerticalCountKernel x t Ea c z-I*dysonVerticalCountKernel x t Eb c z
    let H := fun z => dysonGraphCountIntegrand x t Ea DA.graph z-dysonGraphCountIntegrand x t Eb DB.graph z
    nativeReflectedDividedDifferencePair L R Q=
      nativeOppositeEndpointLogPair L R H+
        ((2*Real.pi*I:ℂ)*(((Eb-Ea)/t:ℝ):ℂ))*reflectedCauchyCorner (R.path j) (L.path b) := by
  intro Ea Eb Q H
  have hMetaL (e : Bool) : ∀ z ∈ (if e then L.conjugate else L).path '' Icc a b,
      (∀ i,z ≠ (x i:ℂ)) ∧ z.re < c ∧ z.re < (DA.graph.path z.im).re ∧ z.re < (DB.graph.path z.im).re := by
    cases e
    · exact hLeft
    · simp only [if_true]
      rintro z ⟨p,hp,rfl⟩
      have h := hLeft _ (mem_image_of_mem _ hp)
      refine ⟨?_,?_,?_,?_⟩
      · intro i he
        apply h.1 i
        have hh := congrArg conj he
        simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using hh
      · exact h.2.1
      · simpa only [DysonContourArc.conjugate,Complex.conj_re,Complex.conj_im,DA.reflection] using h.2.2.1
      · simpa only [DysonContourArc.conjugate,Complex.conj_re,Complex.conj_im,DB.reflection] using h.2.2.2
  have hMetaR (f : Bool) : ∀ z ∈ (if f then R.conjugate else R).path '' Icc j k,
      (∀ i,z ≠ (x i:ℂ)) ∧ z.re < c ∧ (DA.graph.path z.im).re < z.re ∧ (DB.graph.path z.im).re < z.re := by
    cases f
    · exact hRight
    · simp only [if_true]
      rintro z ⟨p,hp,rfl⟩
      have h := hRight _ (mem_image_of_mem _ hp)
      refine ⟨?_,?_,?_,?_⟩
      · intro i he
        apply h.1 i
        have hh := congrArg conj he
        simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using hh
      · exact h.2.1
      · simpa only [DysonContourArc.conjugate,Complex.conj_re,Complex.conj_im,DA.reflection] using h.2.2.1
      · simpa only [DysonContourArc.conjugate,Complex.conj_re,Complex.conj_im,DB.reflection] using h.2.2.2
  have hQC : Measurable Q :=
    ((measurable_dysonVerticalCountKernel x t Ea c).const_mul I).sub
      ((measurable_dysonVerticalCountKernel x t Eb c).const_mul I)
  have hHCL (e : Bool) : ContinuousOn H ((if e then L.conjugate else L).path '' Icc a b) := by
    intro z hz
    have h := hMetaL e z hz
    exact ((continuousAt_dysonGraphCountIntegrand_of_separated x ht Ea DA.graph DA.bounded_re DA.velocity_measurable
      DA.velocity_bound (gaussianInverseHeatIntegrand_ne_zero_of_not_start x t Ea z h.1) (ne_of_gt h.2.2.1)).sub
      (continuousAt_dysonGraphCountIntegrand_of_separated x ht Eb DB.graph DB.bounded_re DB.velocity_measurable
        DB.velocity_bound (gaussianInverseHeatIntegrand_ne_zero_of_not_start x t Eb z h.1) (ne_of_gt h.2.2.2))).continuousWithinAt
  have hHCR (f : Bool) : ContinuousOn H ((if f then R.conjugate else R).path '' Icc j k) := by
    intro z hz
    have h := hMetaR f z hz
    exact ((continuousAt_dysonGraphCountIntegrand_of_separated x ht Ea DA.graph DA.bounded_re DA.velocity_measurable
      DA.velocity_bound (gaussianInverseHeatIntegrand_ne_zero_of_not_start x t Ea z h.1) (ne_of_lt h.2.2.1)).sub
      (continuousAt_dysonGraphCountIntegrand_of_separated x ht Eb DB.graph DB.bounded_re DB.velocity_measurable
        DB.velocity_bound (gaussianInverseHeatIntegrand_ne_zero_of_not_start x t Eb z h.1) (ne_of_lt h.2.2.2))).continuousWithinAt
  have hQL (e : Bool) (z : ℂ) (hz : z ∈ (if e then L.conjugate else L).path '' Icc a b) : Q z=H z := by
    have h := hMetaL e z hz
    simpa only [if_false,add_zero] using dyson_exterior_count_two_graph_difference_on_common_cut x ht Ea Eb c DA.graph DB.graph
      DA.bounded_re DA.velocity_measurable DA.velocity_bound DB.bounded_re DB.velocity_measurable DB.velocity_bound
      h.1 h.2.1 (ne_of_gt h.2.2.1) (ne_of_gt h.2.2.2) False
      (iff_false_intro (not_lt_of_ge h.2.2.1.le)) (iff_false_intro (not_lt_of_ge h.2.2.2.le))
  have hQR (f : Bool) (z : ℂ) (hz : z ∈ (if f then R.conjugate else R).path '' Icc j k) :
      Q z=H z+(2*Real.pi*I:ℂ)*(((Eb-Ea)/t:ℝ):ℂ) := by
    have h := hMetaR f z hz
    simpa only [if_true] using dyson_exterior_count_two_graph_difference_on_common_cut x ht Ea Eb c DA.graph DB.graph
      DA.bounded_re DA.velocity_measurable DA.velocity_bound DB.bounded_re DB.velocity_measurable DB.velocity_bound
      h.1 h.2.1 (ne_of_lt h.2.2.1) (ne_of_lt h.2.2.2) True (iff_true_intro h.2.2.1) (iff_true_intro h.2.2.2)
  have hSlit : ∀ e f : Bool,∀ p ∈ Icc a b,∀ q ∈ Icc j k,
      (if f then conj (R.path q) else R.path q)-(if e then conj (L.path p) else L.path p) ∈ Complex.slitPlane := by
    intro e f p hp q hq
    have hL := hLeft _ (mem_image_of_mem _ hp)
    have hR := hRight _ (mem_image_of_mem _ hq)
    have hLU := hUpperL _ (mem_image_of_mem _ hp)
    have hRU := hUpperR _ (mem_image_of_mem _ hq)
    cases e <;> cases f
    · exact sub_mem_slitPlane_of_graph_straddling DA.graph hR.2.2.1 hL.2.2.1.le
    · exact conj_sub_mem_slitPlane_of_nonnegative_graph_straddling DA.graph hRU hLU hR.2.2.1 hL.2.2.1.le
    · exact sub_conj_mem_slitPlane_of_nonnegative_graph_straddling DA.graph hRU hLU hR.2.2.1 hL.2.2.1.le
    · have h := sub_mem_slitPlane_of_graph_straddling DA.graph hR.2.2.1 hL.2.2.1.le
      rcases Complex.mem_slitPlane_iff.mp h with hRe|hIm
      · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [ite_true,Complex.sub_re,Complex.conj_re] using hRe))
      · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [if_true,←map_sub,Complex.conj_im,neg_ne_zero] using hIm))
  exact native_reflected_opposite_real_caps_pair_eq_endpoint_logs_add_side_jump hab hjk L R Q H _ hQC
    hHCL hHCR hQL hQR hRealL hRealR hSlit

end
end AggarwalHuang

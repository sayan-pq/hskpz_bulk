import AggarwalHuang.VerticalGraphCutSideSeparation
import AggarwalHuang.GaussianPoleStripNorm
import Mathlib.MeasureTheory.Integral.Prod

/-! # Cut-selected exponential poles are genuinely jointly integrable on finite arcs -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem selected_exponential_pole_product_integrable
    (G : VerticalGraph) (X Z V c : ℝ → ℂ) (hX : Continuous X) (hZ : Continuous Z)
    (hV : Measurable V) (hC : Measurable c) {a b d e δ : ℝ}
    (hcI : IntegrableOn c (Icc a b) volume) (hVI : IntegrableOn V (Icc d e) volume)
    (hXU : ∀ r ∈ Icc a b,0 < (X r).im) (hZU : ∀ s ∈ Icc d e,0 < (Z s).im)
    (left reflect : Bool)
    (hFar : ∀ s ∈ Icc d e,if left then (Z s).re < (G.path (Z s).im).re else (G.path (Z s).im).re < (Z s).re)
    (hCore : ∀ r ∈ Icc a b,c r ≠ 0 →
      if left then (G.path (X r).im).re ≤ (X r).re else (X r).re ≤ (G.path (X r).im).re) :
    IntegrableOn (fun p : ℝ × ℝ =>
      poleStripReflection reflect (c p.1)*V p.2*
        Complex.exp (-(δ:ℂ)*(Z p.2-poleStripReflection reflect (X p.1)))/
          (Z p.2-poleStripReflection reflect (X p.1))^2)
      (Icc a b ×ˢ Icc d e) ((volume : Measure ℝ).prod volume) := by
  let T := Icc a b ×ˢ Icc d e
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Icc d e)
  let K := fun p : ℝ × ℝ => poleStripReflection reflect (c p.1)*V p.2*
    Complex.exp (-(δ:ℂ)*(Z p.2-poleStripReflection reflect (X p.1)))/
      (Z p.2-poleStripReflection reflect (X p.1))^2
  have hGap : ∃ ε : ℝ,0 < ε ∧ ∀ r ∈ Icc a b,c r ≠ 0 → ∀ s ∈ Icc d e,ε ≤ ‖Z s-X r‖ := by
    have hK : IsCompact (Z '' Icc d e) := isCompact_Icc.image hZ
    cases left
    · obtain ⟨ε,hε,h⟩ := G.exists_compact_right_side_distance hK (by
        rintro _ ⟨s,hs,rfl⟩
        exact hFar s hs)
      exact ⟨ε,hε,fun r hr hc s hs => h (Z s) (mem_image_of_mem Z hs) (X r) (hCore r hr hc)⟩
    · obtain ⟨ε,hε,h⟩ := G.exists_compact_left_side_distance hK (by
        rintro _ ⟨s,hs,rfl⟩
        exact hFar s hs)
      exact ⟨ε,hε,fun r hr hc s hs => h (Z s) (mem_image_of_mem Z hs) (X r) (hCore r hr hc)⟩
  obtain ⟨ε,hε,hGap⟩ := hGap
  let F := fun p : ℝ × ℝ => Complex.exp (-(δ:ℂ)*(Z p.2-X p.1))
  have hFC : Continuous F := by
    dsimp only [F]
    exact Complex.continuous_exp.comp (continuous_const.mul ((hZ.comp continuous_snd).sub (hX.comp continuous_fst)))
  have hTC : IsCompact T := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hTC.exists_bound_of_continuousOn hFC.continuousOn
  have hRefNorm (z : ℂ) : ‖poleStripReflection reflect z‖=‖z‖ := by cases reflect <;> simp [poleStripReflection]
  have hExp (p : ℝ × ℝ) : ‖Complex.exp (-(δ:ℂ)*(Z p.2-poleStripReflection reflect (X p.1)))‖=‖F p‖ := by
    cases reflect <;> simp [F,poleStripReflection,Complex.norm_exp,Complex.mul_re]
  have hDom (p : ℝ × ℝ) (hp : p ∈ T) : ‖K p‖ ≤ (|B|/ε^2)*(‖c p.1‖*‖V p.2‖) := by
    by_cases hc : c p.1=0
    · simp only [K,hc,poleStripReflection,map_zero,ite_self,zero_mul,zero_div,norm_zero]
      positivity
    · have hOrd : ε ≤ ‖Z p.2-X p.1‖ := hGap p.1 hp.1 hc p.2 hp.2
      have hDen : ε^2 ≤ ‖Z p.2-poleStripReflection reflect (X p.1)‖^2 := by
        have hOrdSq := (sq_le_sq₀ hε.le (norm_nonneg (Z p.2-X p.1))).mpr hOrd
        cases reflect
        · exact hOrdSq
        · change ε^2 ≤ ‖Z p.2-conj (X p.1)‖^2
          have h := upperHalfPlane_norm_square_gap (Z p.2) (X p.1)
          nlinarith only [h,hOrdSq,mul_pos (hZU p.2 hp.2) (hXU p.1 hp.1)]
      have hEBound : ‖Complex.exp (-(δ:ℂ)*(Z p.2-poleStripReflection reflect (X p.1)))‖ ≤ |B| :=
        (hExp p).trans_le ((hB p hp).trans (le_abs_self B))
      calc
        _ = (‖c p.1‖*‖V p.2‖*‖Complex.exp (-(δ:ℂ)*(Z p.2-poleStripReflection reflect (X p.1)))‖)/
            ‖Z p.2-poleStripReflection reflect (X p.1)‖^2 := by
              simp only [K,norm_div,norm_mul,norm_pow,hRefNorm]
        _ ≤ (‖c p.1‖*‖V p.2‖*|B|)/‖Z p.2-poleStripReflection reflect (X p.1)‖^2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEBound (by positivity)) (sq_nonneg _)
        _ ≤ (‖c p.1‖*‖V p.2‖*|B|)/ε^2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε) hDen
        _ = _ := by ring
  have hEnv : Integrable (fun p : ℝ × ℝ => (|B|/ε^2)*(‖c p.1‖*‖V p.2‖)) (μ.prod ν) :=
    (hcI.norm.mul_prod hVI.norm).const_mul (|B|/ε^2)
  have hEnvT : IntegrableOn (fun p : ℝ × ℝ => (|B|/ε^2)*(‖c p.1‖*‖V p.2‖)) T
      ((volume : Measure ℝ).prod volume) := by
    simpa only [T,μ,ν,IntegrableOn,Measure.prod_restrict] using hEnv
  have hKM : Measurable K := by
    have hXM := hX.measurable
    have hZM := hZ.measurable
    cases reflect <;> simp only [K,poleStripReflection,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  exact hEnvT.mono' hKM.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono hDom)

end
end AggarwalHuang

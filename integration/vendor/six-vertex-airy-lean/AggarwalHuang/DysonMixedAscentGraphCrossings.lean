import AggarwalHuang.DysonCriticalPhaseValueContinuity
import AggarwalHuang.DysonCappedAscentCrossings
import AggarwalHuang.DysonArcGraphAvoidance

/-!
# Global mixed-observation ascent/graph crossings are finite

Two distinct observation parameters and two fixed imaginary phase
values determine a single height. A vertical graph has only one point
at that height. A true quadratic radial phase has finite fibers, so no
local Morse radius or quantitative separation is needed for avoidance.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem finite_fibers_of_quadratic_complex_phase (S : ℝ → ℂ) (Φ : ℂ → ℂ)
    (c : ℂ) {K : ℝ} (hK : K ≠ 0)
    (hPhase : ∀ r, Φ (S r) = c+((K*r^2:ℝ):ℂ)) (z : ℂ) :
    Set.Finite {r : ℝ | S r = z} := by
  by_cases hEmpty : {r : ℝ | S r = z} = ∅
  · rw [hEmpty]; exact finite_empty
  · obtain ⟨r₀,hr₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    apply ((finite_singleton (-r₀)).insert r₀).subset
    intro r hr
    have hEq := congrArg Complex.re ((hPhase r).symm.trans
      ((congrArg Φ (hr.trans hr₀.symm)).trans (hPhase r₀)))
    simp only [Complex.add_re,Complex.ofReal_re] at hEq
    have hSq : r^2 = r₀^2 := mul_left_cancel₀ hK (add_left_cancel hEq)
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hSq with h | h
    · exact Or.inl h
    · exact Or.inr (mem_singleton_iff.mpr h)

theorem eq_im_of_two_dyson_phase_levels {n : ℕ} (x : Fin n → ℝ) {t a b : ℝ}
    (ht : 0 < t) (hab : a ≠ b) {w z : ℂ}
    (hA : (finiteDysonPhase t a x w).im = (finiteDysonPhase t a x z).im)
    (hB : (finiteDysonPhase t b x w).im = (finiteDysonPhase t b x z).im) :
    w.im = z.im := by
  have hW := congrArg Complex.im (finiteDysonPhase_observation_sub x ht a b w)
  have hZ := congrArg Complex.im (finiteDysonPhase_observation_sub x ht a b z)
  simp only [Complex.sub_im,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_div,zero_mul,add_zero,sub_zero] at hW hZ
  have hMul : ((b-a)/t)*w.im = ((b-a)/t)*z.im := by rw [←hW,←hZ,hA,hB]
  exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hab.symm) ht.ne') hMul

theorem finite_mixed_radial_ascent_graph_crossings {n : ℕ} (x : Fin n → ℝ)
    {t a b K θ : ℝ} (ht : 0 < t) (hab : a ≠ b) (hK : K ≠ 0)
    (G : VerticalGraph) (hGraph : ∀ y, 0 < y → (finiteDysonPhase t a x (G.path y)).im = θ)
    (S : ℝ → ℂ) (hUpper : ∀ r, 0 < (S r).im) (c : ℂ)
    (hPhase : ∀ r, finiteDysonPhase t b x (S r) = c+((K*r^2:ℝ):ℂ)) :
    Set.Finite {r : ℝ | (G.path (S r).im).re = (S r).re} := by
  let C := {r : ℝ | (G.path (S r).im).re = (S r).re}
  by_cases hEmpty : C = ∅
  · rw [show {r : ℝ | (G.path (S r).im).re = (S r).re} = C from rfl,hEmpty]
    exact finite_empty
  · obtain ⟨r₀,hr₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hOnGraph (r : ℝ) (hr : r ∈ C) : G.path (S r).im = S r :=
      Complex.ext hr (G.im_path _)
    apply (finite_fibers_of_quadratic_complex_phase S (finiteDysonPhase t b x) c hK hPhase (S r₀)).subset
    intro r hr
    have hA : (finiteDysonPhase t a x (S r)).im = (finiteDysonPhase t a x (S r₀)).im := by
      have h₁ := hGraph (S r).im (hUpper r)
      have h₀ := hGraph (S r₀).im (hUpper r₀)
      rw [hOnGraph r hr] at h₁
      rw [hOnGraph r₀ hr₀] at h₀
      exact h₁.trans h₀.symm
    have hB : (finiteDysonPhase t b x (S r)).im = (finiteDysonPhase t b x (S r₀)).im := by
      rw [hPhase,hPhase]
      simp only [Complex.add_im,Complex.ofReal_im,add_zero]
    have hHeight := eq_im_of_two_dyson_phase_levels x ht hab hA hB
    exact (hOnGraph r hr).symm.trans ((congrArg G.path hHeight).trans (hOnGraph r₀ hr₀))

theorem ae_ne_zero_of_three_piece_countable_core
    (f : ℝ → ℝ) {A B c d a b : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (C : Set ℝ) (hC : C.Countable)
    (hLeft : ∀ q ∈ Icc A c, f q ≠ 0)
    (hRight : ∀ q ∈ Icc d B, f q ≠ 0)
    (hCore : ∀ q ∈ Icc c d, f q = 0 → affineIntervalParameter a b c d q ∈ C) :
    ∀ᵐ q ∂volume.restrict (Ioc A B), f q ≠ 0 := by
  have hCount := hC.preimage (injective_affineIntervalParameter hab hcd)
  filter_upwards [hCount.ae_notMem (volume.restrict (Ioc A B)),
    ae_restrict_mem measurableSet_Ioc] with q hNo hq
  intro hZero
  by_cases hqc : q ≤ c
  · exact hLeft q ⟨hq.1.le,hqc⟩ hZero
  · by_cases hdq : d ≤ q
    · exact hRight q ⟨hdq,hq.2⟩ hZero
    · exact hNo (hCore q ⟨(lt_of_not_ge hqc).le,(lt_of_not_ge hdq).le⟩ hZero)

theorem dyson_mixed_capped_ascent_crossings_ae {n : ℕ} (x : Fin n → ℝ)
    {t E₁ E₂ K θ Bγ : ℝ} (ht : 0 < t) (hObs : E₁ ≠ E₂) (hK : K ≠ 0)
    (γ : VerticalGraph) (hBound : ∀ y, |(γ.path y).re| ≤ Bγ)
    (hGraph : ∀ y, 0 < y → (finiteDysonPhase t E₁ x (γ.path y)).im = θ)
    (hReflect : ∀ y, γ.path (-y) = conj (γ.path y))
    (S : ℝ → ℂ) (hUpper : ∀ r, 0 < (S r).im) (C : ℂ)
    (hPhase : ∀ r, finiteDysonPhase t E₂ x (S r) = C+((K*r^2:ℝ):ℂ))
    {a b A B c d : ℝ} (hab : a < b) (hcd : c < d)
    (hLeft : A < -Bγ-1) (hRight : Bγ+1 < B)
    (Γ : DysonEnclosingContour A B) (hLower : Γ.lower = Γ.upper.conjugate)
    (hLPath : ∀ q ∈ Icc A c, Γ.upper.path q = verticalLinePoint A
      (affineIntervalParameter 0 (S a).im A c q))
    (hMPath : ∀ q ∈ Icc c d, Γ.upper.path q = S (affineIntervalParameter a b c d q))
    (hRPath : ∀ q ∈ Icc d B, Γ.upper.path q = verticalLinePoint B
      (affineIntervalParameter (S b).im 0 d B q)) :
    (∀ᵐ q ∂volume.restrict (Ioc A B),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re) ∧
    (∀ᵐ q ∂volume.restrict (Ioc A B),
      (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re) := by
  let f := fun q : ℝ => (γ.path (Γ.upper.path q).im).re-(Γ.upper.path q).re
  have hCore := finite_mixed_radial_ascent_graph_crossings x ht hObs hK γ hGraph S hUpper C hPhase
  have hL (q : ℝ) (hq : q ∈ Icc A c) : f q ≠ 0 := by
    have hRe : (Γ.upper.path q).re = A := by rw [hLPath q hq,verticalLinePoint_re]
    have hB := (abs_le.mp (hBound (Γ.upper.path q).im)).1
    dsimp only [f]
    rw [hRe]
    linarith only [hB,hLeft]
  have hR (q : ℝ) (hq : q ∈ Icc d B) : f q ≠ 0 := by
    have hRe : (Γ.upper.path q).re = B := by rw [hRPath q hq,verticalLinePoint_re]
    have hB := (abs_le.mp (hBound (Γ.upper.path q).im)).2
    dsimp only [f]
    rw [hRe]
    linarith only [hB,hRight]
  have hAE : ∀ᵐ q ∂volume.restrict (Ioc A B), f q ≠ 0 := by
    apply ae_ne_zero_of_three_piece_countable_core f hab.ne hcd.ne _ hCore.countable hL hR
    intro q hq hZero
    change (γ.path (S (affineIntervalParameter a b c d q)).im).re =
      (S (affineIntervalParameter a b c d q)).re
    have h := sub_eq_zero.mp hZero
    simpa only [hMPath q hq] using h
  have hUpperAE : ∀ᵐ q ∂volume.restrict (Ioc A B),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re :=
    hAE.mono fun _ h => sub_ne_zero.mp h
  refine ⟨hUpperAE,hUpperAE.mono ?_⟩
  intro q hq
  rw [hLower]
  change (γ.path (conj (Γ.upper.path q)).im).re ≠ (conj (Γ.upper.path q)).re
  rw [Complex.conj_im,Complex.conj_re,hReflect,Complex.conj_re]
  exact hq

end
end AggarwalHuang

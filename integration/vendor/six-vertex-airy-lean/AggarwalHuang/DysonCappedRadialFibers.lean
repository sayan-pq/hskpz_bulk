import AggarwalHuang.DysonMixedAscentGraphCrossings

/-! # Countable fibers of actual capped quadratic-phase contours -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem countable_fibers_capped_quadratic_phase_arc
    {A B c d a b : ℝ} (hAc : A < c) (hcd : c < d) (hdB : d < B) (hab : a < b)
    (S : ℝ → ℂ) (Φ : ℂ → ℂ) (C : ℂ) {K : ℝ} (hK : K ≠ 0)
    (hPhase : ∀ r, Φ (S r) = C+((K*r^2:ℝ):ℂ))
    (hAHeight : 0 < (S a).im) (hBHeight : 0 < (S b).im)
    (γ : DysonContourArc A B)
    (hLPath : ∀ q ∈ Icc A c, γ.path q = verticalLinePoint A
      (affineIntervalParameter 0 (S a).im A c q))
    (hMPath : ∀ q ∈ Icc c d, γ.path q = S (affineIntervalParameter a b c d q))
    (hRPath : ∀ q ∈ Icc d B, γ.path q = verticalLinePoint B
      (affineIntervalParameter (S b).im 0 d B q)) :
    ∀ z : ℂ, {q : ℝ | q ∈ Icc A B ∧ γ.path q = z}.Countable := by
  intro z
  have hLInj : InjOn γ.path (Icc A c) := by
    intro q hq r hr he
    have h := congrArg Complex.im he
    rw [hLPath q hq,hLPath r hr,verticalLinePoint_im,verticalLinePoint_im] at h
    exact injective_affineIntervalParameter hAHeight.ne hAc.ne h
  have hRInj : InjOn γ.path (Icc d B) := by
    intro q hq r hr he
    have h := congrArg Complex.im he
    rw [hRPath q hq,hRPath r hr,verticalLinePoint_im,verticalLinePoint_im] at h
    exact injective_affineIntervalParameter hBHeight.ne' hdB.ne h
  have hL : {q : ℝ | q ∈ Icc A c ∧ γ.path q = z}.Countable := by
    apply Set.Subsingleton.countable
    intro q hq r hr
    exact hLInj hq.1 hr.1 (hq.2.trans hr.2.symm)
  have hR : {q : ℝ | q ∈ Icc d B ∧ γ.path q = z}.Countable := by
    apply Set.Subsingleton.countable
    intro q hq r hr
    exact hRInj hq.1 hr.1 (hq.2.trans hr.2.symm)
  have hM : {q : ℝ | q ∈ Icc c d ∧ γ.path q = z}.Countable := by
    have hPre := (finite_fibers_of_quadratic_complex_phase S Φ C hK hPhase z).countable.preimage
      (injective_affineIntervalParameter hab.ne hcd.ne)
    apply hPre.mono
    intro q hq
    change S (affineIntervalParameter a b c d q) = z
    rw [←hMPath q hq.1]
    exact hq.2
  apply ((hL.union hM).union hR).mono
  intro q hq
  by_cases hqc : q ≤ c
  · exact Or.inl (Or.inl ⟨⟨hq.1.1,hqc⟩,hq.2⟩)
  · by_cases hdq : d ≤ q
    · exact Or.inr ⟨⟨hdq,hq.1.2⟩,hq.2⟩
    · exact Or.inl (Or.inr ⟨⟨(lt_of_not_ge hqc).le,(lt_of_not_ge hdq).le⟩,hq.2⟩)

theorem DysonContourArc.countable_fibers_conjugate {a b : ℝ} (γ : DysonContourArc a b)
    (hFiber : ∀ z : ℂ, {r : ℝ | r ∈ Icc a b ∧ γ.path r = z}.Countable) :
    ∀ z : ℂ, {r : ℝ | r ∈ Icc a b ∧ γ.conjugate.path r = z}.Countable := by
  intro z
  apply (hFiber (conj z)).mono
  intro r hr
  refine ⟨hr.1,?_⟩
  have h := congrArg conj hr.2
  simpa only [DysonContourArc.conjugate,map_star,starRingEnd_apply,star_star] using h

end
end AggarwalHuang

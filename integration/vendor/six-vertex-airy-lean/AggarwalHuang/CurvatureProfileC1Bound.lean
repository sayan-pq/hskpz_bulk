import AggarwalHuang.CurvatureLocalProbability

/-!
# First-derivative bounds for curvature profiles
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem curvatureProfile_derivative_bound {f : ℝ → ℝ} {a b M K : ℝ}
    (hab : a < b) (hf : ContDiff ℝ 2 f) (hK : 0 ≤ K)
    (hValue : ∀ t ∈ Icc a b, |f t| ≤ M)
    (hSecond : ∀ t ∈ Icc a b, |deriv (deriv f) t| ≤ K) :
    ∀ t ∈ Icc a b, |deriv f t| ≤ 2*M/(b-a)+2*K*(b-a) := by
  intro t ht
  have h := localCurvature_derivative_difference_le (f := f) (g := fun _ => (0:ℝ))
    (κ := 0) hab hf contDiff_const (fun s hs => by simpa only [sub_zero] using hValue s hs)
    (fun s hs => by simpa only [add_zero] using hSecond s hs)
    (fun _ _ => by simpa only [deriv_const',deriv_const,zero_add,abs_zero] using hK) ht
  simpa only [deriv_const,sub_zero] using h

theorem curvatureGlobalApproximation_exists_C1Bound {Ω : Type*} {X : Ω → ℝ → ℝ}
    {A δ M : ℝ} {n : ℕ} (hA : 0 < A) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hn : 1 ≤ (n:ℝ)) (hLog : 1 ≤ Real.log (n:ℝ)) {ω : Ω}
    (hX : ∀ s ∈ Icc (-A/2) (A/2), |X ω s| ≤ M)
    (hApprox : ω ∈ curvatureGlobalApproximationEvent X A δ n) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      (∀ s ∈ Icc (-A/2) (A/2), |g s-X ω s| < (n:ℝ)^(-(13/15:ℝ)) ∧
        |deriv (deriv g) s+Real.sqrt 2| ≤ δ^(1/8:ℝ)+(Real.log (n:ℝ))^(-(1/4:ℝ))) ∧
      ∀ s ∈ Icc (-A/2) (A/2), |g s| ≤ M+1 ∧
        |deriv g s| ≤ 2*(M+1)/A+2*(2+Real.sqrt 2)*A := by
  obtain ⟨g,hg,hgApprox⟩ := hApprox
  have hNoise : (n:ℝ)^(-(13/15:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hδError : δ^(1/8:ℝ) ≤ 1 := Real.rpow_le_one hδ hδ₁ (by norm_num)
  have hLogError : (Real.log (n:ℝ))^(-(1/4:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hLog (by norm_num)
  have hValue (s : ℝ) (hs : s ∈ Icc (-A/2) (A/2)) : |g s| ≤ M+1 := by
    have h := (abs_sub (g s-X ω s) (-X ω s)).trans
      (add_le_add (hgApprox s hs).1.le (by simpa only [abs_neg] using hX s hs))
    have h' : |g s| ≤ (n:ℝ)^(-(13/15:ℝ))+M := by simpa only [sub_neg_eq_add,sub_add_cancel] using h
    linarith only [h',hNoise]
  have hSecond (s : ℝ) (hs : s ∈ Icc (-A/2) (A/2)) : |deriv (deriv g) s| ≤ 2+Real.sqrt 2 := by
    have h := (abs_sub (deriv (deriv g) s+Real.sqrt 2) (Real.sqrt 2)).trans
      (add_le_add (hgApprox s hs).2 (le_refl |Real.sqrt 2|))
    simp only [add_sub_cancel_right,abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    linarith only [h,hδError,hLogError]
  have hDer := curvatureProfile_derivative_bound (by linarith only [hA] : -A/2 < A/2)
    hg (by positivity : 0 ≤ 2+Real.sqrt 2) hValue hSecond
  refine ⟨g,hg,hgApprox,fun s hs => ⟨hValue s hs,?_⟩⟩
  simpa only [show A/2-(-A/2)=A by ring] using hDer s hs

end

end AggarwalHuang

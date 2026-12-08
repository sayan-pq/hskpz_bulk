import AggarwalHuang.CurvatureFiniteGluing

/-!
# Uniform derivative bounds for the curvature interpolation cutoff
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem exists_curvatureCutoff_derivative_bounds :
    ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∀ a η : ℝ, 0 < η → ∀ j : ℕ,
      ∀ t ∈ Icc (a+(j:ℝ)*η) (a+((j:ℝ)+1)*η),
        |deriv (curvatureCutoff a η j) t| ≤ K₁/η ∧
        |deriv (deriv (curvatureCutoff a η j)) t| ≤ K₂/η^2 := by
  have h₁ : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  have h₂ : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((Real.smoothTransition.contDiff (n := 2)).deriv').continuous_deriv_one
  obtain ⟨M₁,hM₁⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 2)).image h₁.abs).bddAbove
  obtain ⟨M₂,hM₂⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 2)).image h₂.abs).bddAbove
  let B₁ := max 0 M₁
  let B₂ := max 0 M₂
  have hB₁ : 0 ≤ B₁ := le_max_left _ _
  have hB₂ : 0 ≤ B₂ := le_max_left _ _
  refine ⟨3*B₁,mul_nonneg (by norm_num) hB₁,9*B₂,mul_nonneg (by norm_num) hB₂,?_⟩
  intro a η hη j t ht
  let v (t : ℝ) := 3*(t-(a+(j:ℝ)*η))/η-1
  have hArg : v t ∈ Icc (-1:ℝ) 2 := by
    constructor
    · dsimp only [v]
      have H : 0 ≤ 3*(t-(a+(j:ℝ)*η))/η := div_nonneg (by linarith only [ht.1]) hη.le
      linarith only [H]
    · dsimp only [v]
      have H : 3*(t-(a+(j:ℝ)*η))/η ≤ 3 := (div_le_iff₀ hη).mpr (by linarith only [ht.2])
      linarith only [H]
  have hDer (s : ℝ) : HasDerivAt (curvatureCutoff a η j)
      (deriv Real.smoothTransition (v s)*(3/η)) s := by
    have h := ((((hasDerivAt_id s).sub_const (a+(j:ℝ)*η)).const_mul 3).div_const η).sub_const 1
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (v s)).hasDerivAt.comp s
      (by simpa only [v, id_eq, mul_one] using h)
  have hDerEq : deriv (curvatureCutoff a η j) =
      (fun s => deriv Real.smoothTransition (v s)*(3/η)) := funext fun s => (hDer s).deriv
  have h₂D : HasDerivAt (deriv (curvatureCutoff a η j))
      (deriv (deriv Real.smoothTransition) (v t)*(3/η)*(3/η)) t := by
    rw [hDerEq]
    have h := ((((hasDerivAt_id t).sub_const (a+(j:ℝ)*η)).const_mul 3).div_const η).sub_const 1
    exact (((Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two (v t)).hasDerivAt.comp t
      (by simpa only [v, id_eq, mul_one] using h)).mul_const _
  have H₁ : |deriv Real.smoothTransition (v t)| ≤ B₁ :=
    (hM₁ (mem_image_of_mem _ hArg)).trans (le_max_right _ _)
  have H₂ : |deriv (deriv Real.smoothTransition) (v t)| ≤ B₂ :=
    (hM₂ (mem_image_of_mem _ hArg)).trans (le_max_right _ _)
  constructor
  · rw [(hDer t).deriv,abs_mul,abs_of_pos (div_pos (by norm_num : (0:ℝ)<3) hη)]
    exact (mul_le_mul_of_nonneg_right H₁ (by positivity)).trans_eq (by ring)
  · rw [h₂D.deriv,abs_mul,abs_mul,abs_of_pos (div_pos (by norm_num : (0:ℝ)<3) hη)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H₂ (by positivity))
      (by positivity)).trans_eq (by ring)

theorem exists_curvatureMeshGlue_uniform_constant :
    ∃ C ≥ 1, ∀ a η ε θ κ : ℝ, 0 < η → ∀ n : ℕ, 0 < n →
      ∀ F : Fin (n+1) → ℝ → ℝ, ∀ X : ℝ → ℝ,
        (∀ i, ContDiff ℝ 2 (F i)) →
        (∀ j : Fin n, ∀ t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η),
          |F j.castSucc t-X t| ≤ ε ∧ |F j.succ t-X t| ≤ ε) →
        (∀ j : Fin n, ∀ t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η),
          |deriv (deriv (F j.castSucc)) t+κ| ≤ θ ∧
          |deriv (deriv (F j.succ)) t+κ| ≤ θ) →
        ∀ t ∈ Icc a (a+(n:ℝ)*η),
          |curvatureMeshGlue a η n F t-X t| ≤ ε ∧
          |deriv (deriv (curvatureMeshGlue a η n F)) t+κ| ≤ C*(ε/η^2+θ) := by
  obtain ⟨K₁,hK₁,K₂,hK₂,hCut⟩ := exists_curvatureCutoff_derivative_bounds
  let C := 2*K₂+12*K₁+1
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hK₁,hK₂]
  refine ⟨C,hC,?_⟩
  intro a η ε θ κ hη n hn F X hF hValue hCurv t ht
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hValue ⟨0,hn⟩ a (by simp; positivity)).1
  have hθ : 0 ≤ θ := (abs_nonneg _).trans (hCurv ⟨0,hn⟩ a (by simp; positivity)).1
  have H := curvatureMeshGlue_global_bounds hη hn F X hF hValue hCurv
    (fun j s hs => hCut a η hη j.val s hs) t ht
  refine ⟨H.1,H.2.trans ?_⟩
  have hEq : (K₂/η^2)*(2*ε)+2*(K₁/η)*(4*ε/η+2*θ*η)+θ =
      (2*K₂+8*K₁)*(ε/η^2)+(4*K₁+1)*θ := by field_simp [hη.ne']; ring
  rw [hEq]
  have h₁ : 2*K₂+8*K₁ ≤ C := by dsimp only [C]; linarith only [hK₁]
  have h₂ : 4*K₁+1 ≤ C := by dsimp only [C]; linarith only [hK₁,hK₂]
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (div_nonneg hε (sq_nonneg η)))
    (mul_le_mul_of_nonneg_right h₂ hθ)).trans_eq (mul_add C _ _).symm

end

end AggarwalHuang

import AggarwalHuang.VerticalGraphPoleLimit

/-!
# Exact deformation of entire integrands onto a vertical graph
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

def verticalLinePoint (u a : ℝ) : ℂ := (u:ℂ)+(a:ℂ)*I

@[simp] theorem verticalLinePoint_re (u a : ℝ) : (verticalLinePoint u a).re = u := by
  simp [verticalLinePoint,Complex.add_re,Complex.mul_re]

@[simp] theorem verticalLinePoint_im (u a : ℝ) : (verticalLinePoint u a).im = a := by
  simp [verticalLinePoint,Complex.add_im,Complex.mul_im]

theorem VerticalGraph.path_eq_linePoint (γ : VerticalGraph) (a : ℝ) :
    γ.path a = verticalLinePoint (γ.path a).re a := by
  apply Complex.ext <;> simp [γ.im_path]

theorem VerticalGraph.norm_horizontal_cap_le (γ : VerticalGraph) {B : ℝ}
    (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B) (c a : ℝ)
    {f : ℂ → ℂ} {M : ℝ}
    (hBound : ∀ u ∈ Icc (-(max B |c|)) (max B |c|), ‖f (verticalLinePoint u a)‖ ≤ M) :
    ‖∫ u in (γ.path a).re..c, f (verticalLinePoint u a)‖ ≤ (B+|c|)*M := by
  have hC : |(γ.path a).re-c| ≤ B+|c| := (abs_sub _ _).trans (add_le_add (hB a) le_rfl)
  have hM (u : ℝ) (hu : u ∈ uIcc (γ.path a).re c) :
      u ∈ Icc (-(max B |c|)) (max B |c|) := by
    have h1 : (γ.path a).re ∈ Icc (-(max B |c|)) (max B |c|) := by
      have H := abs_le.mp (hB a)
      exact ⟨(neg_le_neg (le_max_left _ _)).trans H.1,H.2.trans (le_max_left _ _)⟩
    have h2 : c ∈ Icc (-(max B |c|)) (max B |c|) :=
      ⟨(neg_le_neg (le_max_right _ _)).trans (neg_abs_le c),(le_abs_self c).trans (le_max_right _ _)⟩
    exact (uIcc_subset_Icc h1 h2) hu
  have hg : 0 ≤ M := (norm_nonneg _).trans (hBound c
    ⟨(neg_le_neg (le_max_right _ _)).trans (neg_abs_le c),
      (le_abs_self c).trans (le_max_right _ _)⟩)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u hu => hBound u (hM u (uIoc_subset_uIcc hu)))
  rw [abs_sub_comm (γ.path a).re c] at hC
  exact H.trans ((mul_le_mul_of_nonneg_left hC hg).trans_eq (mul_comm _ _))

set_option maxHeartbeats 700000 in
theorem VerticalGraph.integral_entire_sub_eq_caps (γ : VerticalGraph)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {lo hi : ℝ} (hab : lo ≤ hi) (c : ℝ) :
    (∫ a in lo..hi, γ.velocity a*f (γ.path a)) -
        I*(∫ a in lo..hi, f (verticalLinePoint c a)) =
      (∫ u in (γ.path lo).re..c, f (verticalLinePoint u lo)) -
        ∫ u in (γ.path hi).re..c, f (verticalLinePoint u hi) := by
  let K := γ.path '' Icc lo hi ∪ (verticalLinePoint c) '' Icc lo hi ∪
    (fun u => verticalLinePoint u lo) '' uIcc (γ.path lo).re c ∪
    (fun u => verticalLinePoint u hi) '' uIcc (γ.path hi).re c
  have hC1 : Continuous (verticalLinePoint c) := by unfold verticalLinePoint; fun_prop
  have hC2 (a : ℝ) : Continuous (fun u => verticalLinePoint u a) := by unfold verticalLinePoint; fun_prop
  have hK : IsCompact K := (((isCompact_Icc.image γ.continuous_path).union
    (isCompact_Icc.image hC1)).union (isCompact_uIcc.image (hC2 lo))).union
      (isCompact_uIcc.image (hC2 hi))
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:ℂ)
  obtain ⟨F,hF⟩ := (hf.differentiableOn : DifferentiableOn ℂ f (ball 0 R)).isExactOn_ball
  have hGraph : (∫ a in lo..hi, γ.velocity a*f (γ.path a)) =
      F (γ.path hi)-F (γ.path lo) :=
    (γ.arc lo hi).integral_eq_sub_of_primitive hab
      (fun z hz => hF z (hR (Or.inl (Or.inl (Or.inl hz))))) hf.continuous.continuousOn
  have hVertical : I*(∫ a in lo..hi, f (verticalLinePoint c a)) =
      F (verticalLinePoint c hi)-F (verticalLinePoint c lo) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a : ℝ => F (verticalLinePoint c a))
    · intro a ha
      have hD := ((hasDerivAt_id a).ofReal_comp.mul_const I).const_add (c:ℂ)
      have hLoc := hF _ (hR (Or.inl (Or.inl (Or.inr
        (mem_image_of_mem _ (uIcc_of_le hab ▸ ha))))))
      have H := hLoc.scomp a hD
      convert H using 1
      · rfl
      · simp only [Complex.ofReal_one, one_mul, smul_eq_mul]
    · exact (hf.continuous.comp hC1).intervalIntegrable _ _ |>.const_mul I
  have hHorizontal (a : ℝ) (ha : a = lo ∨ a = hi) :
      (∫ u in (γ.path a).re..c, f (verticalLinePoint u a)) =
        F (verticalLinePoint c a)-F (γ.path a) := by
    rw [γ.path_eq_linePoint a]
    simp only [verticalLinePoint_re]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => F (verticalLinePoint u a))
    · intro u hu
      have hIn : verticalLinePoint u a ∈ K := by
        rcases ha with rfl | rfl
        · exact Or.inl (Or.inr (mem_image_of_mem _ hu))
        · exact Or.inr (mem_image_of_mem _ hu)
      have hD := (hasDerivAt_id u).ofReal_comp.add_const ((a:ℂ)*I)
      have H := (hF _ (hR hIn)).scomp u hD
      simpa only [verticalLinePoint, id_eq, Complex.ofReal_one, smul_eq_mul, mul_one, one_mul, Function.comp_def] using H
    · exact (hf.continuous.comp (hC2 a)).intervalIntegrable _ _
  rw [hGraph,hVertical,hHorizontal lo (Or.inl rfl),hHorizontal hi (Or.inr rfl)]
  abel

theorem VerticalGraph.tendsto_entire_integral_sub_zero (γ : VerticalGraph) {B : ℝ}
    (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c e : ℝ)
    {g : ℝ → ℝ} (hNeg : Tendsto g atBot (𝓝 0)) (hPos : Tendsto g atTop (𝓝 0))
    (hBound : ∀ u ∈ Icc (-(max B |c|)) (max B |c|), ∀ a : ℝ,
      ‖f (verticalLinePoint u a)‖ ≤ g a) :
    Tendsto (fun n : ℕ =>
      (∫ a in e-(n:ℝ)..e+(n:ℝ), γ.velocity a*f (γ.path a))-
        I*(∫ a in e-(n:ℝ)..e+(n:ℝ), f (verticalLinePoint c a))) atTop (𝓝 0) := by
  have hCap (a : ℝ) : ‖∫ u in (γ.path a).re..c, f (verticalLinePoint u a)‖ ≤
      (B+|c|)*g a := γ.norm_horizontal_cap_le hB c a (fun u hu => hBound u hu a)
  have hLo : Tendsto (fun n : ℕ => e-(n:ℝ)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (e-b)] with n hn
    linarith only [hn]
  have hHi : Tendsto (fun n : ℕ => e+(n:ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b-e)] with n hn
    linarith only [hn]
  have H (q : ℕ → ℝ) (hq : Tendsto (fun n => g (q n)) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ u in (γ.path (q n)).re..c, f (verticalLinePoint u (q n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hCap (q n)) (by simpa only [mul_zero] using hq.const_mul (B+|c|))
  have h := (H _ (hNeg.comp hLo)).sub (H _ (hPos.comp hHi))
  simpa only [sub_self] using h.congr (fun n =>
    (γ.integral_entire_sub_eq_caps hf (by linarith only [Nat.cast_nonneg (α := ℝ) n]) c).symm)

end

end AggarwalHuang

import AggarwalHuang.DysonMorseCycleAnnulusIntegral

/-! # Source geometry bounds the true local four-pole scale from both sides -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem continuousOn_dysonMorseRay_comp {α : Type*} [TopologicalSpace α]
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v ρ : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400)
    (L : α → ℝ) (hL : Continuous L) {S : Set α} (hLS : ∀ p ∈ S,|L p| ≤ ρ) :
    ContinuousOn (fun p => dysonMorseRay G d (L p)) S := by
  intro p hp
  obtain ⟨V,hV,-⟩ := dysonMorseRay_derivative_bound x ht hv hMass G hG hSrc hTarget hd hρ (hLS p hp)
  exact (hV.continuousAt.comp (f := L) hL.continuousAt).continuousWithinAt

theorem norm_dysonMorseRay_sub_center_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ) :
    ‖dysonMorseRay G d p-((u:ℂ)+(v:ℂ)*I)‖ ≤ (16/7:ℝ)*ρ := by
  obtain ⟨-,hw,hW⟩ := dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp
  have hs : ((u:ℂ)+(v:ℂ)*I) ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) := by
    rw [Metric.mem_ball,dist_self];positivity
  have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hw).2
  rw [(dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1,sub_zero,hW,
    norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  have hBound := mul_le_mul hp hd (norm_nonneg d) ((abs_nonneg p).trans hp)
  nlinarith only [h,hBound]

theorem norm_sub_le_three_centers (w z a b : ℂ) :
    ‖w-z‖ ≤ ‖w-a‖+‖a-b‖+‖z-b‖ := by
  have h := (norm_sub_le_norm_sub_add_norm_sub w a z).trans
    (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub a b z) ‖w-a‖)
  rw [norm_sub_rev b z] at h
  linarith only [h]

section
variable {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
include ht hv₁ hv₂ hMass₁ hMass₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂

theorem continuousOn_dysonMorseFourPoleScale :
    ContinuousOn (dysonMorseFourPoleScale G₁ G₂ d e) (fourPoleRealBox ρ) := by
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW₁ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁
    (fun p : FourPoleBoxPoint => p.1.1) continuous_fst.fst (fun _ hp => abs_le.mpr hp.1.1)
  have hW₂ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂
    (fun p : FourPoleBoxPoint => p.2.1) continuous_snd.fst (fun _ hp => abs_le.mpr hp.2.1)
  have hZ₁ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂
    (fun p : FourPoleBoxPoint => p.1.2) continuous_fst.snd (fun _ hp => abs_le.mpr hp.1.2)
  have hZ₂ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁
    (fun p : FourPoleBoxPoint => p.2.2) continuous_snd.snd (fun _ hp => abs_le.mpr hp.2.2)
  intro p hp
  exact (((hW₁ p hp).sub (hZ₁ p hp)).norm.max (((hW₁ p hp).sub (hZ₂ p hp)).norm)).max
    ((((hW₂ p hp).sub (hZ₁ p hp)).norm).max (((hW₂ p hp).sub (hZ₂ p hp)).norm))

theorem dysonMorse_fourPole_scale_upper
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (p : FourPoleBoxPoint) (hp : p ∈ fourPoleRealBox ρ) :
    dysonMorseFourPoleScale G₁ G₂ d e p ≤ 6*ρ := by
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hCenters
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW₁ := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp.1.1)
  have hW₂ := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ (abs_le.mpr hp.2.1)
  have hZ₁ := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.1.2)
  have hZ₂ := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.2)
  have hC : ‖s₁-s₂‖ ≤ ρ := by rw [norm_sub_rev];exact hCenters
  change max (max _ _) (max _ _) ≤ 6*ρ
  apply max_le <;> apply max_le
  · have h := norm_sub_le_three_centers (dysonMorseRay G₁ d p.1.1) (dysonMorseRay G₂ (I*e) p.1.2) s₁ s₂
    dsimp only [s₁,s₂,stieltjesSpectralPoint] at h hC hCenters
    nlinarith only [h,hW₁,hZ₁,hC,hρ0]
  · have h := norm_sub_le_three_centers (dysonMorseRay G₁ d p.1.1) (dysonMorseRay G₁ (I*d) p.2.2) s₁ s₁
    rw [sub_self,norm_zero] at h
    dsimp only [s₁,s₂,stieltjesSpectralPoint] at h hC hCenters
    nlinarith only [h,hW₁,hZ₂,hρ0]
  · have h := norm_sub_le_three_centers (dysonMorseRay G₂ e p.2.1) (dysonMorseRay G₂ (I*e) p.1.2) s₂ s₂
    rw [sub_self,norm_zero] at h
    dsimp only [s₁,s₂,stieltjesSpectralPoint] at h hC hCenters
    nlinarith only [h,hW₂,hZ₁,hρ0]
  · have h := norm_sub_le_three_centers (dysonMorseRay G₂ e p.2.1) (dysonMorseRay G₁ (I*d) p.2.2) s₂ s₁
    dsimp only [s₁,s₂,stieltjesSpectralPoint] at h hC hCenters
    nlinarith only [h,hW₂,hZ₂,hCenters,hρ0]

include hNear in
theorem dysonMorse_fourPole_scale_lower {a b : ℝ}
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (p : FourPoleBoxPoint) (hp : p ∈ fourPoleRealBox ρ) :
    |a-b|/14 ≤ dysonMorseFourPoleScale G₁ G₂ d e p := by
  obtain ⟨-,-,hW,-⟩ := dysonMorseRay_perpendicular_points_control x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
    (by rw [hd];norm_num) (by rw [hd];norm_num) hρ₁ (abs_le.mpr hp.1.1) (abs_le.mpr hp.2.2)
  obtain ⟨-,-,-,hZ⟩ := dysonMorseRay_perpendicular_points_control x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
    (norm_direction_lower_of_near_unit hd hNear) he hρ₂ (abs_le.mpr hp.2.1) (abs_le.mpr hp.1.2)
  exact dyson_mass_saddle_fourCyclePoleScale_lower x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    _ _ _ _ hW hZ

end
end
end AggarwalHuang

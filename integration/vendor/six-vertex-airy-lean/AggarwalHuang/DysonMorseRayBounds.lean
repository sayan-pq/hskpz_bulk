import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.DysonMorseCycleBoxControl

/-! # Uniform bounds for actual inverse Morse rays in physical coordinates -/

namespace AggarwalHuang
open Complex Set
noncomputable section

def dysonMorseRay (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ) (p : ℝ) : ℂ :=
  G.symm ((p:ℂ)*d)

theorem dysonMorseRay_point_data {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p : ℝ} (hv : 0 < v)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ) :
    (p:ℂ)*d ∈ G.target ∧
      dysonMorseRay G d p ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) ∧
      dysonSaddleMorseCoordinate x t u v (dysonMorseRay G d p)=(p:ℂ)*d := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg p).trans hp
  have hζ : (p:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul hp hd (norm_nonneg d) hρ0
    linarith only [h,hρ,hv])
  refine ⟨hζ,?_,?_⟩
  · rw [←hSrc]
    exact G.map_target hζ
  · rw [←hG]
    exact G.right_inv hζ

theorem dysonMorseRay_derivative_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ) :
    ∃ V : ℂ,HasDerivAt (dysonMorseRay G d) V p ∧ ‖V‖ ≤ 3 := by
  have hζ := (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp).1
  obtain ⟨hInv,hInvBound⟩ := dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hζ
  have hDζ : HasDerivAt (fun r : ℝ => (r:ℂ)*d) d p := by
    simpa only [id_eq,Complex.ofReal_one,one_mul] using (hasDerivAt_id p).ofReal_comp.mul_const d
  refine ⟨d*(deriv (dysonSaddleMorseCoordinate x t u v) (G.symm ((p:ℂ)*d)))⁻¹,?_,?_⟩
  · unfold dysonMorseRay
    simpa only [smul_eq_mul,Function.comp_def] using hInv.scomp p hDζ
  · rw [norm_mul]
    have h := mul_le_mul hd hInvBound (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 8/7)
    linarith only [h]

theorem dysonMorseRay_perpendicular_pole_majorant {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hdL : (6/7:ℝ) ≤ ‖d‖) (hdU : ‖d‖ ≤ (8/7:ℝ))
    (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ) (hq : |q| ≤ ρ) :
    Real.sqrt (p^2+q^2) ≤ 2*‖dysonMorseRay G d p-dysonMorseRay G (I*d) q‖ := by
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  obtain ⟨-,hw,hW⟩ := dysonMorseRay_point_data x hv G hG hSrc hTarget hdU hρ hp
  obtain ⟨-,hz,hZ⟩ := dysonMorseRay_point_data x hv G hG hSrc hTarget hId hρ hq
  exact dysonMorse_perpendicular_pole_majorant x ht hv hMass hdL hw hz hW hZ

theorem dysonMorseRay_perpendicular_points_control {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hdL : (6/7:ℝ) ≤ ‖d‖) (hdU : ‖d‖ ≤ (8/7:ℝ))
    (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ) (hq : |q| ≤ ρ) :
    let w := dysonMorseRay G d p
    let z := dysonMorseRay G (I*d) q
    |p| ≤ 2*‖w-z‖ ∧ |q| ≤ 2*‖w-z‖ ∧
      ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ 3*‖w-z‖ ∧
      ‖z-((u:ℂ)+(v:ℂ)*I)‖ ≤ 3*‖w-z‖ := by
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  obtain ⟨-,hw,hW⟩ := dysonMorseRay_point_data x hv G hG hSrc hTarget hdU hρ hp
  obtain ⟨-,hz,hZ⟩ := dysonMorseRay_point_data x hv G hG hSrc hTarget hId hρ hq
  exact dysonMorse_perpendicular_points_control_of_norm_lower x ht hv hMass hdL hw hz hW hZ

end
end AggarwalHuang

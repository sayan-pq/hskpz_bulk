import AggarwalHuang.DysonSemicircleConvolution
import AggarwalHuang.SmallSupportDysonDensity
import AggarwalHuang.SmallSupportDysonHeightGraph

/-!
# Small-support Dyson quantiles use the actual empirical free convolution
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

private theorem semicircleConvolutionDensity_congr_variance
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (h : τ = σ) :
    semicircleConvolutionDensity μ hμ hτ = semicircleConvolutionDensity μ hμ hσ := by
  subst σ
  rfl

theorem exists_smallSupport_semicircleConvolutionDensity {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let ρ := semicircleConvolutionDensity μ (dysonEmpiricalLaw_ne_zero x) zero_lt_one
    ∃ L E : ℝ, L < E ∧
      (∀ y ≥ E, ρ y = 0) ∧
      (∀ y ∈ Icc L E, 1/(Real.sqrt 30*Real.pi)*Real.sqrt (E-y) ≤ ρ y ∧
        ρ y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y)) ∧
      1/2 < ∫ y in L..E, ρ y := by
  intro μ ρ
  obtain ⟨a,b,v,ha,hb,hInside,_,hBM,hV,_,hZero,hMid⟩ := exists_smallSupport_dysonHeightGraph x hx
  let t := (criticalCount m)⁻¹
  let l : ℝ := -(3/4:ℝ)
  let ξ (u : ℝ) := dysonGraphEdge t x u (v u)
  let L := ξ l
  let E := ξ b
  have ht : 0 < t := inv_pos.mpr (criticalCount_pos m)
  have htC : t*criticalCount m = 1 := inv_mul_cancel₀ (criticalCount_pos m).ne'
  have hDens : semicircleConvolutionDensity μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) = ρ :=
    semicircleConvolutionDensity_congr_variance μ (dysonEmpiricalLaw_ne_zero x) _ _ htC
  have hbMass : dysonHeightMass x b 0 = t⁻¹ := by
    simp only [t,dysonHeightMass,dysonDistanceSq,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,inv_inv]
    exact hBM
  have hbM : dysonHeightMass x b 0 = criticalCount m := hbMass.trans (inv_inv _)
  obtain ⟨f,hf,hfEq,hfBounds,hfMass⟩ := exists_smallSupport_dysonDensity_of_heightGraph hx
    ha.2 hb hV hZero hMid hbM
  have hlb : l < b := by dsimp [l]; linarith only [hb.1]
  have hG (u : ℝ) (hu : u ∈ Icc l b) :
      0 ≤ v u ∧ (∀ i, 0 < dysonDistanceSq (u-x i) (v u)) ∧ dysonHeightMass x u (v u) = t⁻¹ := by
    rcases hu.2.eq_or_lt with he | hlt
    · subst u
      rw [hZero]
      exact ⟨le_rfl,fun i => by unfold dysonDistanceSq; exact
        add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr (hInside i).2)) (sq_nonneg _),hbMass⟩
    · have hau : a < u := by
        have h := hu.1
        dsimp only [l] at h
        linarith only [ha.2,h]
      obtain ⟨hPos,hMass⟩ := hMid u ⟨hau,hlt⟩
      refine ⟨hPos.le,?_,hMass.trans (inv_inv _).symm⟩
      intro i
      unfold dysonDistanceSq
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hPos)
  have hCoord : EqOn ξ (stieltjesBoundaryCoordinate μ 1) (Icc l b) := by
    intro u hu
    obtain ⟨hN,hD,hM⟩ := hG u hu
    have h := dysonGraphEdge_eq_stieltjesBoundaryCoordinate x hN hD hM
    rw [htC] at h
    exact h.symm
  have hρ : EqOn (fun u => ρ (ξ u)) (fun u => v u/Real.pi) (Icc l b) := by
    intro u hu
    obtain ⟨hN,hD,hM⟩ := hG u hu
    have h := semicircleConvolutionDensity_at_dysonGraphEdge x ht hN hD hM
    change semicircleConvolutionDensity μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (ξ u) = v u/(t*criticalCount m*Real.pi) at h
    rw [hDens,htC,one_mul] at h
    exact h
  have hLE : L < E := by
    change ξ l < ξ b
    rw [hCoord (show l ∈ Icc l b from ⟨le_rfl,hlb.le⟩),
      hCoord (show b ∈ Icc l b from ⟨hlb.le,le_rfl⟩)]
    exact strictMono_stieltjesBoundaryCoordinate μ (dysonEmpiricalLaw_ne_zero x) zero_lt_one hlb
  have hξ : ContinuousOn ξ (Icc l b) :=
    (continuous_stieltjesBoundaryCoordinate μ (dysonEmpiricalLaw_ne_zero x) zero_lt_one).continuousOn.congr hCoord
  have hfρ : EqOn ρ f (Icc L E) := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc hlb.le hξ hy
    exact (hρ hu).trans (hfEq u hu).symm
  refine ⟨L,E,hLE,?_,fun y hy => ?_,?_⟩
  · intro y hy
    have h := semicircleConvolutionDensity_eq_zero_above_dysonEdge x ht (fun i => (hInside i).2)
      hbMass (by simpa only [E,ξ,hZero] using hy)
    change semicircleConvolutionDensity μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) y = 0 at h
    rwa [hDens] at h
  · rw [hfρ hy]
    exact hfBounds y hy
  · rw [intervalIntegral.integral_congr (fun y hy => hfρ (by rwa [uIcc_of_le hLE.le] at hy))]
    exact hfMass

end

end AggarwalHuang

module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopDensity

/-! # Conditional resampling of the top log-gamma line -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem halfSpaceTopSoftDensity_pos (T : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : 0 < halfSpaceTopSoftDensity T θ x := by
  unfold halfSpaceTopSoftDensity
  rw [zigzagLogGammaEdgeProduct_eq_exp hθ]
  have hΓ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem halfSpaceTopSoftDensity_ne_top (T : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) : halfSpaceTopSoftDensity T θ x ≠ ∞ := by
  unfold halfSpaceTopSoftDensity
  rw [zigzagLogGammaEdgeProduct_eq_exp hθ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- After all lower curves, both endpoints and any further top sites are
fixed, the conditional law of the remaining top sites is the normalized
alternating log-gamma bridge with the soft second-line interaction. -/
theorem exists_halfSpaceGibbsArray_topResampling (T : ℕ) (hT : 0 < T) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (P : GRSKTrapezoidLowerIndex (T:ℤ) 0 → Prop) [DecidablePred P]
    (hExterior : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 ∨ z.val.1 = 0 ∨ z.val.1 = 2*T →
      P (halfSpaceZigzagEquiv T z)) :
    let I := GRSKTrapezoidLowerIndex (T:ℤ) 0
    let E := {i : I // P i} → ℝ
    let V := {i : I // ¬ P i} → ℝ
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) P
    let f := halfSpaceTopSoftDensity T θ ∘ e.symm
    let ρ := (environmentLaw θ).map (e ∘ halfSpaceGibbsArray T θ α)
    ∃ κ : Kernel E V, IsMarkovKernel κ ∧ ρ = ρ.fst.compProd κ ∧
      ∀ᵐ x ∂ρ.fst, κ x = (volume : Measure V).withDensity
        (fun y ↦ (anchorFiberMass (volume : Measure V) f x)⁻¹*f (x,y)) := by
  intro I E V e f ρ
  let F := grskTrapezoidLogOutputDensity (T := (T:ℤ)) (m := 0) le_rfl (Int.natCast_nonneg T) θ α ∘ e.symm
  obtain ⟨κ,hκ,hρ,hLaw⟩ := exists_halfSpaceGibbsArray_blockKernel T hθ hα P
  refine ⟨κ,hκ,hρ,?_⟩
  filter_upwards [hLaw] with x hx
  let C := F (x,(0:V))/f (x,(0:V))
  have hCPos : 0 < C := ENNReal.div_pos (grskTriangleLogDensity_pos T hθ hα _).ne'
    (halfSpaceTopSoftDensity_ne_top T hθ _)
  have hCTop : C ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (halfSpaceTopSoftDensity_pos T hθ _).ne'
  have hFactor (y : V) : F (x,y) = C*f (x,y) := by
    have hEq (z : I) (hz : P z) : e.symm (x,y) z = e.symm (x,0) z := by
      change (Equiv.piEquivPiSubtypeProd P (fun _ : I ↦ ℝ)).symm (x,y) z =
        (Equiv.piEquivPiSubtypeProd P (fun _ : I ↦ ℝ)).symm (x,0) z
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left hz]
    have hTop (d : ℕ) (hd : d ≤ 2*T) (hEnd : d = 0 ∨ d = 2*T) :
        triangularLogLineValue T (e.symm (x,y)) d 0 = triangularLogLineValue T (e.symm (x,0)) d 0 := by
      have hm : d+2*0 ≤ 2*T := by simpa using hd
      unfold triangularLogLineValue
      rw [dite_eq_left hm,dite_eq_left hm]
      exact hEq _ (hExterior ⟨(d,0),hm⟩ (Or.inr hEnd))
    exact grskTriangleLogDensity_factor_top hT hθ hα _ _
      (fun z hz ↦ hEq _ (hExterior z (Or.inl hz)))
      (hTop 0 (Nat.zero_le _) (Or.inl rfl)) (hTop (2*T) le_rfl (Or.inr rfl))
  let ν := (volume : Measure V)
  have hMass : anchorFiberMass ν F x = C*anchorFiberMass ν f x := by
    unfold anchorFiberMass
    simp only [hFactor]
    exact lintegral_const_mul' C (fun y ↦ f (x,y)) hCTop
  change κ x = ν.withDensity (fun y ↦ (anchorFiberMass ν f x)⁻¹*f (x,y))
  change κ x = ν.withDensity (fun y ↦ (anchorFiberMass ν F x)⁻¹*F (x,y)) at hx
  rw [hx,hMass]
  congr 1
  funext y
  rw [hFactor,ENNReal.mul_inv (Or.inl hCPos.ne') (Or.inl hCTop)]
  calc
    C⁻¹ * (anchorFiberMass ν f x)⁻¹ * (C*f (x,y)) =
        (C * C⁻¹)*((anchorFiberMass ν f x)⁻¹ * f (x,y)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hCPos.ne' hCTop,one_mul]

end HalfSpaceKPZ.Polymer

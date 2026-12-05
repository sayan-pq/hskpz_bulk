module

public import HalfSpaceKPZ.Polymer.BrownianBridgeOrderedEndpointSoft

/-! # Exact scalar soft two-wall survival comparison -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem exponential_twoWall_cost_sort {σ κ : ℝ} (hσ : 0 ≤ σ) (hκ : 0 ≤ κ)
    (c : ℝ≥0) {u₀ u l : ℝ} (hu : u₀ ≤ u) (x y : ℝ) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    H (σ*min x y-u₀) + (H (σ*max x y-u) + H (l-σ*max x y)) ≤
      H (σ*x-u₀) + (H (σ*y-u) + H (l-σ*y)) := by
  intro H
  rcases le_total x y with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    let w := κ*(c:ℝ)^2
    let D := exp (-(c:ℝ)*u₀) - exp (-(c:ℝ)*u)
    let L := exp ((c:ℝ)*l)
    have hw : 0 ≤ w := mul_nonneg hκ (sq_nonneg _)
    have hD : 0 ≤ D := sub_nonneg.mpr (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr c.property)))
    have hMono : Monotone (fun z : ℝ ↦ w*(D*exp ((c:ℝ)*(σ*z))-L*exp (-(c:ℝ)*(σ*z)))) := by
      intro x y hxy
      have hxy' := mul_le_mul_of_nonneg_left hxy hσ
      apply mul_le_mul_of_nonneg_left _ hw
      exact sub_le_sub
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy' c.property)) hD)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy' (neg_nonpos.mpr c.property)))
          (exp_nonneg _))
    have hUpper (u z : ℝ) : H (σ*z-u) = w*(exp ((c:ℝ)*(σ*z))*exp (-(c:ℝ)*u)) := by
      change κ*((c:ℝ)^2*exp ((c:ℝ)*(σ*z-u))) = _
      rw [show (c:ℝ)*(σ*z-u) = (c:ℝ)*(σ*z)+(-(c:ℝ)*u) by ring,exp_add]
      unfold w
      ring
    have hLower (z : ℝ) : H (l-σ*z) = w*(L*exp (-(c:ℝ)*(σ*z))) := by
      change κ*((c:ℝ)^2*exp ((c:ℝ)*(l-σ*z))) = _
      rw [show (c:ℝ)*(l-σ*z) = (c:ℝ)*l+(-(c:ℝ)*(σ*z)) by ring,exp_add]
      unfold w L
      ring
    have hDForm (z : ℝ) : w*(D*exp ((c:ℝ)*(σ*z))-L*exp (-(c:ℝ)*(σ*z))) =
        H (σ*z-u₀)-(H (σ*z-u)+H (l-σ*z)) := by
      rw [hUpper,hUpper,hLower]
      unfold D
      ring
    have hI := hMono h
    simp_rw [hDForm] at hI
    linarith only [hI]

private theorem bridgeCostWeight_upper_eq {T : ℝ≥0} (H : C(ℝ,ℝ)) (σ : ℝ) (u f : C(ℝ≥0,ℝ)) :
    bridgeCostWeight T (⟨fun z ↦ H (σ*z.2-u z.1),by fun_prop⟩ : C(ℝ≥0 × ℝ,ℝ)) f =
      bridgeSoftWeight T H (σ • f) u := rfl

private theorem bridgeCostWeight_twoWall_eq {T : ℝ≥0} (H : C(ℝ,ℝ)) (σ : ℝ) (u l f : C(ℝ≥0,ℝ)) :
    bridgeCostWeight T (⟨fun z ↦ H (σ*z.2-u z.1) + H (l z.1-σ*z.2),by fun_prop⟩ : C(ℝ≥0 × ℝ,ℝ)) f =
      bridgeSoftWeight T H (σ • f) u * bridgeSoftWeight T H l (σ • f) := by
  let F (t : ℝ) := H (σ*f t.toNNReal-u t.toNNReal)
  let G (t : ℝ) := H (l t.toNNReal-σ*f t.toNNReal)
  have cF : Continuous F := by unfold F; fun_prop
  have cG : Continuous G := by unfold G; fun_prop
  change exp (-(∫ t in Icc (0:ℝ) (T:ℝ), F t+G t)) =
    exp (-(∫ t in Icc (0:ℝ) (T:ℝ), F t))*exp (-(∫ t in Icc (0:ℝ) (T:ℝ), G t))
  rw [integral_add cF.integrableOn_Icc cG.integrableOn_Icc,neg_add,exp_add]

/-- Raising the endpoints and upper wall and adding any lower wall increases
the probability of staying above a constant under scalar soft Gibbs
resampling. The exact two normalizing constants are retained. -/
theorem integral_scalarSoftTwoWall_survival_ge_oneUpperWall
    {T : ℝ≥0} (hT : 0 < T) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ) (c : ℝ≥0)
    {a A b B : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (u₀ u l : C(ℝ≥0,ℝ)) (hu : ∀ t, u₀ t ≤ u t) (K : ℝ) :
    let H := scaledPrefactorExponentialBridgeHamiltonian κ c
    let F₀ := scaledBrownianBridgePath σ T a b
    let F₁ := scaledBrownianBridgePath σ T A B
    let W₀ (p : C(ℝ≥0,ℝ)) := bridgeSoftWeight T H (F₀ p) u₀
    let W₁ (p : C(ℝ≥0,ℝ)) := bridgeSoftWeight T H (F₁ p) u * bridgeSoftWeight T H l (F₁ p)
    let S₀ := F₀ ⁻¹' bridgeAboveConstant T K
    let S₁ := F₁ ⁻¹' bridgeAboveConstant T K
    (∫ p in S₀, W₀ p ∂brownianPathLaw)*(∫ p, W₁ p ∂brownianPathLaw) ≤
      (∫ p, W₀ p ∂brownianPathLaw)*(∫ p in S₁, W₁ p ∂brownianPathLaw) := by
  intro H F₀ F₁ W₀ W₁ S₀ S₁
  let C₀ : C(ℝ≥0 × ℝ,ℝ) := ⟨fun z ↦ H (σ*z.2-u₀ z.1),by fun_prop⟩
  let C₁ : C(ℝ≥0 × ℝ,ℝ) := ⟨fun z ↦ H (σ*z.2-u z.1)+H (l z.1-σ*z.2),by fun_prop⟩
  have hH (z : ℝ) : 0 ≤ H z := scaledPrefactorExponentialBridgeHamiltonian_nonneg hκ _ _
  have hC₀ (z : ℝ≥0 × ℝ) : 0 ≤ C₀ z := hH _
  have hC₁ (z : ℝ≥0 × ℝ) : 0 ≤ C₁ z := add_nonneg (hH _) (hH _)
  have hC (t : ℝ≥0) (x y : ℝ) : C₀ (t,min x y)+C₁ (t,max x y) ≤ C₀ (t,x)+C₁ (t,y) :=
    exponential_twoWall_cost_sort hσ.le hκ c (hu t) x y
  have h := integral_orderedEndpoints_bridgeCostWeight_survival_compare hT
    (div_le_div_of_nonneg_right ha hσ.le) (div_le_div_of_nonneg_right hb hσ.le)
    C₀ C₁ hC₀ hC₁ hC (K/σ)
  have hS (x y : ℝ) : (brownianBridgePath T (x/σ) (y/σ)) ⁻¹' bridgeAboveConstant T (K/σ) =
        (scaledBrownianBridgePath σ T x y) ⁻¹' bridgeAboveConstant T K := by
    ext p
    change (∀ t ≤ T, K/σ ≤ brownianBridgePath T (x/σ) (y/σ) p t) ↔
      ∀ t ≤ T, K ≤ σ*brownianBridgePath T (x/σ) (y/σ) p t
    simp only [div_le_iff₀ hσ,mul_comm σ]
  change (∫ p in (brownianBridgePath T (a/σ) (b/σ)) ⁻¹' bridgeAboveConstant T (K/σ),
      bridgeCostWeight T C₀ (brownianBridgePath T (a/σ) (b/σ) p) ∂brownianPathLaw)*
      (∫ p, bridgeCostWeight T C₁ (brownianBridgePath T (A/σ) (B/σ) p) ∂brownianPathLaw) ≤
    (∫ p, bridgeCostWeight T C₀ (brownianBridgePath T (a/σ) (b/σ) p) ∂brownianPathLaw)*
      (∫ p in (brownianBridgePath T (A/σ) (B/σ)) ⁻¹' bridgeAboveConstant T (K/σ),
      bridgeCostWeight T C₁ (brownianBridgePath T (A/σ) (B/σ) p) ∂brownianPathLaw) at h
  rw [hS,hS] at h
  have hW₀ (p : C(ℝ≥0,ℝ)) : bridgeCostWeight T C₀ (brownianBridgePath T (a/σ) (b/σ) p) = W₀ p :=
    bridgeCostWeight_upper_eq H σ u₀ _
  have hW₁ (p : C(ℝ≥0,ℝ)) : bridgeCostWeight T C₁ (brownianBridgePath T (A/σ) (B/σ) p) = W₁ p :=
    bridgeCostWeight_twoWall_eq H σ u l _
  simpa only [hW₀,hW₁] using h

end HalfSpaceKPZ.Polymer

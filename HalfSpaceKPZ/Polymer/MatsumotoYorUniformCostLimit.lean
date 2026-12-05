module

public import HalfSpaceKPZ.Polymer.MatsumotoYorUniformGrid
public import HalfSpaceKPZ.Polymer.MatsumotoYorGridCostSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Limit of the Gaussian cost along uniform midpoint grids -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The terminal midpoint primitive converges to the continuous
exponential functional. -/
theorem tendsto_matsumotoYor_uniformMass_end (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0) :
    Tendsto (fun n ↦ matsumotoYorMidpointMass (fun _ ↦ matsumotoYorUniformMesh T n)
      (matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)) (n+1))
      atTop (𝓝 (matsumotoYorPrimitive p T)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η := ε/(2*((T:ℝ)+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (matsumotoYor_uniformMass_eventually_close T p h₀ hη)
  refine ⟨N,fun n hn ↦ ?_⟩
  have hA := hN n hn (n+1) le_rfl
  rw [matsumotoYorUniformGrid_end] at hA
  rw [Real.dist_eq]
  refine hA.trans_lt ?_
  unfold η
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*((T:ℝ)+1))).mpr
  nlinarith only [T.coe_nonneg,hε,mul_nonneg hε.le T.coe_nonneg]

/-- On any Brownian Hölder path in the uncrossed inverse domain, the
grid quadratic cost converges to the terminal expression. The statement
applies to either sign of the shift. -/
theorem tendsto_matsumotoYor_uniformGaussianCost {T : ℝ≥0} (hT : 0 < T)
    (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0) (c : ℝ)
    (hH : 0 < 1-c*matsumotoYorPrimitive p T) {K : ℝ} (hK : 0 ≤ K)
    (hHolder : ∀ s ≤ T, ∀ t ≤ T, |p s-p t| ≤ K*|(s:ℝ)-t|^(17/48:ℝ)) :
    Tendsto (fun n ↦ matsumotoYorMidpointGaussianCost (fun _ ↦ matsumotoYorUniformMesh T n)
      c (matsumotoYorUniformValues T n p)) atTop
      (𝓝 (c*exp (2*p T)/(1-c*matsumotoYorPrimitive p T)-c)) := by
  let δ := matsumotoYorUniformMesh T
  let r (n : ℕ) := δ n ^ (1/48:ℝ)
  let H := 1-c*matsumotoYorPrimitive p T
  let A (n i : ℕ) := matsumotoYorMidpointMass (fun _ ↦ δ n)
    (matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)) i
  let hD (n i : ℕ) := 1-c*A n i
  let h := min 1 (H/2)
  have hh : 0 < h := lt_min one_pos (half_pos hH)
  have hδ (n : ℕ) : 0 < δ n := div_pos hT (by positivity)
  have hr (n : ℕ) : 0 < r n := Real.rpow_pos_of_pos (hδ n) _
  have hr₄₈ (n : ℕ) : r n ^ 48 = δ n := by
    unfold r
    rw [←Real.rpow_mul_natCast (hδ n).le]
    norm_num
  have hr₁₇ (n : ℕ) : r n ^ 17 = δ n ^ (17/48:ℝ) := by
    unfold r
    rw [←Real.rpow_mul_natCast (hδ n).le]
    congr 1
    norm_num
  have cr : Tendsto r atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) (1/48:ℝ) (Or.inr (by norm_num))).tendsto.comp
      (tendsto_matsumotoYorUniformMesh T)
    simpa only [r,δ,Function.comp_def,Real.zero_rpow (by norm_num : (1/48:ℝ) ≠ 0)] using h
  have hTE (n : ℕ) : (n+1:ℕ) * r n ^ 48 = (T:ℝ) := by
    rw [hr₄₈]
    unfold δ matsumotoYorUniformMesh
    push_cast
    field_simp
  have cD : Tendsto (fun n ↦ hD n (n+1)) atTop (𝓝 H) :=
    (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_matsumotoYor_uniformMass_end T p h₀).const_mul c)
  have hhH : h < H := (min_le_right _ _).trans_lt (half_lt_self hH)
  have cPos : ∀ᶠ n in atTop, ∀ i ≤ n+1, h ≤ hD n i := by
    filter_upwards [cD.eventually_const_lt hhH] with n hn
    intro i hi
    by_cases hc : 0 ≤ c
    · have hA : A n i ≤ A n (n+1) := monotone_matsumotoYorMidpointMass (fun _ ↦ δ n)
        (matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)) (fun _ ↦ (hδ n).le) hi
      exact hn.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hA hc) 1)
    · have hA : 0 ≤ A n i := matsumotoYorMidpointMass_nonneg _ _ (fun _ ↦ (hδ n).le) i
      refine (min_le_left _ _).trans ?_
      unfold hD
      linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hA]
  obtain ⟨M,hM⟩ := (isCompact_Icc.image p.continuous).bddAbove
  have hBound (n i : ℕ) (hi : i ≤ n+1) : matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p) i ≤ M := by
    rw [matsumotoYorMidpointExtend_uniformValues h₀ T n hi]
    exact hM ⟨_,⟨zero_le,matsumotoYorUniformGrid_le T n i⟩,rfl⟩
  have hEdge (n i : ℕ) (hi : i < n+1) :
      |matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p) (i+1) -
        matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p) i| ≤ K*r n ^ 17 := by
    rw [matsumotoYorMidpointExtend_uniformValues h₀ T n hi,
      matsumotoYorMidpointExtend_uniformValues h₀ T n hi.le, hr₁₇]
    have h := hHolder _ (matsumotoYorUniformGrid_le T n (i+1)) _ (matsumotoYorUniformGrid_le T n i)
    rw [matsumotoYorUniformGrid_step T n hi,abs_of_pos (hδ n)] at h
    exact h
  let B := |c| * exp (2*M)/h
  let W := K+B
  let C := 4*B^3*W+2*B*W^3
  let G (n : ℕ) := matsumotoYorMidpointGaussianCost (fun _ ↦ δ n) c (matsumotoYorUniformValues T n p)
  let L (n : ℕ) := c*exp (2*p T)/(hD n (n+1))-c
  have cL : Tendsto L atTop (𝓝 (c*exp (2*p T)/H-c)) :=
    (tendsto_const_nhds.div cD hH.ne').sub_const c
  have hApprox : ∀ᶠ n in atTop, |G n-L n| ≤ C*(T:ℝ)*r n ^ 3 := by
    have cB : Tendsto (fun n ↦ B*r n^48) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (48:ℕ) ≠ 0),mul_zero] using (cr.pow 48).const_mul B
    have cW : Tendsto (fun n ↦ W*r n^17) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (17:ℕ) ≠ 0),mul_zero] using (cr.pow 17).const_mul W
    filter_upwards [cPos,cr.eventually_lt_const one_pos,cB.eventually_lt_const one_pos,
      cW.eventually_lt_const one_pos] with n hn hn₁ hnB hnW
    have hAbs := abs_matsumotoYorMidpointGaussianCost_sub_telescope_le
      (matsumotoYorUniformValues T n p) (c := c) (r := r n) (h := h) (K := K) (M := M)
      (hr n) hn₁.le hh hK (by simpa only [hr₄₈] using hn) (hBound n) (hEdge n) hnB.le hnW.le
    change |G n-L n| ≤ _
    simp only [hr₄₈,matsumotoYorMidpointExtend_uniformValues h₀ T n le_rfl,matsumotoYorUniformGrid_end] at hAbs
    change |G n-L n| ≤ C*(n+1:ℕ)*r n^51 at hAbs
    convert hAbs using 1
    linear_combination C * (r n)^3 * (hTE n).symm
  have cErr : Tendsto (fun n ↦ G n-L n) atTop (𝓝 0) := by
    have cDom : Tendsto (fun n ↦ C*(T:ℝ)*r n^3) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] using
        (cr.pow 3).const_mul (C*(T:ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using cDom.neg) cDom
      (hApprox.mono fun _ hn ↦ (abs_le.mp hn).1) (hApprox.mono fun _ hn ↦ (abs_le.mp hn).2)
  have cG := cErr.add cL
  have hGL (n : ℕ) : G n-L n+L n = G n := sub_add_cancel _ _
  simpa only [hGL,zero_add] using cG

end HalfSpaceKPZ.Polymer

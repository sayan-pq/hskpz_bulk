module

public import HalfSpaceKPZ.Polymer.ParallelVerticalContour
public import HalfSpaceKPZ.Polymer.FredholmProductSeries
public import HalfSpaceKPZ.Polymer.ACQCircleNodeResidues

/-! # Parallel Mellin contours with fixed offsets -/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The coupled integrand after introducing the fixed offsets
`sᵢ = wᵢ - vᵢ`. The sine factors depend only on these offsets. -/
@[expose] noncomputable def parallelMellinDetIntegrand {k : ℕ} (F : ℂ → ℂ) (s v : Fin k → ℂ) : ℂ :=
  (∏ i, F (v i+s i)/F (v i))*(Matrix.of fun i j ↦ (v i+s i-v j)⁻¹).det

private theorem finiteVerticalPoint_re {k : ℕ} (x y : Fin k → ℝ) (i : Fin k) :
    (finiteVerticalPoint x y i).re = x i := by
  simp [finiteVerticalPoint,Complex.add_re,Complex.mul_re]

private theorem mellinOffsetCauchy_ne_zero {k : ℕ} {a b δ : ℝ} (hδ : b-a < δ)
    (s z : Fin k → ℂ) (hs : ∀ i, (s i).re = δ) (hz : ∀ i, (z i).re ∈ Set.Icc a b) (i j : Fin k) :
    z i+s i-z j ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.add_re,hs,Complex.zero_re] at he
  linarith [(hz i).1,(hz j).2]

private theorem differentiableOn_parallelMellinDetIntegrand_coord {m : ℕ} {a b δ : ℝ}
    (hδ : b-a < δ) (hδ₀ : 0 ≤ δ) (F : ℂ → ℂ) (s : Fin (m+1) → ℂ)
    (hs : ∀ i, (s i).re = δ)
    (hF : ∀ z : ℂ, z.re ∈ Set.Icc a (b+δ) → DifferentiableAt ℂ F z ∧ F z ≠ 0)
    (i : Fin (m+1)) (x y : Fin m → ℝ) (hx : ∀ j, x j ∈ Set.Icc a b) :
    DifferentiableOn ℂ (fun z ↦ parallelMellinDetIntegrand F s (i.insertNth z (finiteVerticalPoint x y)))
      {z | a ≤ z.re ∧ z.re ≤ b} := by
  intro z hz
  let v (w : ℂ) := i.insertNth (α := fun _ ↦ ℂ) w (finiteVerticalPoint x y)
  have hVz (j : Fin (m+1)) : (v z j).re ∈ Set.Icc a b := by
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) j
    · simpa only [v,Fin.insertNth_apply_same] using (show z.re ∈ Set.Icc a b from ⟨hz.1,hz.2⟩)
    · simpa only [v,Fin.insertNth_apply_succAbove,finiteVerticalPoint_re] using hx j
  have hV (j : Fin (m+1)) : DifferentiableAt ℂ (fun w ↦ v w j) z := by
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) j
    · simp only [v,Fin.insertNth_apply_same]
      fun_prop
    · simp only [v,Fin.insertNth_apply_succAbove]
      fun_prop
  have hV₁ (j : Fin (m+1)) : (v z j).re ∈ Set.Icc a (b+δ) :=
    ⟨(hVz j).1,by linarith [(hVz j).2]⟩
  have hV₂ (j : Fin (m+1)) : (v z j+s j).re ∈ Set.Icc a (b+δ) := by
    rw [Complex.add_re,hs]
    exact ⟨by linarith [(hVz j).1],by linarith [(hVz j).2]⟩
  have hRatio (j : Fin (m+1)) : DifferentiableAt ℂ (fun w ↦ F (v w j+s j)/F (v w j)) z :=
    (((hF _ (hV₂ j)).1.comp z ((hV j).add_const _)).div ((hF _ (hV₁ j)).1.comp z (hV j))
      (hF _ (hV₁ j)).2)
  have hB (j k : Fin (m+1)) : DifferentiableAt ℂ (fun w ↦ (v w j+s j-v w k)⁻¹) z :=
    (((hV j).add_const _).sub (hV k)).inv (mellinOffsetCauchy_ne_zero hδ s (v z) hs hVz j k)
  have hDet : DifferentiableAt ℂ (fun w ↦ (Matrix.of fun j k ↦ (v w j+s j-v w k)⁻¹).det) z := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (DifferentiableAt.fun_finsetProd fun j _ ↦ hB (σ j) j).const_mul _
  exact ((DifferentiableAt.fun_finsetProd fun j _ ↦ hRatio j).mul hDet).differentiableWithinAt

private theorem continuous_parallelMellinDetIntegrand_vertical {k : ℕ} {a b δ : ℝ}
    (hδ : b-a < δ) (hδ₀ : 0 ≤ δ) (F : ℂ → ℂ) (s : Fin k → ℂ) (hs : ∀ i, (s i).re = δ)
    (hF : ∀ z : ℂ, z.re ∈ Set.Icc a (b+δ) → DifferentiableAt ℂ F z ∧ F z ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ j, x j ∈ Set.Icc a b) :
    Continuous (fun y : Fin k → ℝ ↦ parallelMellinDetIntegrand F s (finiteVerticalPoint x y)) := by
  let v := finiteVerticalPoint x
  have hV (j : Fin k) : Continuous (fun y ↦ v y j) := by
    unfold v finiteVerticalPoint
    fun_prop
  have hVz (y : Fin k → ℝ) (j : Fin k) : (v y j).re ∈ Set.Icc a b := by
    change (finiteVerticalPoint x y j).re ∈ Set.Icc a b
    rw [finiteVerticalPoint_re]
    exact hx j
  have hV₁ (y : Fin k → ℝ) (j : Fin k) : (v y j).re ∈ Set.Icc a (b+δ) :=
    ⟨(hVz y j).1,by linarith [(hVz y j).2]⟩
  have hV₂ (y : Fin k → ℝ) (j : Fin k) : (v y j+s j).re ∈ Set.Icc a (b+δ) := by
    rw [Complex.add_re,hs]
    exact ⟨by linarith [(hVz y j).1],by linarith [(hVz y j).2]⟩
  have hRatio (j : Fin k) : Continuous (fun y ↦ F (v y j+s j)/F (v y j)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((hF _ (hV₂ y j)).1.continuousAt.comp' (f := fun t ↦ v t j+s j)
      ((hV j).add_const _).continuousAt).div
      ((hF _ (hV₁ y j)).1.continuousAt.comp' (f := fun t ↦ v t j) (hV j).continuousAt) (hF _ (hV₁ y j)).2
  have hB (j k : Fin k) : Continuous (fun y ↦ (v y j+s j-v y k)⁻¹) :=
    (((hV j).add_const _).sub (hV k)).inv₀ fun y ↦ mellinOffsetCauchy_ne_zero hδ s (v y) hs (hVz y) j k
  have hDet : Continuous (fun y ↦ (Matrix.of fun j k ↦ (v y j+s j-v y k)⁻¹).det) := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact continuous_finsetSum _ fun σ _ ↦ (continuous_finsetProd _ fun j _ ↦ hB (σ j) j).const_mul _
  exact (continuous_finsetProd _ fun j _ ↦ hRatio j).mul hDet

/-- Fixing the offsets keeps the Cauchy denominators away from their
poles while every right-side variable moves through the strip. The
scalar envelope supplies the horizontal decay for the finite determinant. -/
theorem integral_parallelMellinDetIntegrand_shift {m : ℕ} {a b δ : ℝ}
    (hab : a ≤ b) (hδ : b-a < δ) (F : ℂ → ℂ) (s : Fin (m+1) → ℂ) (hs : ∀ i, (s i).re = δ)
    (hF : ∀ z : ℂ, z.re ∈ Set.Icc a (b+δ) → DifferentiableAt ℂ F z ∧ F z ≠ 0)
    {C : Fin (m+1) → ℝ} (hC : ∀ i, 0 ≤ C i) {g : ℝ → ℝ} (hg : Integrable g)
    (hg₀ : ∀ y, 0 ≤ g y)
    (hLo : Tendsto (fun n : ℕ ↦ g (-(n:ℝ))) atTop (𝓝 0))
    (hHi : Tendsto (fun n : ℕ ↦ g (n:ℝ)) atTop (𝓝 0))
    (hRatio : ∀ i x, x ∈ Set.Icc a b → ∀ y : ℝ,
      ‖F ((x:ℂ)+(y:ℂ)*Complex.I+s i)/F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C i*g y) :
    (∫ y : Fin (m+1) → ℝ, parallelMellinDetIntegrand F s (finiteVerticalPoint (fun _ ↦ b) y)) =
      ∫ y : Fin (m+1) → ℝ, parallelMellinDetIntegrand F s (finiteVerticalPoint (fun _ ↦ a) y) := by
  have hδ₀ : 0 ≤ δ := by linarith
  let B := (δ-(b-a))⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr (sub_nonneg.mpr hδ.le)
  have hD (x y : Fin (m+1) → ℝ) (hx : ∀ j, x j ∈ Set.Icc a b) (i j : Fin (m+1)) :
      ‖(finiteVerticalPoint x y i+s i-finiteVerticalPoint x y j)⁻¹‖ ≤ B := by
    have hn := Complex.abs_re_le_norm (finiteVerticalPoint x y i+s i-finiteVerticalPoint x y j)
    rw [Complex.sub_re,Complex.add_re,finiteVerticalPoint_re,finiteVerticalPoint_re,hs] at hn
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hδ) ((by linarith [(hx i).1,(hx j).2] : δ-(b-a) ≤ x i+δ-x j).trans
      ((le_abs_self _).trans hn))
  refine integral_finiteVerticalPoint_shift_box (parallelMellinDetIntegrand F s) hab
    (C := (∏ j, C j)*((m+1).factorial:ℝ)*B^(m+1)) hg hLo hHi ?_ ?_ ?_
  · intro x hx y
    unfold parallelMellinDetIntegrand
    rw [norm_mul,norm_prod]
    have hProd : (∏ j, ‖F (finiteVerticalPoint x y j+s j)/F (finiteVerticalPoint x y j)‖) ≤
        (∏ j, C j)*(∏ j, g (y j)) := by
      rw [← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hRatio j (x j) (hx j) (y j))
    have hDet := norm_det_le_factorial_mul_prod
      (Matrix.of fun i j ↦ (finiteVerticalPoint x y i+s i-finiteVerticalPoint x y j)⁻¹)
      (fun _ ↦ B) (fun i j ↦ hD x y hx i j)
    simp only [prod_const,card_univ,Fintype.card_fin] at hDet
    have hP₀ : 0 ≤ (∏ j, C j)*(∏ j, g (y j)) :=
      mul_nonneg (prod_nonneg fun j _ ↦ hC j) (prod_nonneg fun j _ ↦ hg₀ (y j))
    exact (mul_le_mul hProd hDet (norm_nonneg _) hP₀).trans_eq (by ring)
  · exact fun x hx ↦ (continuous_parallelMellinDetIntegrand_vertical hδ hδ₀ F s hs hF x hx).aestronglyMeasurable
  · exact fun i x y hx ↦ differentiableOn_parallelMellinDetIntegrand_coord hδ hδ₀ F s hs hF i x y hx

/-- The exact finite log-gamma Mellin factor is holomorphic and nonzero
between the row nodes and the first numerator Gamma poles. -/
theorem homogeneousMellin_holomorphic_ne_zero_on_positive_strip {d : ℕ} (γ r : ℝ) {z : ℂ}
    (hz : 0 < z.re) (hγ : z.re < γ) :
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    DifferentiableAt ℂ F z ∧ F z ≠ 0 := by
  intro F
  have h₁ : ∀ _ : Fin d, -(1:ℝ) < z.re := fun _ ↦ by linarith
  have h₂ : ∀ _ : Fin d, z ≠ ((0:ℝ):ℂ) := fun _ h ↦ by
    have he := congrArg Complex.re h
    rw [Complex.ofReal_re] at he
    linarith
  exact ⟨differentiableAt_logGammaMellinFactor_of_strip _ _ _ _ (fun _ ↦ hγ) (fun i ↦ by simpa using h₁ i),
    logGammaMellinFactor_ne_zero_of_strip _ _ _ _ (fun _ ↦ hγ) (fun i ↦ by simpa using h₁ i) h₂⟩

end HalfSpaceKPZ.Polymer

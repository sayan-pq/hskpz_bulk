import AggarwalHuang.DysonTwoSaddleResidueBound
import AggarwalHuang.DysonDeformedArcKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The actual Gaussian-polynomial residue in the two-observation kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- The actual off-diagonal kernel residue, including its exact kernel
prefactor and the saddle gauge, is bounded by inverse observation distance. -/
theorem norm_smallSupport_dysonTwoSaddle_kernelResidue_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hY : dysonGraphEdge t x u₁ v₁≠dysonGraphEdge t x u₂ v₂)
    (ha : a<u₂-1/16+v₂/2) (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hInside : ∀ i, x i∈Ioo a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    let R := Complex.exp (-finiteDysonPhase t y₁ x s₁+finiteDysonPhase t y₂ x s₂)*
      Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then (Fz w)⁻¹*Fy w else 0)
    ‖R‖≤2*t/|y₂-y₁| ∧ ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)*R‖≤1/|y₂-y₁| := by
  intro y₁ y₂ s₁ s₂ Fy Fz R
  have hab : a<u₂+v₂/2 := by linarith only [ha]
  have hNoL (i : Fin (m+1)) : (x i:ℂ)∉Γ.lower.path '' Icc a (u₂+v₂/2) :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hNoU (i : Fin (m+1)) : (x i:ℂ)∉Γ.upper.path '' Icc a (u₂+v₂/2) :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hEq {S : Set ℂ} (hNo : ∀ i, (x i:ℂ)∉S) (w : ℂ) (hw : w∈S) :
      (if dysonPairDescentReal u₁ v₁ w.im<w.re then (Fz w)⁻¹*Fy w else 0)=
      (if dysonPairDescentReal u₁ v₁ w.im<w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0) := by
    split_ifs
    · have hn (i : Fin (m+1)) : w≠(x i:ℂ) := fun he => hNo i (he ▸ hw)
      rw [Complex.exp_sub,exp_finiteDysonPhase_eq x t y₁ w hn,exp_finiteDysonPhase_eq x t y₂ w hn]
      unfold Fy Fz gaussianInverseHeatIntegrand
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · rfl
  have hInt := Γ.integral_congr hab.le (hEq hNoL) (hEq hNoU)
  have hB := norm_smallSupport_dysonTwoSaddle_phase_residue_le hx ht hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
    hMass₁ hMass₂ hY ha Γ hLeft hRight hConj
  dsimp only at hB
  have hR : ‖R‖≤2*t/|y₂-y₁| := by
    unfold R
    rw [hInt]
    exact hB
  refine ⟨hR,?_⟩
  have hNorm : ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)‖=(2*Real.pi*t)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_pos (by positivity : 0<2*Real.pi*t)]
  rw [norm_mul,hNorm]
  have hPi : Real.pi⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith only [Real.pi_gt_three])
  calc
    (2*Real.pi*t)⁻¹*‖R‖≤(2*Real.pi*t)⁻¹*(2*t/|y₂-y₁|) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = Real.pi⁻¹*(1/|y₂-y₁|) := by
      field_simp [Real.pi_ne_zero,ht.ne',abs_ne_zero.mpr (sub_ne_zero.mpr hY.symm)]
    _ ≤ 1*(1/|y₂-y₁|) := mul_le_mul_of_nonneg_right hPi (by positivity)
    _ = _ := one_mul _

end
end AggarwalHuang

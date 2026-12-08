import AggarwalHuang.DysonTwoSaddleResidueBound
import AggarwalHuang.DysonTiltedKernelResidue
import AggarwalHuang.DysonTwoSaddleGaussianFactor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The uniform two-saddle residue bound, including coincident observations
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

theorem norm_smallSupport_dysonTwoSaddle_phase_residue_uniform_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (ha : a<u₂-1/16+v₂/2) (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let V := (v₁+v₂)/2+(u₂-u₁)
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0)‖≤2*V := by
  intro y₁ y₂ V
  let U := (u₁+u₂)/2+(v₂-v₁)/4
  let β := (y₂-y₁)/t
  let κ := (y₁^2-y₂^2)/(2*t)
  let P (w : ℂ) := Complex.exp ((β:ℂ)*(w-(U:ℂ)))
  let A := Complex.exp ((β:ℂ)*(U:ℂ)+(κ:ℂ))
  let G := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  have hReal : |u₂-u₁|≤|v₁-v₂|/4 := by
    have h := smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs hx hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le
      (hMass₁.trans hMass₂.symm)
    linarith only [h]
  have hV : 0<V ∧ V<(1/16:ℝ) := by
    dsimp only [V]
    by_cases h12 : v₁≤v₂
    · rw [abs_of_nonpos (sub_nonpos.mpr h12)] at hReal
      constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']
    · rw [abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge h12).le)] at hReal
      constructor <;> linarith only [(abs_le.mp hReal).1,(abs_le.mp hReal).2,hv₁,hv₂,hv₁',hv₂']
  have hEnd : U+V/2=u₂+v₂/2 := by dsimp only [U,V]; ring
  have hStart : U-1/16+V/2=u₂-1/16+v₂/2 := by dsimp only [U,V]; ring
  have hGraph (b : ℝ) : dysonPairDescentReal U V b=dysonPairDescentReal u₁ v₁ b := by
    unfold dysonPairDescentReal
    dsimp only [U,V]
    ring
  have hB := @norm_dysonTiltedContour_crossing_exp_integral_le a U V β hV.1 hV.2
  rw [hEnd,hStart] at hB
  have hR := (hB ha Γ hLeft hRight hConj).1
  simp only [hGraph] at hR
  have hSign := smallSupport_dysonTwoSaddle_crossing_sign hx ht hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le hMass₁ hMass₂
  have hGauge : ‖G*A‖≤1 := by
    have h := norm_exp_twoSaddle_phase_gauge_le_one x ht hv₁ hv₂ hMass₁ hMass₂ (U:ℂ)
      (by simpa only [Complex.ofReal_re] using hSign)
    dsimp only at h
    have hPhase := finiteDysonPhase_sub_observations x ht.ne' y₁ y₂ (U:ℂ)
    change finiteDysonPhase t y₁ x (U:ℂ)-finiteDysonPhase t y₂ x (U:ℂ)=(β:ℂ)*(U:ℂ)+(κ:ℂ) at hPhase
    unfold G dysonTwoSaddleKernelGauge A
    rw [←Complex.exp_add]
    convert h using 1
    congr 2
    rw [hPhase]
    simp only [stieltjesSpectralPoint]
    ring
  have hPhase (w : ℂ) : Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w)=A*P w := by
    rw [finiteDysonPhase_sub_observations x ht.ne']
    unfold A P
    rw [←Complex.exp_add]
    congr 1
    dsimp only [β,κ]
    ring
  have hInt : Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then
      Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0)=
      A*Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then P w else 0) := by
    rw [←Γ.integral_const_mul]
    apply congrArg Γ.integral
    funext w
    split_ifs <;> simp only [hPhase,mul_zero]
  change ‖G*Γ.integral _‖≤_
  rw [hInt,←mul_assoc,norm_mul]
  exact (mul_le_mul hGauge hR (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)

theorem norm_smallSupport_dysonTwoSaddle_kernelResidue_uniform_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (ha : a<u₂-1/16+v₂/2) (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hInside : ∀ i, x i∈Ioo a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    let R := Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then Fy w/Fz w else 0)
    ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)*(dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*R)‖≤t⁻¹ := by
  intro y₁ y₂ Fy Fz R
  have hab : a<u₂+v₂/2 := by linarith only [ha]
  have hNoL (i : Fin (m+1)) : (x i:ℂ)∉Γ.lower.path '' Icc a (u₂+v₂/2) :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hNoU (i : Fin (m+1)) : (x i:ℂ)∉Γ.upper.path '' Icc a (u₂+v₂/2) :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hEq {S : Set ℂ} (hNo : ∀ i, (x i:ℂ)∉S) (w : ℂ) (hw : w∈S) :
      (if dysonPairDescentReal u₁ v₁ w.im<w.re then Fy w/Fz w else 0)=
      (if dysonPairDescentReal u₁ v₁ w.im<w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0) := by
    split_ifs
    · have hn (i : Fin (m+1)) : w≠(x i:ℂ) := fun he => hNo i (he ▸ hw)
      rw [Complex.exp_sub,exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₁ w hn,
        exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₂ w hn]
    · rfl
  have hInt := Γ.integral_congr hab.le (hEq hNoL) (hEq hNoU)
  have hB := norm_smallSupport_dysonTwoSaddle_phase_residue_uniform_le hx ht hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
    hMass₁ hMass₂ ha Γ hLeft hRight hConj
  dsimp only at hB
  have hDrop := smallSupport_dysonSaddle_real_sub_abs_le_height_sub_abs hx hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le
    (hMass₁.trans hMass₂.symm)
  have hAbs : |v₁-v₂|≤v₁+v₂ := by rw [abs_sub_le_iff]; constructor <;> linarith only [hv₁,hv₂]
  have hSmall : 2*((v₁+v₂)/2+(u₂-u₁))≤1 := by
    have hDU := le_abs_self (u₂-u₁)
    linarith only [hDrop,hAbs,hv₁',hv₂',hDU]
  have hR : ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*R‖≤1 := by
    unfold R
    rw [hInt]
    exact hB.trans hSmall
  have hNorm : ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)‖=(2*Real.pi*t)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_pos (by positivity : 0<2*Real.pi*t)]
  rw [norm_mul,hNorm]
  refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
  rw [mul_one]
  apply (inv_le_inv₀ (by positivity) ht).2
  nlinarith only [mul_pos ht (show 0<2*Real.pi-1 by nlinarith only [Real.pi_gt_three])]

end
end AggarwalHuang

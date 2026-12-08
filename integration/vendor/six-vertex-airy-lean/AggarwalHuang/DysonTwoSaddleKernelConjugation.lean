import AggarwalHuang.DysonTwoSaddleGraphKernelMeasure
import AggarwalHuang.DysonPairRightCountSymmetry

/-!
# Conjugation of the two-observation normalized kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval ComplexConjugate

noncomputable section

def dysonTwoSaddleKernelConjugationFactor {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ) (x : Fin n → ℝ) : ℂ :=
  let A := finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x ((u₁:ℂ)+(v₁:ℂ)*I)
  let B := finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x ((u₂:ℂ)+(v₂:ℂ)*I)
  Complex.exp (conj A-A+B-conj B)

theorem norm_dysonTwoSaddleKernelConjugationFactor {n : ℕ}
    (t u₁ v₁ u₂ v₂ : ℝ) (x : Fin n → ℝ) :
    ‖dysonTwoSaddleKernelConjugationFactor t u₁ v₁ u₂ v₂ x‖=1 := by
  unfold dysonTwoSaddleKernelConjugationFactor
  dsimp only
  rw [Complex.norm_exp]
  simp only [Complex.sub_re,Complex.add_re,Complex.conj_re,sub_self,zero_add,Real.exp_zero]

theorem smallSupport_twoSaddle_graphKernel_neg_eq_conj
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ t A : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hv₁' : v₁≤1/8)
    (hA : A∈Ioo (0:ℝ) (1/8)) (z : ℂ) (hZ : (1/2:ℝ)≤z.re) :
    dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x (-A) z=
      -dysonTwoSaddleKernelConjugationFactor t u₁ v₁ u₂ v₂ x*
        conj (dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x A (conj z)) := by
  let γ := dysonPairDescentGraph u₁ v₁
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
  let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
  let C := dysonTwoSaddleKernelConjugationFactor t u₁ v₁ u₂ v₂ x
  have hWSlit (i : Fin (m+1)) : γ.path A-(x i:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [dysonPairDescentGraph_path_positive ⟨hA.1.le,hA.2.le⟩]
    have hRe : (dysonPairSaddleRay 1 u₁ v₁ (A-v₁)-(x i:ℂ)).re=u₁+(A-v₁)/2-x i := by simp [dysonPairSaddleRay]
    rw [hRe]
    linarith only [hu₁,hA.1,hv₁',(abs_le.mp (hx i)).2]
  have hZSlit (i : Fin (m+1)) : z-(x i:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.sub_re,Complex.ofReal_re]
    linarith only [hZ,(abs_le.mp (hx i)).2]
  have hExp : Complex.exp ((finiteDysonPhase t y₁ x (conj (γ.path A))-finiteDysonPhase t y₁ x s₁)-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂))=
      C*conj (Complex.exp ((finiteDysonPhase t y₁ x (γ.path A)-finiteDysonPhase t y₁ x s₁)-
        (finiteDysonPhase t y₂ x (conj z)-finiteDysonPhase t y₂ x s₂))) := by
    rw [finiteDysonPhase_conj x t y₁ (γ.path A) hWSlit,
      finiteDysonPhase_conj x t y₂ z hZSlit,← Complex.exp_conj]
    simp only [map_sub,Complex.conj_conj]
    unfold C dysonTwoSaddleKernelConjugationFactor
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold dysonTwoSaddleGraphKernelIntegrand
  dsimp only
  rw [dysonPairDescentGraph_path_neg,dysonPairDescentGraph_velocity_neg_of_pos hA]
  change -conj (γ.velocity A)*Complex.exp ((finiteDysonPhase t y₁ x (conj (γ.path A))-
      finiteDysonPhase t y₁ x s₁)-(finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂))/
        (conj (γ.path A)-z)=_
  rw [hExp]
  simp only [map_div₀,map_mul,map_sub,Complex.conj_conj]
  ring

theorem smallSupport_twoSaddle_graphKernel_negative_local_eq_conj
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ t : ℝ} (hu₁ : (3/4:ℝ)≤u₁) (hv₁' : v₁≤1/8)
    (z : ℂ) (hZ : (1/2:ℝ)≤z.re) :
    dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioc (-1/8:ℝ) 0)) z=
      -dysonTwoSaddleKernelConjugationFactor t u₁ v₁ u₂ v₂ x*
        conj (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x
          (volume.restrict (Ioc 0 (1/8:ℝ))) (conj z)) := by
  let f (a : ℝ) := dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z
  let g (a : ℝ) := dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a (conj z)
  let C := dysonTwoSaddleKernelConjugationFactor t u₁ v₁ u₂ v₂ x
  have hK (A : ℝ) (hA : A∈Ioo (0:ℝ) (1/8)) : f (-A)= -C*conj (g A) :=
    smallSupport_twoSaddle_graphKernel_neg_eq_conj hx hu₁ hv₁' hA z hZ
  have hChange := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=(1/8:ℝ)) f
  norm_num only [neg_zero,neg_div] at hChange
  have hInt : (∫ A in (-1/8:ℝ)..0, f A)= -C*conj (∫ A in (0:ℝ)..(1/8:ℝ), g A) := by
    rw [show (-1/8:ℝ)= -(1/8:ℝ) by ring]
    rw [← hChange,intervalIntegral_eq_of_eqOn_Ioo (by norm_num : (0:ℝ)≤1/8) hK,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/8),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/8),integral_conj]
  unfold dysonTwoSaddleGraphKernelRemainder
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1/8:ℝ)≤0),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/8)]
  change (t:ℂ)⁻¹*(∫ A in (-1/8:ℝ)..0, f A)= -C*conj ((t:ℂ)⁻¹*(∫ A in (0:ℝ)..(1/8:ℝ), g A))
  rw [hInt]
  simp only [map_mul,map_inv₀,Complex.conj_ofReal]
  ring

end
end AggarwalHuang

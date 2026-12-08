import AggarwalHuang.StieltjesCharacteristicDisk
import AggarwalHuang.ComplexRealTrace
import AggarwalHuang.UniformDerivativeBounds

/-!
# Uniform higher density derivatives by the inverse disk estimate
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem stieltjes_density_smoothAt_and_derivative_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ δ α : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hα : 0 < α) {w : ℝ → ℂ} {x : ℝ}
    (hCont : ContinuousAt w x) (hδw : δ ≤ (w x).im)
    (hEq : ∀ᶠ y in 𝓝 x, stieltjesCharacteristic μ τ (w y) = (y:ℂ))
    (hStable : α*((w x).im)^2 ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w x)‖)
    (k : ℕ) :
    let ρ := fun y => (w y).im/(Real.pi*τ)
    let r := min (δ/2) (α*δ^3/32)
    let S := α*δ^2*r/4
    ContDiffAt ℝ k ρ x ∧
      (0 < k → |iteratedDeriv k ρ x| ≤ ((k.factorial:ℝ)*r*S⁻¹^k)/(Real.pi*τ)) := by
  intro ρ r S
  let F := stieltjesCharacteristic μ τ
  let z := w x
  let c := Real.pi*τ
  have hc : 0 < c := mul_pos Real.pi_pos hτ
  have hX : F z = (x:ℂ) := hEq.self_of_nhds
  obtain ⟨G,hG,hSrc,hTarget,hInv⟩ :=
    exists_inverse_stieltjesCharacteristic_on_uniform_disk μ hτ hδ hδw hα
      (by rw [show stieltjesCharacteristic μ τ (w x) = (x:ℂ) from hX]; exact Complex.ofReal_im x)
      hStable
  have hr : 0 < r := lt_min (half_pos hδ) (by positivity)
  have hS : 0 < S := by dsimp only [S]; positivity
  have hTarget' : Metric.closedBall (F z) S ⊆ G.target := hTarget
  have hRealSource : z ∈ G.source := by
    rw [hSrc]
    exact Metric.mem_ball_self hr
  have hRealTarget : (x:ℂ) ∈ G.target := by
    rw [← hX]
    exact hTarget' (Metric.mem_closedBall_self hS.le)
  have hNear : ∀ᶠ y in 𝓝 x, w y ∈ G.source :=
    hCont.preimage_mem_nhds (G.open_source.mem_nhds hRealSource)
  have hInverse : w =ᶠ[𝓝 x] (fun y : ℝ => G.symm (y:ℂ)) := by
    filter_upwards [hNear,hEq] with y hy he
    change F (w y) = (y:ℂ) at he
    rw [← he,← (show (G:ℂ→ℂ) = F from hG)]
    exact (G.left_inv hy).symm
  have hSmooth : ContDiffAt ℝ k (fun y : ℝ => (G.symm (y:ℂ)).im/c) x :=
    (contDiffAt_im_realTrace G.open_target hInv hRealTarget _).div_const c
  have hρ : ρ =ᶠ[𝓝 x] (fun y : ℝ => (G.symm (y:ℂ)).im/c) :=
    hInverse.mono fun _ hy => congrArg (fun q : ℂ => q.im/c) hy
  refine ⟨hSmooth.congr_of_eventuallyEq hρ,?_⟩
  intro hk
  let g (q : ℂ) := G.symm q-z
  let p (y : ℝ) := (g (y:ℂ)).im
  let q (y : ℝ) := c⁻¹*p y
  have hEq' : (fun y => -ρ x+ρ y) =ᶠ[𝓝 x] q := by
    filter_upwards [hInverse] with y hy
    dsimp only [ρ,q,p,g,z,c]
    rw [Complex.sub_im,← hy]
    ring
  have hDeriv := (iteratedDeriv_eventuallyEq_real hEq' k).eq_of_nhds
  rw [iteratedDeriv_const_add hk] at hDeriv
  rw [hDeriv]
  have hGDiff : DifferentiableOn ℂ g G.target := hInv.sub_const z
  have hP : ContDiffAt ℝ k p x := contDiffAt_im_realTrace G.open_target hGDiff hRealTarget _
  have hPDeriv : iteratedDeriv k p x = (iteratedDeriv k g (x:ℂ)).im :=
    iteratedDeriv_im_realTrace G.open_target hGDiff k hRealTarget
  change |iteratedDeriv k (fun y => c⁻¹*p y) x| ≤ _
  rw [iteratedDeriv_const_mul c⁻¹ hP,hPDeriv,abs_mul,abs_of_nonneg (inv_nonneg.mpr hc.le)]
  have hCauchy := norm_iteratedDeriv_inverse_on_disk_le hS hSrc hTarget' hInv k
  rw [hX] at hCauchy
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hCauchy) (inv_nonneg.mpr hc.le)).trans_eq
    (by
      change c⁻¹*((k.factorial:ℝ)*r*S⁻¹^k) = ((k.factorial:ℝ)*r*S⁻¹^k)/c
      rw [div_eq_mul_inv,mul_comm])

end

end AggarwalHuang

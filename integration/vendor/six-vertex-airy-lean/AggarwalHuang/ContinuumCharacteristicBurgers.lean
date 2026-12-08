import AggarwalHuang.ContinuumEdgeTaylor
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The regular-point Burgers argument in Proposition 10.5

The time and space columns of the characteristic map and of the
Burgers velocity have the same complex proportionality. Where the
characteristic differential is invertible, composition with its
inverse is therefore complex differentiable.
-/

namespace AggarwalHuang

open Filter Complex
open scoped Topology

noncomputable section

private theorem realPair_smul_basis (v : ℝ × ℝ) :
    v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by
  ext <;> simp

theorem realPairContinuousLinearMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ℝ × ℝ) →L[ℝ] E) (v : ℝ × ℝ) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  conv_lhs => rw [realPair_smul_basis v]
  rw [map_add,map_smul,map_smul]

/-- The characteristic map of Definition 10.2. The pair is (time, height). -/
def complexCharacteristic (f : ℝ × ℝ → ℂ) (t₀ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.2:ℂ) - ((p.1-t₀:ℝ):ℂ)*f p

/-- The real differential of the characteristic map and the column
relation following from the complex Burgers equation. -/
theorem hasFDerivAt_complexCharacteristic
    {f : ℝ × ℝ → ℂ} {Df : (ℝ × ℝ) →L[ℝ] ℂ} {p : ℝ × ℝ} {t₀ : ℝ}
    (hf : HasFDerivAt f Df p) (hBurgers : Df (1,0) + f p*Df (0,1) = 0) :
    ∃ Dz : (ℝ × ℝ) →L[ℝ] ℂ,
      HasFDerivAt (complexCharacteristic f t₀) Dz p ∧
      Dz (0,1) = 1 - ((p.1-t₀:ℝ):ℂ)*Df (0,1) ∧
      Dz (1,0) = -f p*Dz (0,1) := by
  let Ltime := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Lheight := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hv : HasFDerivAt (fun p : ℝ × ℝ => (p.1:ℂ)) Ltime p :=
    (Complex.ofRealCLM.hasFDerivAt).comp p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  have htime : HasFDerivAt (fun p : ℝ × ℝ => ((p.1-t₀:ℝ):ℂ)) Ltime p := by
    simpa only [ofReal_sub] using hv.sub_const (t₀:ℂ)
  have hheight : HasFDerivAt (fun p : ℝ × ℝ => (p.2:ℂ)) Lheight p :=
    (Complex.ofRealCLM.hasFDerivAt).comp p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have hz := hheight.sub (htime.mul hf)
  refine ⟨_,hz,?_,?_⟩
  · simp [Ltime,Lheight,smul_eq_mul]
  · simp [Ltime,Lheight,smul_eq_mul,ofReal_sub]
    linear_combination -(↑p.1-↑t₀)*hBurgers

/-- The signed Jacobian of the map to the real and imaginary coordinates. -/
def characteristicJacobian (Dz : (ℝ × ℝ) →L[ℝ] ℂ) : ℝ :=
  (Dz (1,0)).re*(Dz (0,1)).im - (Dz (1,0)).im*(Dz (0,1)).re

/-- The determinant formula in Lemma 10.4. -/
theorem characteristicJacobian_of_burgers {v : ℂ} {Dz : (ℝ × ℝ) →L[ℝ] ℂ}
    (hTime : Dz (1,0) = -v*Dz (0,1)) :
    characteristicJacobian Dz = v.im*‖Dz (0,1)‖^2 := by
  unfold characteristicJacobian
  rw [hTime,Complex.sq_norm]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.normSq_apply]
  ring

theorem characteristicJacobian_pos_iff {v : ℂ} {Dz : (ℝ × ℝ) →L[ℝ] ℂ}
    (hv : 0 < v.im) (hTime : Dz (1,0) = -v*Dz (0,1)) :
    0 < characteristicJacobian Dz ↔ Dz (0,1) ≠ 0 := by
  rw [characteristicJacobian_of_burgers hTime]
  constructor
  · intro h hx
    simp [hx] at h
  · intro h
    exact mul_pos hv (pow_pos (norm_pos_iff.mpr h) 2)

theorem characteristicJacobian_surjective {Dz : (ℝ × ℝ) →L[ℝ] ℂ}
    (h : characteristicJacobian Dz ≠ 0) : Function.Surjective Dz := by
  intro w
  let s := Dz (1,0)
  let x := Dz (0,1)
  let J := characteristicJacobian Dz
  let t := (w.re*x.im-w.im*x.re)/J
  let y := (s.re*w.im-s.im*w.re)/J
  have hJ : s.re*x.im-s.im*x.re = J := rfl
  use (t,y)
  rw [realPairContinuousLinearMap_apply Dz (t,y)]
  change t • s + y • x = w
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero] <;>
    dsimp only [t,y] <;> field_simp [show J ≠ 0 from h] <;> rw [← hJ] <;> ring


/-- The chain rule proves complex differentiability in the regular
chart. Its derivative is the ratio of the spatial derivatives. -/
theorem hasDerivAt_of_characteristic_differentials
    {f z : ℝ × ℝ → ℂ} {F : ℂ → ℂ} {p : ℝ × ℝ}
    {Df Dz : (ℝ × ℝ) →L[ℝ] ℂ} {DF : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f Df p) (hz : HasFDerivAt z Dz p)
    (hF : HasFDerivAt F DF (z p)) (hComp : (F ∘ z) =ᶠ[𝓝 p] f)
    (hBurgers : Df (1,0) = -f p*Df (0,1))
    (hzTime : Dz (1,0) = -f p*Dz (0,1)) (hSurj : Function.Surjective Dz) :
    HasDerivAt F (Df (0,1)/Dz (0,1)) (z p) := by
  have hSpatial : Dz (0,1) ≠ 0 := by
    intro h
    have ht : Dz (1,0) = 0 := by simp [hzTime,h]
    obtain ⟨v,hv⟩ := hSurj 1
    rw [realPairContinuousLinearMap_apply Dz v,h,ht,smul_zero,smul_zero,add_zero] at hv
    exact zero_ne_one hv
  have hD : DF.comp Dz = Df := ((hF.comp p hz).congr_of_eventuallyEq hComp.symm).unique hf
  have hVal (v : ℝ × ℝ) : DF (Dz v) = Df v := by
    simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L v) hD
  let a := Df (0,1)/Dz (0,1)
  have hx : a*Dz (0,1) = Df (0,1) := div_mul_cancel₀ _ hSpatial
  have ht : a*Dz (1,0) = Df (1,0) := by rw [hzTime,hBurgers,← hx]; ring
  have hOp : ∀ w : ℂ, DF w = a*w := by
    intro w
    obtain ⟨v,hv⟩ := hSurj w
    rw [← hv,hVal,realPairContinuousLinearMap_apply Df v,realPairContinuousLinearMap_apply Dz v,← hx,← ht]
    simp only [real_smul]
    ring
  refine hasFDerivAt_of_restrictScalars ℝ hF ?_
  ext w
  change w*a = DF w
  rw [hOp,mul_comm]

/-- The regular-point statement of Proposition 10.5, with the
inverse supplied as a differentiable chart. -/
theorem hasDerivAt_of_burgers_characteristic
    {f : ℝ × ℝ → ℂ} {F : ℂ → ℂ} {p : ℝ × ℝ} {t₀ : ℝ}
    {Df : (ℝ × ℝ) →L[ℝ] ℂ} {DF : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f Df p)
    (hBurgers : Df (1,0) + f p*Df (0,1) = 0)
    (hF : HasFDerivAt F DF (complexCharacteristic f t₀ p))
    (hComp : (F ∘ complexCharacteristic f t₀) =ᶠ[𝓝 p] f)
    (hSurj : Function.Surjective (fderiv ℝ (complexCharacteristic f t₀) p)) :
    HasDerivAt F (Df (0,1)/(1-((p.1-t₀:ℝ):ℂ)*Df (0,1)))
      (complexCharacteristic f t₀ p) := by
  obtain ⟨Dz,hz,hzSpace,hzTime⟩ := hasFDerivAt_complexCharacteristic (t₀ := t₀) hf hBurgers
  rw [hz.fderiv] at hSurj
  have hB : Df (1,0) = -f p*Df (0,1) := by linear_combination hBurgers
  simpa only [hzSpace] using hasDerivAt_of_characteristic_differentials hf hz hF hComp hB hzTime hSurj

/-- At positive density, the noncritical characteristic chart has a real
local inverse. The same chain rule then shows its induced slope is
holomorphic at the image point. -/
theorem hasDerivAt_of_burgers_characteristic_regular
    {f : ℝ × ℝ → ℂ} {F : ℂ → ℂ} {p : ℝ × ℝ} {t₀ : ℝ}
    {Df : (ℝ × ℝ) →L[ℝ] ℂ} (hf : HasFDerivAt f Df p)
    (hSmooth : ContDiffAt ℝ 1 (complexCharacteristic f t₀) p)
    (hBurgers : Df (1,0) + f p*Df (0,1) = 0)
    (hLiquid : 0 < (f p).im)
    (hReg : 1-((p.1-t₀:ℝ):ℂ)*Df (0,1) ≠ 0)
    (hComp : (F ∘ complexCharacteristic f t₀) =ᶠ[𝓝 p] f) :
    HasDerivAt F (Df (0,1)/(1-((p.1-t₀:ℝ):ℂ)*Df (0,1)))
      (complexCharacteristic f t₀ p) := by
  let z := complexCharacteristic f t₀
  obtain ⟨Dz,hz,hzX,hzT⟩ := hasFDerivAt_complexCharacteristic (t₀ := t₀) hf hBurgers
  have hj := (characteristicJacobian_pos_iff hLiquid hzT).mpr (by rwa [hzX])
  have hs := characteristicJacobian_surjective hj.ne'
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex]
  have hi : Function.Injective Dz :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := Dz.toLinearMap)).mpr hs
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective Dz.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have he : (e : (ℝ × ℝ) →L[ℝ] ℂ) = Dz := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hStrict : HasStrictFDerivAt z (e : (ℝ × ℝ) →L[ℝ] ℂ) p := by
    rw [he]
    exact hSmooth.hasStrictFDerivAt hz one_ne_zero
  let Inv := hStrict.localInverse z e p
  have hInv := hStrict.to_localInverse.hasFDerivAt
  have hPt : Inv (z p) = p := hStrict.localInverse_apply_image
  have hF' : HasFDerivAt (f ∘ Inv) (Df.comp (e.symm : ℂ →L[ℝ] (ℝ × ℝ))) (z p) := by
    have hf' := hf
    rw [← hPt] at hf'
    exact hf'.comp (z p) hInv
  have hFEq : (f ∘ Inv) =ᶠ[𝓝 (z p)] F := by
    filter_upwards [hStrict.localInverse_tendsto.eventually hComp,
      hStrict.eventually_right_inverse] with y hy hInvy
    change F (z (Inv y)) = f (Inv y) at hy
    rw [hInvy] at hy
    exact hy.symm
  have hF := hF'.congr_of_eventuallyEq hFEq.symm
  apply hasDerivAt_of_burgers_characteristic hf hBurgers hF hComp
  rw [hz.fderiv]
  exact hs

end

end AggarwalHuang

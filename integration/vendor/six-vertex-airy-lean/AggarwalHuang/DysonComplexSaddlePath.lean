import AggarwalHuang.DysonHeightGraphPhase
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The complex critical points on the equilibrium height graph
-/

namespace AggarwalHuang

open Complex Filter Set

noncomputable section

/-- The positive-height mass equation and the observation coordinate
are the imaginary and real parts of stationarity of the complex phase. -/
theorem dysonHeightGraph_complex_stationarity {n : ℕ} {x : Fin n → ℝ}
    {u v t : ℝ} (ht : 0 < t)
    (hM : dysonHeightMass x u v=t⁻¹) :
    let z := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    (z-(y:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹=0 := by
  intro z y
  have hRe : z.re=u := by simp [z,Complex.add_re,Complex.mul_re]
  have hIm : z.im=v := by simp [z,Complex.add_im,Complex.mul_im]
  have hD (i : Fin n) : Complex.normSq (z-(x i:ℂ))=dysonDistanceSq (u-x i) v := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
      Complex.ofReal_im,sub_zero,hRe,hIm,dysonDistanceSq,pow_two]
  have hRS : (∑ i, (z-(x i:ℂ))⁻¹).re = dysonHeightFirst x u v := by
    rw [← Complex.reCLM_apply,map_sum]
    simp_rw [Complex.reCLM_apply,Complex.inv_re,hD,Complex.sub_re,hRe,Complex.ofReal_re]
    rfl
  have hIS : (∑ i, (z-(x i:ℂ))⁻¹).im = -(v*(dysonHeightMass x u v)) := by
    rw [← Complex.imCLM_apply,map_sum]
    simp_rw [Complex.imCLM_apply,Complex.inv_im,hD,Complex.sub_im,hIm,
      Complex.ofReal_im,sub_zero,div_eq_mul_inv]
    unfold dysonHeightMass
    rw [← Finset.mul_sum,neg_mul]
  apply Complex.ext
  · rw [Complex.add_re,Complex.div_ofReal_re,Complex.sub_re,hRe,Complex.ofReal_re,Complex.zero_re,hRS]
    unfold y dysonGraphEdge
    field_simp [ht.ne']
    ring
  · rw [Complex.add_im,Complex.div_ofReal_im,Complex.sub_im,hIm,Complex.ofReal_im,
      sub_zero,Complex.zero_im,hIS,hM,div_eq_mul_inv,add_neg_cancel]

set_option maxHeartbeats 800000 in
/-- Differentiating the imaginary part along a regular portion of the
height graph only differentiates the observation parameter. -/
theorem hasDerivAt_im_finiteDysonPhase_along_heightGraph {n : ℕ}
    {x : Fin n → ℝ} {t u h' y' : ℝ} {v y : ℝ → ℝ} (ht : 0 < t)
    (hv : HasDerivAt v h' u) (hy : HasDerivAt y y' u) (hPos : 0 < v u)
    (hY : y u=dysonGraphEdge t x u (v u)) (hM : dysonHeightMass x u (v u)=t⁻¹) :
    HasDerivAt (fun s => (finiteDysonPhase t (y s) x ((s:ℂ)+(v s:ℂ)*I)).im) (-(v u*y')/t) u := by
  let Z (s : ℝ) := (s:ℂ)+(v s:ℂ)*I
  let z := Z u
  let z' := (1:ℂ)+(h':ℂ)*I
  have hZ : HasDerivAt Z z' u := by
    have hh := ((hasDerivAt_id u).ofReal_comp).add (hv.ofReal_comp.mul_const I)
    rw [Complex.ofReal_one] at hh
    exact hh
  have hLog (i : Fin n) :
      HasDerivAt (fun s => Complex.log (Z s-(x i:ℂ))) (z'*(z-(x i:ℂ))⁻¹) u := by
    have hIm : (z - (x i : ℂ)).im = v u := by
      simp only [z, Z, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero, sub_zero]
    have hS : z-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (hIm ▸ hPos.ne'))
    have h := (Complex.hasDerivAt_log hS).scomp u (hZ.sub_const (x i:ℂ))
    simpa only [Function.comp_def, smul_eq_mul, z] using h
  have hS := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hLog i)
  have hQ := ((hZ.sub hy.ofReal_comp).pow 2).div_const ((2*t:ℝ):ℂ)
  have hTotal : HasDerivAt (fun s => finiteDysonPhase t (y s) x (Z s))
      ((z-(y u:ℂ))/(t:ℂ)*(z'-(y':ℂ))+∑ i, z'*(z-(x i:ℂ))⁻¹) u := by
    unfold finiteDysonPhase
    convert hQ.add hS using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, z, Pi.sub_apply]
    push_cast
    have ht₀ : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [ht₀]
  have hPhase : (z-(y u:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹=0 := by
    rw [hY]
    exact dysonHeightGraph_complex_stationarity ht hM
  have hD : (z-(y u:ℂ))/(t:ℂ)*(z'-(y':ℂ))+∑ i, z'*(z-(x i:ℂ))⁻¹ =
      -((z-(y u:ℂ))/(t:ℂ))*(y':ℂ) := by
    rw [← Finset.mul_sum]
    linear_combination z'*hPhase
  rw [hD] at hTotal
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hTotal
  change HasDerivAt (fun s => (finiteDysonPhase t (y s) x (Z s)).im)
    ((-((z-(y u:ℂ))/(t:ℂ))*(y':ℂ)).im) u at hIm
  have he : ((-((z-(y u:ℂ))/(t:ℂ))*(y':ℂ)).im) = -(v u*y')/t := by
    rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,Complex.neg_im,
      Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
    simp [z,Z,Complex.add_im,Complex.mul_im]
    ring
  rwa [he] at hIm

end
end AggarwalHuang

import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonMorseRealAxisCoordinate
import AggarwalHuang.DysonMorseSteepSegments
import AggarwalHuang.DysonMorseNativeCoordinate

/-! # Every nearby collision with the descent graph lies on its local Morse ray -/
namespace AggarwalHuang
open Complex Set
noncomputable section

namespace DysonDescentGraphPhaseData

theorem exists_morseRay_parameter_of_source
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    {d z : ℂ} {K ρ y : ℝ} (hK : 0 < K)
    (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ)) (hd : ‖d‖=1)
    (hz : z ∈ G.source) (hzUpper : 0 < z.im)
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ < ρ)
    (hPoint : D.graph.path y=z) :
    ∃ p ∈ Ioo (-ρ) ρ, z=dysonMorseRay G d p ∧
      |p|=‖dysonSaddleMorseCoordinate x t u v z‖ := by
  let C := dysonSaddleMorseCoordinate x t u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  have hIm : y=z.im := by
    rw [←hPoint,D.graph.im_path]
  have hy : 0 < y := hIm ▸ hzUpper
  have hPhase := D.phase y hy
  rw [hPoint] at hPhase
  let q := (Φ s).re-(Φ z).re
  have hq : 0 ≤ q := sub_nonneg.mpr hPhase.2
  have hΦ : Φ z-Φ s=((-1:ℝ)*q:ℝ) := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.ofReal_re,neg_one_mul]
      dsimp only [q]
      ring
    · simpa only [Complex.sub_im,Complex.ofReal_im,sub_eq_zero] using hPhase.1
  have hNormal := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc (G.map_source hz)
  rw [G.left_inv hz,hG] at hNormal
  change Φ z-Φ s=dysonSaddleHessian x u v*(C z)^2/2 at hNormal
  have hValue : dysonSaddleHessian x u v*(C z)^2/2=(((-1:ℝ)*q:ℝ):ℂ) :=
    hNormal.symm.trans hΦ
  have hdNe : d ≠ 0 := by
    intro h
    have hZero : (0:ℝ)=1 := by simpa only [h,norm_zero] using hd
    norm_num at hZero
  have hDir : dysonSaddleHessian x u v*d^2=(((-1:ℝ)*K:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg] using hDirection
  have hSq := complex_quadratic_axis_coordinate_sq (by norm_num : (-1:ℝ) ≠ 0)
    hK hdNe hDir hValue
  have hReal := im_eq_zero_of_complex_sq_eq_nonneg
    (div_nonneg (by positivity : 0 ≤ 2*q) hK.le) hSq
  let p := (C z/d).re
  have hCoordinate : C z/d=(p:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hReal
  have hAbs : |p|=‖C z‖ := by
    have h := congrArg norm hCoordinate
    simpa only [norm_div,hd,div_one,Complex.norm_real,Real.norm_eq_abs] using h.symm
  have hp : |p| < ρ := hAbs ▸ hCoord
  refine ⟨p,abs_lt.mp hp,?_,hAbs⟩
  change z=G.symm ((p:ℂ)*d)
  have hCoordEq : C z=(p:ℂ)*d := (div_eq_iff hdNe).mp hCoordinate
  calc
    z=G.symm (G z) := (G.left_inv hz).symm
    _=G.symm ((p:ℂ)*d) := by rw [hG];exact congrArg G.symm hCoordEq

theorem height_mem_morseRay_image_of_source
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    {d z : ℂ} {K ρ y : ℝ} (hK : 0 < K)
    (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ)) (hd : ‖d‖=1)
    (hz : z ∈ G.source) (hzUpper : 0 < z.im)
    (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ < ρ)
    (hPoint : D.graph.path y=z) :
    y ∈ (fun p : ℝ => (dysonMorseRay G d p).im) '' Ioo (-ρ) ρ := by
  obtain ⟨p,hp,hRay,-⟩ := D.exists_morseRay_parameter_of_source
    hG hSrc hK hDirection hd hz hzUpper hCoord hPoint
  refine ⟨p,hp,?_⟩
  change (dysonMorseRay G d p).im=y
  rw [←hRay,←hPoint,D.graph.im_path]

end DysonDescentGraphPhaseData
end
end AggarwalHuang

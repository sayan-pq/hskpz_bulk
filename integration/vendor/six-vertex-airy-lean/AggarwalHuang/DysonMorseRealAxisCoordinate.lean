import AggarwalHuang.DysonBandSmallPhaseMorseFiber

/-! # Exact real coordinates of all small-phase points in the Morse chart -/
namespace AggarwalHuang
open Set Complex
noncomputable section

theorem im_eq_zero_of_complex_sq_eq_nonneg {z : ℂ} {a : ℝ}
    (ha : 0 ≤ a) (hSq : z^2=(a:ℂ)) : z.im=0 := by
  have hRe := congrArg Complex.re hSq
  have hIm := congrArg Complex.im hSq
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hRe hIm
  have hProd : z.re*z.im=0 := by nlinarith only [hIm]
  rcases mul_eq_zero.mp hProd with hR|hI
  · rw [hR] at hRe
    nlinarith only [hRe,ha,sq_nonneg z.im]
  · exact hI

theorem complex_quadratic_axis_coordinate_sq {H U d : ℂ} {σ K q : ℝ}
    (hσ : σ ≠ 0) (hK : 0 < K) (hd : d ≠ 0)
    (hDirection : H*d^2=((σ*K:ℝ):ℂ)) (hValue : H*U^2/2=((σ*q:ℝ):ℂ)) :
    (U/d)^2=((2*q/K:ℝ):ℂ) := by
  have hNonzero : ((σ*K:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hσ hK.ne')
  apply mul_left_cancel₀ hNonzero
  calc
    _ = H*U^2 := by rw [←hDirection]; field_simp [hd]
    _ = ((2*σ*q:ℝ):ℂ) := by
      push_cast at hValue ⊢
      linear_combination 2*hValue
    _ = _ := by push_cast; field_simp [Complex.ofReal_ne_zero.mpr hK.ne']

def dysonMorseRealAxisCoordinate {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ) (d w : ℂ) : ℝ :=
  (dysonSaddleMorseCoordinate x t u v w/d).re

/-- The real coordinate is selected from the actual forward Morse map.
The direction may be nonunit and has its given common phase coefficient. -/
theorem dyson_band_small_phase_real_coordinate_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ K q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d w : ℂ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=((σ*K:ℝ):ℂ))
    (hq : 0 ≤ q) (hSmall : q < ‖dysonSaddleHessian x u v‖*(v/1600)^2/2)
    (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)*(σ:ℂ)) :
    let C := dysonSaddleMorseCoordinate x t u v
    let p := dysonMorseRealAxisCoordinate x t u v d w
    d ≠ 0 ∧ w ∈ G.source ∧ (C w/d).im=0 ∧
      w=G.symm ((p:ℂ)*d) ∧ K*p^2=2*q ∧
      ∀ ρ : ℝ,0 ≤ ρ → q ≤ K*ρ^2/2 → |p| ≤ ρ := by
  intro C p
  have hσNe : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  have hNonzero : ((σ*K:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hσNe hK.ne')
  have hd : d ≠ 0 := by
    intro hZero
    rw [hZero,zero_pow (by decide),mul_zero] at hDirection
    exact hNonzero hDirection.symm
  have hMem := dyson_band_small_phase_point_mem_morse_source x ht hv hMass k hBand hσ
    hG hSrc hTarget hq hSmall hw hPhase
  have hValue : dysonSaddleHessian x u v*(C w)^2/2=((σ*q:ℝ):ℂ) := by
    have h := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc (G.map_source hMem)
    rw [G.left_inv hMem,hG] at h
    change finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)=_ at h
    rw [hPhase] at h
    push_cast
    linear_combination -h
  have hSquare := complex_quadratic_axis_coordinate_sq hσNe hK hd hDirection hValue
  have hReal := im_eq_zero_of_complex_sq_eq_nonneg (div_nonneg (by positivity) hK.le) hSquare
  have hCoordinate : C w/d=(p:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hReal
  have hCoord : C w=(p:ℂ)*d := (div_eq_iff hd).mp hCoordinate
  have hRay : w=G.symm ((p:ℂ)*d) := by
    calc
      _ = G.symm (G w) := (G.left_inv hMem).symm
      _ = _ := by
        rw [hG]
        change G.symm (C w)=G.symm ((p:ℂ)*d)
        rw [hCoord]
  have hSqReal : p^2=2*q/K := by
    rw [hCoordinate] at hSquare
    exact_mod_cast hSquare
  have hRel : K*p^2=2*q := by
    have h := (eq_div_iff hK.ne').mp hSqReal
    nlinarith only [h]
  refine ⟨hd,hMem,hReal,hRay,hRel,?_⟩
  intro ρ hρ hBound
  apply (sq_le_sq₀ (abs_nonneg p) hρ).mp
  rw [sq_abs]
  nlinarith only [hRel,hBound,hK]

theorem norm_direction_phaseCoefficient {H d : ℂ} {σ K : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hK : 0 ≤ K) (hDirection : H*d^2=((σ*K:ℝ):ℂ)) :
    K=‖H‖*‖d‖^2 := by
  have hσAbs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  have h := congrArg norm hDirection
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_mul,hσAbs,abs_of_nonneg hK,one_mul] at h
  exact h.symm

theorem direction_phaseRadius_lt_full_morse_radius {H d : ℂ} {σ K ρ v : ℝ}
    (hH : 0 < ‖H‖) (hv : 0 < v) (hσ : σ=1 ∨ σ= -1) (hK : 0 ≤ K)
    (hDirection : H*d^2=((σ*K:ℝ):ℂ)) (hd : ‖d‖ ≤ 8/7)
    (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400) :
    K*ρ^2/2 < ‖H‖*(v/1600)^2/2 := by
  have hKRel := norm_direction_phaseCoefficient hσ hK hDirection
  have hProd := mul_le_mul hρMax hd (norm_nonneg d) (by positivity : 0 ≤ v/6400)
  have hStrict : ρ*‖d‖ < v/1600 := by nlinarith only [hProd,hv]
  have hSq := (sq_lt_sq₀ (by positivity : 0 ≤ ρ*‖d‖) (by positivity : 0 ≤ v/1600)).mpr hStrict
  have hMul := mul_lt_mul_of_pos_left hSq hH
  rw [hKRel]
  nlinarith only [hMul]

/-- A physical radius and its actual common phase coefficient suffice
for every small-phase native point, including nonunit compatible rays. -/
theorem dyson_band_small_phase_real_coordinate_data_of_radius {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ K q ρ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d w : ℂ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=((σ*K:ℝ):ℂ))
    (hd : ‖d‖ ≤ 8/7) (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400)
    (hq : 0 ≤ q) (hqMax : q ≤ K*ρ^2/2) (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)*(σ:ℂ)) :
    let C := dysonSaddleMorseCoordinate x t u v
    let p := dysonMorseRealAxisCoordinate x t u v d w
    d ≠ 0 ∧ w ∈ G.source ∧ (C w/d).im=0 ∧
      w=G.symm ((p:ℂ)*d) ∧ K*p^2=2*q ∧ |p| ≤ ρ := by
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hSmall := hqMax.trans_lt (direction_phaseRadius_lt_full_morse_radius hH hv hσ hK.le hDirection hd hρ hρMax)
  obtain ⟨hdNe,hMem,hReal,hRay,hRel,hBound⟩ := dyson_band_small_phase_real_coordinate_data x ht hv hMass
    k hBand hσ hG hSrc hTarget hK hDirection hq hSmall hw hPhase
  exact ⟨hdNe,hMem,hReal,hRay,hRel,hBound ρ hρ hqMax⟩

end
end AggarwalHuang

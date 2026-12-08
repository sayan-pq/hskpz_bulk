import AggarwalHuang.CircleVerticalSaddleDistance
import AggarwalHuang.SmallSupportDysonPhaseDerivative

/-!
# Saddle factorization and cancellation of the vertical phase derivative
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem dysonPhaseDerivative_saddle_factorization {m : ℕ} (x : Fin (m+1) → ℝ)
    {u v : ℝ} (hv : 0 < v) (hMass : dysonHeightMass x u v=criticalCount m)
    (w : ℂ) (hw : ∀ i,w-(x i:ℂ) ≠ 0) :
    (w-(dysonGraphEdge (criticalCount m)⁻¹ x u v:ℂ))/((criticalCount m)⁻¹:ℝ)+
        ∑ i,(w-(x i:ℂ))⁻¹ =
      ((w-(u:ℂ))^2+(v:ℂ)^2)*
        ∑ i,((w-(x i:ℂ))*(dysonDistanceSq (u-x i) v:ℂ))⁻¹ := by
  let N := criticalCount m
  let D (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  have hN : N ≠ 0 := (criticalCount_pos m).ne'
  have hNC : (criticalCount m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have hD (i : Fin (m+1)) : D i ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg (u-x i)) (sq_pos_of_pos hv)).ne'
  have hDC (i : Fin (m+1)) : (D i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hD i)
  have hMC : (∑ i,(D i:ℂ)⁻¹)=(N:ℂ) := by
    exact_mod_cast hMass
  have hFirst : (dysonHeightFirst x u v:ℂ)=∑ i,((u:ℂ)-(x i:ℂ))*(D i:ℂ)⁻¹ := by
    unfold dysonHeightFirst
    push_cast
    rfl
  have hRow (i : Fin (m+1)) :
      (w-(u:ℂ))*(D i:ℂ)⁻¹-((u:ℂ)-(x i:ℂ))*(D i:ℂ)⁻¹+(w-(x i:ℂ))⁻¹ =
        ((w-(u:ℂ))^2+(v:ℂ)^2)*((w-(x i:ℂ))*(D i:ℂ))⁻¹ := by
    field_simp [hw i,hDC i]
    dsimp only [D,dysonDistanceSq]
    push_cast
    ring
  calc
    _ = (w-(u:ℂ))*(N:ℂ)-(dysonHeightFirst x u v:ℂ)+∑ i,(w-(x i:ℂ))⁻¹ := by
      dsimp only [N]
      simp only [dysonGraphEdge]
      push_cast
      field_simp [hNC]
      ring
    _ = ∑ i,((w-(u:ℂ))*(D i:ℂ)⁻¹-((u:ℂ)-(x i:ℂ))*(D i:ℂ)⁻¹+
        (w-(x i:ℂ))⁻¹) := by
      rw [←hMC,hFirst,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    _ = _ := by simp_rw [hRow]; rw [Finset.mul_sum]

theorem dysonVerticalPhaseDerivative_factorization {m : ℕ} (x : Fin (m+1) → ℝ)
    {u v a : ℝ} (hv : 0 < v) (hMass : dysonHeightMass x u v=criticalCount m)
    (hw : ∀ i,((u:ℂ)+(a:ℂ)*I)-(x i:ℂ) ≠ 0) :
    (((u:ℂ)+(a:ℂ)*I)-(dysonGraphEdge (criticalCount m)⁻¹ x u v:ℂ))/((criticalCount m)⁻¹:ℝ)+
        ∑ i,(((u:ℂ)+(a:ℂ)*I)-(x i:ℂ))⁻¹ =
      ((v^2-a^2:ℝ):ℂ)*
        ∑ i,((((u:ℂ)+(a:ℂ)*I)-(x i:ℂ))*(dysonDistanceSq (u-x i) v:ℂ))⁻¹ := by
  have h := dysonPhaseDerivative_saddle_factorization x hv hMass ((u:ℂ)+(a:ℂ)*I) hw
  have hEq : (((u:ℂ)+(a:ℂ)*I)-(u:ℂ))^2+(v:ℂ)^2=((v^2-a^2:ℝ):ℂ) := by
    simp only [add_sub_cancel_left,mul_pow,Complex.I_sq]
    push_cast
    ring
  rwa [hEq] at h

theorem norm_dysonVerticalPhaseDerivative_le_circle_distance {m : ℕ} (x : Fin (m+1) → ℝ)
    {u v r a b : ℝ} (hv : 0 < v) (hb : 0 < b)
    (hMass : dysonHeightMass x u v=criticalCount m) (hSaddle : u^2+v^2=r^2)
    (z : ℂ) (hz : ‖z‖=r)
    (hNode : ∀ i,b ≤ ‖((u:ℂ)+(a:ℂ)*I)-(x i:ℂ)‖) :
    ‖((((u:ℂ)+(a:ℂ)*I)-(dysonGraphEdge (criticalCount m)⁻¹ x u v:ℂ))/((criticalCount m)⁻¹:ℝ)+
        ∑ i,(((u:ℂ)+(a:ℂ)*I)-(x i:ℂ))⁻¹)‖ ≤
      ((1+2*r/v)*(|a|+v)*(b⁻¹*criticalCount m))*‖((u:ℂ)+(a:ℂ)*I)-z‖ := by
  let W := (u:ℂ)+(a:ℂ)*I
  let D (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  have hN := criticalCount_pos m
  have hD (i : Fin (m+1)) : 0 < D i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hNZ (i : Fin (m+1)) : W-(x i:ℂ) ≠ 0 := norm_pos_iff.mp (hb.trans_le (hNode i))
  have hSum : ‖∑ i,((W-(x i:ℂ))*(D i:ℂ))⁻¹‖ ≤ b⁻¹*criticalCount m := by
    apply (norm_sum_le _ _).trans
    have hPoint (i : Fin (m+1)) : ‖((W-(x i:ℂ))*(D i:ℂ))⁻¹‖ ≤ b⁻¹*(D i)⁻¹ := by
      rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hD i).le,mul_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hb (hNode i)) (inv_nonneg.mpr (hD i).le)
    have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hPoint i)
    rw [←Finset.mul_sum,show (∑ i,(D i)⁻¹)=criticalCount m from hMass] at h
    exact h
  have hFactor : |v^2-a^2|=|(|a|-v)| * (|a|+v) := by
    rw [←abs_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg a) hv),←abs_mul]
    have hEq : (|a|-v)*(|a|+v)= -(v^2-a^2) := by nlinarith only [sq_abs a]
    rw [hEq,abs_neg]
  rw [dysonVerticalPhaseDerivative_factorization x hv hMass hNZ,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,hFactor]
  calc
    _ ≤ (|(|a|-v)| * (|a|+v))*(b⁻¹*criticalCount m) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = |(|a|-v)| * ((|a|+v)*(b⁻¹*criticalCount m)) := by ring
    _ ≤ ((1+2*r/v)*‖W-z‖)*((|a|+v)*(b⁻¹*criticalCount m)) :=
      mul_le_mul_of_nonneg_right (abs_abs_sub_saddleHeight_le_circle_distance hv hSaddle z hz)
        (by positivity)
    _ = _ := by ring

theorem norm_dysonVerticalPhaseDerivative_div_circlePole_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {u v r a b : ℝ} (hv : 0 < v) (hb : 0 < b)
    (hMass : dysonHeightMass x u v=criticalCount m) (hSaddle : u^2+v^2=r^2)
    (z : ℂ) (hz : ‖z‖=r)
    (hNode : ∀ i,b ≤ ‖((u:ℂ)+(a:ℂ)*I)-(x i:ℂ)‖) :
    ‖(((((u:ℂ)+(a:ℂ)*I)-(dysonGraphEdge (criticalCount m)⁻¹ x u v:ℂ))/((criticalCount m)⁻¹:ℝ)+
        ∑ i,(((u:ℂ)+(a:ℂ)*I)-(x i:ℂ))⁻¹)/(((u:ℂ)+(a:ℂ)*I)-z))‖ ≤
      (1+2*r/v)*(|a|+v)*(b⁻¹*criticalCount m) := by
  have hr : 0 ≤ r := hz ▸ norm_nonneg z
  have hN := criticalCount_pos m
  rw [norm_div]
  by_cases hPole : ((u:ℂ)+(a:ℂ)*I)-z=0
  · rw [hPole,norm_zero,div_zero]
    positivity
  · apply (div_le_iff₀ (norm_pos_iff.mpr hPole)).mpr
    exact norm_dysonVerticalPhaseDerivative_le_circle_distance x hv hb hMass hSaddle z hz hNode

theorem norm_smallSupport_dysonVerticalPhaseDerivative_div_circlePole_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i,|x i| ≤ (1/100:ℝ))
    {u v r a h : ℝ} (hh : 0 < h) (hv : h ≤ v) (hr : r ≤ 3/2)
    (hMass : dysonHeightMass x u v=criticalCount m) (hSaddle : u^2+v^2=r^2)
    (z : ℂ) (hz : ‖z‖=r) (hAway : (1/20:ℝ) ≤ |u| ∨ v/2 ≤ |a|) :
    ‖(((((u:ℂ)+(a:ℂ)*I)-(dysonGraphEdge (criticalCount m)⁻¹ x u v:ℂ))/((criticalCount m)⁻¹:ℝ)+
        ∑ i,(((u:ℂ)+(a:ℂ)*I)-(x i:ℂ))⁻¹)/(((u:ℂ)+(a:ℂ)*I)-z))‖ ≤
      (2*(1+3/h)*(25+2/h))*criticalCount m*(1+|a|) := by
  have hvPos : 0 < v := hh.trans_le hv
  have hrNonneg : 0 ≤ r := hz ▸ norm_nonneg z
  have hvRadius : v ≤ r := (sq_le_sq₀ hvPos.le hrNonneg).mp (by nlinarith only [hSaddle,sq_nonneg u])
  let b := min (1/25:ℝ) (h/2)
  have hb : 0 < b := lt_min (by norm_num) (half_pos hh)
  have hNode (i : Fin (m+1)) : b ≤ ‖((u:ℂ)+(a:ℂ)*I)-(x i:ℂ)‖ := by
    rcases hAway with hReal | hImag
    · have hGap : (1/25:ℝ) ≤ |u-x i| := by
        have hAbs := abs_sub_abs_le_abs_sub u (x i)
        linarith only [hReal,hx i,hAbs]
      have hNorm : |u-x i| ≤ ‖((u:ℂ)+(a:ℂ)*I)-(x i:ℂ)‖ := by
        simpa only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using
          Complex.abs_re_le_norm (((u:ℂ)+(a:ℂ)*I)-(x i:ℂ))
      exact (min_le_left _ _).trans (hGap.trans hNorm)
    · have hNorm : |a| ≤ ‖((u:ℂ)+(a:ℂ)*I)-(x i:ℂ)‖ := by
        simpa only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,sub_zero,add_zero,zero_add] using
          Complex.abs_im_le_norm (((u:ℂ)+(a:ℂ)*I)-(x i:ℂ))
      exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right hv (by norm_num)).trans (hImag.trans hNorm))
  have hInv : b⁻¹ ≤ 25+2/h := by
    dsimp only [b]
    by_cases hOrder : (1/25:ℝ) ≤ h/2
    · rw [min_eq_left hOrder]
      have hNonneg : 0 ≤ 2/h := by positivity
      norm_num
      linarith only [hNonneg]
    · rw [min_eq_right (le_of_not_ge hOrder)]
      rw [inv_div]
      linarith only
  have hRatio : 1+2*r/v ≤ 1+3/h := by
    apply add_le_add_right
    exact (div_le_div_of_nonneg_right (by linarith only [hr] : 2*r ≤ 3) hvPos.le).trans
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hh hv)
  have hHeight : |a|+v ≤ 2*(1+|a|) := by linarith only [hvRadius,hr,abs_nonneg a]
  have hMain := norm_dysonVerticalPhaseDerivative_div_circlePole_le x hvPos hb hMass hSaddle z hz hNode
  apply hMain.trans
  have hN := (criticalCount_pos m).le
  have hBound := mul_le_mul (mul_le_mul hRatio hHeight (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right hInv hN) (by positivity) (by positivity)
  exact hBound.trans_eq (by ring)

end
end AggarwalHuang

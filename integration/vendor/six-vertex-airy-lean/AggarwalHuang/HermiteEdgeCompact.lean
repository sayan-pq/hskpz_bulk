import AggarwalHuang.HermiteEdgeRiemann

/-!
# Dominated convergence on bounded spectral windows
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Airy
open scoped Topology

noncomputable section

private theorem hermiteEdgeNorm_bounded_on_compact (M : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (-M) M, |hermiteEdgeNorm n x| ≤ C := by
  obtain ⟨D,hD,hBound⟩ := exists_hermiteEdgeNorm_exp_bound
  refine ⟨D*Real.exp M,by positivity,?_⟩
  have hH : Tendsto hermiteEdgeStep atTop (𝓝 (0:ℝ)) :=
    tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds
  have hMul := (hH.const_mul M).eventually_le_const
    (by simpa only [mul_zero] using (zero_lt_one : (0:ℝ)<1))
  filter_upwards [eventually_gt_atTop 0,hH.eventually_le_const (show (0:ℝ)<1/2 by norm_num),
    hMul] with n hn hh hM
  intro x hx
  have hStep := (hermiteEdgeStep_pos hn).le
  have hX : -1 ≤ x*hermiteEdgeStep n := by
    have h := mul_le_mul_of_nonneg_right hx.1 hStep
    linarith only [h,hM]
  exact (hBound n x hn hh hX).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hx.1])) hD.le)

private theorem hermiteEdgeTransplanted_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (x : ℝ) :
    hermiteEdgeTransplanted n m x =
      ((n:ℝ)/(m:ℝ))^(1/12:ℝ)*hermiteEdgeNorm m (hermiteEdgeAdjustedCoordinate n m x) := by
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hX : hermiteEdgeSpace m (hermiteEdgeAdjustedCoordinate n m x) = hermiteEdgeSpace n x := by
    unfold hermiteEdgeSpace hermiteEdgeAdjustedCoordinate
    rw [← mul_assoc,← Real.rpow_add hmR]
    norm_num [hermiteEdgeSpace]
  unfold hermiteEdgeTransplanted hermiteEdgeNorm
  rw [hX,Real.div_rpow hnR.le hmR.le,← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hmR _).ne']

private theorem spectralMeshCompactOffsets (forward : Bool) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (0:ℝ) R,
      |spectralEdgeOffset n (spectralMeshDegree forward n z)| ≤ R+1 := by
  have hH : Tendsto hermiteEdgeStep atTop (𝓝 (0:ℝ)) :=
    tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds
  filter_upwards [eventually_gt_atTop 0,hH.eventually_le_const (show (0:ℝ)<1 by norm_num),
    spectralDegree_valid_on_compact R] with n hn hh hValid
  intro z hz
  let j := spectralMeshIndex (hermiteEdgeStep n) z
  have hp := hermiteEdgeStep_pos hn
  have hL : 0 ≤ (j:ℝ)*hermiteEdgeStep n := by positivity
  have hU : (j:ℝ)*hermiteEdgeStep n ≤ R := by
    exact ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hz.1 hp.le))).trans hz.2
  have hj := hValid z hz
  cases forward
  · simp only [spectralMeshDegree,spectralEdgeOffset,Bool.false_eq_true,if_false,
      Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one]
    change |((n:ℝ)-((n:ℝ)-((j:ℝ)+1)))*hermiteEdgeStep n| ≤ _
    rw [show (n:ℝ)-((n:ℝ)-((j:ℝ)+1)) = (j:ℝ)+1 by ring]
    rw [abs_of_nonneg (by positivity),add_mul,one_mul]
    linarith only [hU,hh]
  · simp only [spectralMeshDegree,spectralEdgeOffset,if_true,Nat.cast_add]
    change |((n:ℝ)-((n:ℝ)+(j:ℝ)))*hermiteEdgeStep n| ≤ _
    rw [show (n:ℝ)-((n:ℝ)+(j:ℝ)) = -(j:ℝ) by ring,neg_mul,abs_neg,abs_of_nonneg hL]
    linarith only [hU]

private theorem spectralMeshCompactRatios (forward : Bool) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (0:ℝ) R,
      (1/2:ℝ) ≤ (spectralMeshDegree forward n z:ℝ)/(n:ℝ) ∧
        (spectralMeshDegree forward n z:ℝ)/(n:ℝ) ≤ 2 := by
  have hZero : Tendsto (fun n : ℕ => (n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 (0:ℝ)) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hTiny := (hZero.const_mul (R+1)).eventually_le_const
    (by simpa only [mul_zero] using (by norm_num : (0:ℝ)<1/2))
  filter_upwards [eventually_gt_atTop 0,spectralMeshCompactOffsets forward R,hTiny] with n hn hOff hTiny
  intro z hz
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hEq : (spectralMeshDegree forward n z:ℝ)/(n:ℝ) =
      1-spectralEdgeOffset n (spectralMeshDegree forward n z)*(n:ℝ)^(-(2/3:ℝ)) := by
    have he : hermiteEdgeStep n*(n:ℝ)^(-(2/3:ℝ)) = (n:ℝ)⁻¹ := by
      unfold hermiteEdgeStep
      rw [← Real.rpow_add hN]
      norm_num [Real.rpow_neg_one]
    rw [spectralEdgeOffset,mul_assoc,he]
    field_simp [hN.ne']
    ring
  have hSmall := mul_le_mul_of_nonneg_right (hOff z hz)
    (show 0 ≤ (n:ℝ)^(-(2/3:ℝ)) by positivity)
  have hBound : |spectralEdgeOffset n (spectralMeshDegree forward n z)*(n:ℝ)^(-(2/3:ℝ))| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(-(2/3:ℝ)))]
    exact hSmall.trans hTiny
  rcases abs_le.mp hBound with ⟨hL,hU⟩
  rw [hEq]
  exact ⟨by linarith only [hU],by linarith only [hL]⟩

/-- Bounds on a compact spectral window suffice for dominated
convergence of its step-function integral. -/
theorem exists_hermiteMeshTerm_compact_bound (forward : Bool) (d x y R : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (0:ℝ) R,
      |hermiteMeshTerm forward n d x y z| ≤ C := by
  let Mx := 2*(|x|+2*(|R|+1))
  let My := 2*(|y|+2*(|R|+1))
  obtain ⟨Cx,hCx,hX⟩ := hermiteEdgeNorm_bounded_on_compact Mx
  obtain ⟨Cy,hCy,hY⟩ := hermiteEdgeNorm_bounded_on_compact My
  refine ⟨Real.exp (|d| *(|R|+1))*(2*Cx)*(2*Cy),by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hX.and hY)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2*N+1),
    spectralMeshCompactRatios forward R,spectralMeshCompactOffsets forward R] with n hn hn' hRatio hOff
  intro z hz
  let m := spectralMeshDegree forward n z
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm : N ≤ m := by
    have h := (le_div_iff₀ hnR).mp (hRatio z hz).1
    have hL : 2*(N:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hn'
    exact_mod_cast (show (N:ℝ) ≤ (m:ℝ) by linarith only [h,hL])
  have hm0 : 0 < m := by
    have h := (le_div_iff₀ hnR).mp (hRatio z hz).1
    exact_mod_cast (show (0:ℝ)<(m:ℝ) by linarith only [h,hnR])
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm0
  have hOff' : |spectralEdgeOffset n m| ≤ |R|+1 := (hOff z hz).trans
    (add_le_add_left (le_abs_self R) _)
  have hRat (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
      ((m:ℝ)/(n:ℝ))^p ≤ 2 ∧ ((n:ℝ)/(m:ℝ))^p ≤ 2 := by
    have hM : (m:ℝ)/(n:ℝ) ≤ 2 := (hRatio z hz).2
    have hI : (n:ℝ)/(m:ℝ) ≤ 2 := by
      apply (div_le_iff₀ hmR).mpr
      have h := (le_div_iff₀ hnR).mp (hRatio z hz).1
      linarith only [h]
    have hP : (2:ℝ)^p ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ 2 by norm_num) hp'
    exact ⟨(Real.rpow_le_rpow (by positivity) hM hp).trans hP,
      (Real.rpow_le_rpow (by positivity) hI hp).trans hP⟩
  have hZ (w : ℝ) : |hermiteEdgeAdjustedCoordinate n m w| ≤ 2*(|w|+2*(|R|+1)) := by
    rw [hermiteEdgeAdjustedCoordinate_eq hn hm0 w]
    have hQ : 0 ≤ 2/(1+Real.sqrt ((m:ℝ)/(n:ℝ))) := by positivity
    have hQ' : 2/(1+Real.sqrt ((m:ℝ)/(n:ℝ))) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [Real.sqrt_nonneg ((m:ℝ)/(n:ℝ))]
    rw [abs_mul,abs_of_nonneg (by positivity)]
    refine mul_le_mul ((hRat (1/6) (by norm_num) (by norm_num)).1) ?_ (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hQ]
    exact add_le_add_right ((mul_le_mul hOff' hQ' hQ (by positivity)).trans_eq (by ring)) _
  have hTrans (w C : ℝ) (hC : 0 ≤ C)
      (hW : |hermiteEdgeNorm m (hermiteEdgeAdjustedCoordinate n m w)| ≤ C) :
      |hermiteEdgeTransplanted n m w| ≤ 2*C := by
    rw [hermiteEdgeTransplanted_eq hn hm0,abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul ((hRat (1/12) (by norm_num) (by norm_num)).2) hW (abs_nonneg _) (by norm_num)
  have hx := hTrans x Cx hCx.le ((hN m hm).1 _ (abs_le.mp (hZ x)))
  have hy := hTrans y Cy hCy.le ((hN m hm).2 _ (abs_le.mp (hZ y)))
  by_cases hv : spectralMeshValid forward n (spectralMeshIndex (hermiteEdgeStep n) z)
  · rw [hermiteMeshTerm,if_pos hv,hermiteSpectralTerm,abs_mul,abs_mul,Real.abs_exp]
    change Real.exp (d*spectralEdgeOffset n m)*|hermiteEdgeTransplanted n m x| *
        |hermiteEdgeTransplanted n m y| ≤ _
    have hExp : Real.exp (d*spectralEdgeOffset n m) ≤ Real.exp (|d| *(|R|+1)) := by
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    exact mul_le_mul (mul_le_mul hExp hx (abs_nonneg _) (Real.exp_nonneg _)) hy
      (abs_nonneg _) (by positivity)
  · rw [hermiteMeshTerm,if_neg hv,abs_zero]
    positivity

theorem tendsto_integral_hermiteMeshTerm_compact (forward : Bool) (d x y R : ℝ) :
    Tendsto (fun n : ℕ => ∫ z in Icc (0:ℝ) R, hermiteMeshTerm forward n d x y z) atTop
      (𝓝 (∫ z in Icc (0:ℝ) R, airySpectralIntegrand forward d x y z)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 R)
  obtain ⟨C,_,hC⟩ := exists_hermiteMeshTerm_compact_bound forward d x y R
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => C)
  · exact Eventually.of_forall fun n => (measurable_hermiteMeshTerm forward n d x y).aestronglyMeasurable
  · filter_upwards [hC] with n hn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with z hz
    rw [Real.norm_eq_abs]
    exact hn z hz
  · exact integrable_const C
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with z hz
    exact tendsto_hermiteMeshTerm forward d x y hz.1

end

end AggarwalHuang

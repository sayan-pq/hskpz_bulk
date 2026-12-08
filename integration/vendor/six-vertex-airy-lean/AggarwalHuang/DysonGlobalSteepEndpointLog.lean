import AggarwalHuang.DysonGlobalSteepLogKernel

/-!
# Logarithmic distance from the descent branch to the saddle endpoint
-/

namespace AggarwalHuang

open Complex Filter Set
open scoped Topology

noncomputable section

theorem dyson_global_steep_endpoint_log_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) (q : Ioi (0:ℝ)) :
    |Real.log ‖W q-stieltjesSpectralPoint u v‖| ≤ Real.log 768+6*Real.log P+
        5*q.val+|Real.log q.val| ∧
      |Real.log ‖W q-star (stieltjesSpectralPoint u v)‖| ≤ Real.log 768+6*Real.log P+5*q.val := by
  let E := dysonGraphEdge t x u v
  let s := stieltjesSpectralPoint u v
  let c := finiteDysonPhase t E x s
  let B := dysonPhasePairRadiusBase (m+1) t E A c
  let H := Real.sqrt t/4
  have hq : 0 < q.val := q.prop
  have hH : 0 < H := div_pos (Real.sqrt_pos.mpr ht) (by norm_num)
  have hV := sqrt_time_div_two_lt_dysonSaddle_height x ht hv hMass k hHalf
  have hHtoV : H ≤ v := by dsimp only [H]; linarith only [hV,Real.sqrt_pos.mpr ht]
  have hSHeight : H*Real.exp (-4*q.val) ≤ s.im := by
    have hExp : Real.exp (-4*q.val) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq])
    have h := mul_le_mul_of_nonneg_left hExp hH.le
    have hSBound : H ≤ s.im := by simpa only [s,stieltjesSpectralPoint_im] using hHtoV
    exact h.trans (by simpa only [mul_one] using hSBound)
  have hWHeight := dyson_global_steep_branch_height_lower_bound x ht hv hMass k hHalf
    (σ := -1) (Or.inr rfl) W hWUpper (fun q => by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWPhase q)
    hWEndpoint q
  obtain ⟨hB,hEbase⟩ := dysonPhasePairRadiusBase_bounds (n := m+1) (E := E) ht.le hA c
  have hSPhase : finiteDysonPhase t E x s=c+((0:ℝ):ℂ) := by simp only [Complex.ofReal_zero,add_zero,c]
  obtain ⟨hw,hs⟩ := norm_steep_pair_le_source_radius x ht hA hX q.prop.le (by norm_num : (0:ℝ)≤0)
    (hWPhase q) hSPhase
  have hSame := dyson_steep_pair_log_distance_budget x ht hB hH (by norm_num : (0:ℝ)≤4)
    hEbase hw hs (by simpa only [add_zero,H] using hWHeight) (by simpa only [add_zero] using hSHeight)
    (by simpa only [add_zero] using hq) (hWPhase q) hSPhase
  have hCross := (dyson_cross_pair_log_distance_budget hB hH (by norm_num : (0:ℝ)≤4)
    (by simpa only [add_zero] using hq.le) hw hs (by simpa only [add_zero] using hWHeight)
    (by simpa only [s,stieltjesSpectralPoint_im] using hv.le)).2
  obtain ⟨hSameCoefficient,hCrossCoefficient⟩ := dyson_saddle_log_prefactors_le_commonCap x ht hv hMass
    hP hN hT hInvT hA hAP hX hE
  simp only [add_zero,show (4+1:ℝ)=5 by norm_num] at hSame hCross
  exact ⟨hSame.trans (add_le_add_left (add_le_add_left hSameCoefficient (5*q.val)) |Real.log q.val|),
    hCross.trans (add_le_add_left hCrossCoefficient (5*q.val))⟩

theorem continuousOn_steep_endpoint_log_norm {m : ℕ} (x : Fin (m+1) → ℝ)
    {t E : ℝ} (W : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    (hPhase : ∀ q, finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s-(q.val:ℂ)) :
    ContinuousOn (fun q : ℝ => |Real.log ‖positiveCurveExtension W s q-s‖|) (Ioi 0) := by
  apply (((continuousOn_positiveCurveExtension_Ioi W s).sub continuousOn_const).norm.log ?_).abs
  intro q hq
  change ‖positiveCurveExtension W s q - s‖ ≠ 0
  rw [positiveCurveExtension_of_pos W s hq]
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro hEq
  have h := hPhase ⟨q,hq⟩
  rw [hEq] at h
  have hReal := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.ofReal_re] at hReal
  have hq₀ : 0 < q := hq
  linarith only [hReal,hq₀]

theorem continuousOn_steep_cross_endpoint_log_norm (W : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    (hWUpper : ∀ q, 0 < (W q).im) (hSUpper : 0 < s.im) :
    ContinuousOn (fun q : ℝ => |Real.log ‖positiveCurveExtension W s q-star s‖|) (Ioi 0) := by
  apply (((continuousOn_positiveCurveExtension_Ioi W s).sub continuousOn_const).norm.log ?_).abs
  intro q hq
  change ‖positiveCurveExtension W s q - star s‖ ≠ 0
  rw [positiveCurveExtension_of_pos W s hq]
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro hEq
  have h := congrArg Complex.im hEq
  rw [show (star s).im= -s.im by simp] at h
  linarith only [h,hWUpper ⟨q,hq⟩,hSUpper]

end

end AggarwalHuang

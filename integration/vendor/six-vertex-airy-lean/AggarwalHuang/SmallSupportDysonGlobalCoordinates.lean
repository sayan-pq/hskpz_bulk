import AggarwalHuang.SmallSupportDysonTwoSaddles
import AggarwalHuang.DysonTwoSaddlePhaseGauge

/-!
# Global observation coordinates on the small-source height graph
-/

namespace AggarwalHuang

open Set

noncomputable section

set_option maxHeartbeats 1000000

/-- Along the small-support mass curve, the observation coordinate is
uniformly Lipschitz in the real coordinate of the saddle. -/
theorem smallSupport_dysonGraphEdge_sub_abs_le_global {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-
      dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|≤3*(u₂-u₁) := by
  have hu₂ : |u₂|≤2 := by
    have h := Complex.abs_re_le_norm ((u₂:ℂ)+(v₂:ℂ)*Complex.I)
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] at h
    exact h.trans ((smallSupport_dysonSaddle_norm_bounds hx hv₂ hMass₂).2.trans (by norm_num))
  let d := u₂-u₁
  have hd : 0≤d := sub_nonneg.mpr hu
  have hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂ := hMass₁.trans hMass₂.symm
  have hPoint (i : Fin (m+1)) :
      |(u₂-x i)/dysonDistanceSq (u₂-x i) v₂-(u₁-x i)/dysonDistanceSq (u₁-x i) v₁|≤
        2*d/dysonDistanceSq (u₁-x i) v₁ := by
    let A₁ := u₁-x i
    let A₂ := u₂-x i
    let D₁ := dysonDistanceSq A₁ v₁
    let D₂ := dysonDistanceSq A₂ v₂
    have hD₁ : 0<D₁ := by unfold D₁ dysonDistanceSq; positivity
    have hD₂ : 0<D₂ := by unfold D₂ dysonDistanceSq; positivity
    have hA₂ : |A₂|≤3 := by
      unfold A₂
      exact (abs_sub _ _).trans (by linarith only [hu₂,hx i])
    have hD₂Lo : (3/4:ℝ)≤D₂ := by
      have hP (j : Fin (m+1)) : 0<dysonDistanceSq (u₂-x j) v₂ :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv₂)
      exact (by norm_num : (3/4:ℝ)≤9/10).trans
        (smallSupport_dysonDistanceSq_bounds hx hu₂ hP hMass₂ i).1
    have hRatio : |A₂/D₂|≤4 := by
      rw [abs_div,abs_of_pos hD₂]
      apply (div_le_iff₀ hD₂).mpr
      linarith only [hA₂,hD₂Lo]
    have hDiff : |D₁-D₂|≤d/25 := by
      have h := dysonDistanceSq_sub_abs_le_of_equal_mass hx hu hv₁ hv₂ hMass i
      change |D₁-D₂|≤_ at h
      convert h using 1 <;> ring
    have hAlg : A₂/D₂-A₁/D₁=d/D₁+(A₂/D₂)*((D₁-D₂)/D₁) := by
      field_simp [hD₁.ne',hD₂.ne']
      dsimp only [A₁,A₂,d]
      ring
    change |A₂/D₂-A₁/D₁|≤2*d/D₁
    rw [hAlg]
    calc
      _ ≤ |d/D₁|+|A₂/D₂| * |(D₁-D₂)/D₁| := by
        simpa only [abs_mul] using abs_add_le (d/D₁) ((A₂/D₂)*((D₁-D₂)/D₁))
      _ = d/D₁+|A₂/D₂| * (|D₁-D₂|/D₁) := by
        simp only [abs_div,abs_of_nonneg hd,abs_of_pos hD₁]
      _ ≤ d/D₁+4*((d/25)/D₁) := add_le_add_right
        (mul_le_mul hRatio (div_le_div_of_nonneg_right hDiff hD₁.le)
          (div_nonneg (abs_nonneg _) hD₁.le) (by norm_num : (0:ℝ)≤4)) _
      _ = ((29/25:ℝ)*d)/D₁ := by ring
      _ ≤ 2*d/D₁ := div_le_div_of_nonneg_right (by linarith only [hd]) hD₁.le
  have hFirst : |dysonHeightFirst x u₂ v₂-dysonHeightFirst x u₁ v₁|≤2*d*criticalCount m := by
    rw [dysonHeightFirst,dysonHeightFirst,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin (m+1), |(u₂-x i)/dysonDistanceSq (u₂-x i) v₂-
          (u₁-x i)/dysonDistanceSq (u₁-x i) v₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (m+1), 2*d/dysonDistanceSq (u₁-x i) v₁ :=
        Finset.sum_le_sum (fun i _ => hPoint i)
      _ = 2*d*dysonHeightMass x u₁ v₁ := by
        simp only [dysonHeightMass,Finset.mul_sum,div_eq_mul_inv]
      _ = _ := by rw [hMass₁]
  have hN : 0<criticalCount m := criticalCount_pos m
  have ht : 0<(criticalCount m)⁻¹ := inv_pos.mpr hN
  rw [show dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-
      dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁=
        d+(criticalCount m)⁻¹*(dysonHeightFirst x u₂ v₂-dysonHeightFirst x u₁ v₁) by
    unfold dysonGraphEdge d; ring]
  calc
    _ ≤ d+(criticalCount m)⁻¹*|dysonHeightFirst x u₂ v₂-dysonHeightFirst x u₁ v₁| := by
      simpa only [abs_of_nonneg hd,abs_mul,abs_of_pos ht] using
        abs_add_le d ((criticalCount m)⁻¹*(dysonHeightFirst x u₂ v₂-dysonHeightFirst x u₁ v₁))
    _ ≤ d+(criticalCount m)⁻¹*(2*d*criticalCount m) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hFirst ht.le) _
    _ = 3*(u₂-u₁) := by dsimp only [d]; field_simp [hN.ne']; ring


theorem smallSupport_dysonGraphEdge_sub_abs_le_three_re_sub_abs {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ u₂ v₁ v₂ : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-
      dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|≤3*|u₂-u₁| := by
  by_cases hu : u₁≤u₂
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hu)] using
      smallSupport_dysonGraphEdge_sub_abs_le_global hx hu hv₁ hv₂ hMass₁ hMass₂
  · have h := smallSupport_dysonGraphEdge_sub_abs_le_global hx (le_of_not_ge hu) hv₂ hv₁ hMass₂ hMass₁
    simpa only [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hu)),neg_sub] using h

theorem smallSupport_saddle_real_gap_of_observation_gap {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ u₂ v₁ v₂ g : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) (hg : 0<g)
    (hGap : g≤dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁-
      dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂) : g/3≤u₁-u₂ := by
  have ht : 0<(criticalCount m)⁻¹ := inv_pos.mpr (criticalCount_pos m)
  have hU : u₂≤u₁ := by
    by_contra hU
    have hY := dysonGraphEdge_le_of_two_positiveSaddles x ht hv₁ hv₂
      (by rwa [inv_inv]) (by rwa [inv_inv]) (le_of_not_ge hU)
    linarith only [hGap,hg,hY]
  have h := smallSupport_dysonGraphEdge_sub_abs_le_global hx hU hv₂ hv₁ hMass₂ hMass₁
  rw [abs_of_pos (by linarith only [hGap,hg])] at h
  linarith only [h,hGap]

end
end AggarwalHuang

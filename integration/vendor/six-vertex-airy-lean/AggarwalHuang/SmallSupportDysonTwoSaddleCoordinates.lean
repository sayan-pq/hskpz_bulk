import AggarwalHuang.SmallSupportDysonTwoSaddles

/-!
# Observation coordinates and the separation of two near-edge saddles
-/

namespace AggarwalHuang

open Set

noncomputable section

set_option maxHeartbeats 1000000

/-- Along the small-support mass curve, the observation coordinate is
uniformly Lipschitz in the real coordinate of the saddle. -/
theorem smallSupport_dysonGraphEdge_sub_abs_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4)) (hu : u₁≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-
      dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|≤3*(u₂-u₁) := by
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
    have hA₂Lo : (73/100:ℝ)≤A₂ := by
      unfold A₂
      linarith only [hu₂.1,(abs_le.mp (hx i)).2]
    have hA₂ : |A₂|≤2 := by
      apply abs_le.mpr
      unfold A₂
      constructor <;> linarith only [hu₂.1,hu₂.2,(abs_le.mp (hx i)).1,(abs_le.mp (hx i)).2]
    have hD₂Lo : (1/2:ℝ)≤D₂ := by
      unfold D₂ dysonDistanceSq
      nlinarith only [hA₂Lo,sq_nonneg v₂]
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

/-- The difference of observation coordinates is controlled by the
height separation times the sum of the two saddle heights. -/
theorem smallSupport_dysonGraphEdge_sub_abs_le_height_drop {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : u₁∈Icc (3/4:ℝ) (5/4)) (hu₂ : u₂∈Icc (3/4:ℝ) (5/4)) (hu : u₁≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u₂ v₂-
      dysonGraphEdge (criticalCount m)⁻¹ x u₁ v₁|≤3*(v₁+v₂)*(v₁-v₂) := by
  have hY := smallSupport_dysonGraphEdge_sub_abs_le hx hu₁ hu₂ hu hv₁ hv₂ hMass₁ hMass₂
  have hDrop := (dysonHeight_sq_drop_bounds_of_equal_mass hx hu hv₁ hv₂ (hMass₁.trans hMass₂.symm)).1
  have hC : 1≤u₁+u₂-2*(1/100:ℝ) := by linarith only [hu₁.1,hu₂.1]
  have hP := mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hu)
  nlinarith only [hY,hDrop,hP]

end
end AggarwalHuang

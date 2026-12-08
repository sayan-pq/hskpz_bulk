import AggarwalHuang.SmallSupportDysonHeightGraph

/-!
# Real and vertical phase bounds to the right of the small-data edge
-/

namespace AggarwalHuang

open Set

noncomputable section

private theorem hasDerivAt_dysonHeightPhase_real {n : ℕ} (x : Fin n → ℝ)
    (t y u : ℝ) (h : ∀ i, x i < u) :
    HasDerivAt (fun u => dysonHeightPhase t y x u 0)
      ((u-y)/t+finiteDysonReciprocalMoment x u 1) u := by
  have hQ := (((hasDerivAt_id u).sub_const y).pow 2).div_const (2*t)
  have hL (i : Fin n) :
      HasDerivAt (fun s => Real.log (s-x i)) ((u-x i)⁻¹) u := by
    simpa only [id_eq,one_div] using
      (((hasDerivAt_id u).sub_const (x i)).log (sub_ne_zero.mpr (h i).ne'))
  have hHS := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hL i)
  have hD := hQ.add hHS
  have hEq (s : ℝ) : dysonHeightPhase t y x s 0 =
      (s-y)^2/(2*t)+∑ i, Real.log (s-x i) := by
    unfold dysonHeightPhase dysonDistanceSq
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,add_zero,Real.log_pow,Nat.cast_ofNat,
      ← Finset.mul_sum]
    ring
  simp_rw [hEq]
  convert hD using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one,
      finiteDysonReciprocalMoment]
    ring

private theorem real_saddle_slope_algebra {N u b d M Q : ℝ} (hN : N ≠ 0) :
    (u-(b+N⁻¹*M+d))/N⁻¹+(M-(u-b)*N+(u-b)^2*Q) =
      -N*d+(u-b)^2*Q := by
  rw [div_inv_eq_mul]
  have hInv : N⁻¹*M*N = M := by rw [mul_right_comm,inv_mul_cancel₀ hN,one_mul]
  linear_combination -hInv

private theorem sub_le_mul_of_deriv_le {F D : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hD : ∀ s ∈ Icc a b, HasDerivAt F (D s) s) (hBound : ∀ s ∈ Icc a b, D s ≤ k) :
    F b-F a ≤ k*(b-a) := by
  let G (u : ℝ) := F u-k*u
  have hG (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt G (D u-k) u := by
    have h := (hD u hu).sub ((hasDerivAt_id u).const_mul k)
    rw [mul_one] at h
    exact h
  have hAnti : AntitoneOn G (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := fun u => D u-k)
    · exact fun u hu => (hG u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hG u (interior_subset hu)).hasDerivWithinAt
    · exact fun u hu => sub_nonpos.mpr (hBound u (interior_subset hu))
  have h : G b ≤ G a := @hAnti a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab
  change F b-k*b ≤ F a-k*a at h
  linarith only [h,show k*(b-a)=k*b-k*a by ring]

set_option maxHeartbeats 500000 in
/-- The two real contour crossings have a strictly negative phase
difference proportional to their separation and their distance in
scaled observation coordinates past the right edge. -/
theorem smallSupport_dysonExteriorPhase_real_gap {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {b d h : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : finiteDysonReciprocalMoment x b 2 = criticalCount m)
    (hd : 0 < d) (hh : 0 < h) (hh₁ : h ≤ 1/10) (hh₂ : h^2 ≤ d/4) :
    let t := (criticalCount m)⁻¹
    let E := dysonGraphEdge t x b 0
    dysonHeightPhase t (E+d) x (b+h) 0-dysonHeightPhase t (E+d) x (b-h) 0 ≤
      -criticalCount m*d*h := by
  intro t E
  let N := criticalCount m
  let J := Icc (b-h) (b+h)
  let F (u : ℝ) := dysonHeightPhase t (E+d) x u 0
  have hN := criticalCount_pos m
  have hb₀ (i : Fin (m+1)) : 0 < b-x i := by linarith [hb.1,(abs_le.mp (hx i)).2]
  have hu₀ (u : ℝ) (hu : u ∈ J) (i : Fin (m+1)) : 1/2 < u-x i := by
    linarith [hu.1,hb.1,(abs_le.mp (hx i)).2]
  have hE : E = b+t*finiteDysonReciprocalMoment x b 1 :=
    dysonGraphEdge_zero_eq x t b (fun i => sub_ne_zero.mp ((hb₀ i).ne'))
  have hF (u : ℝ) (hu : u ∈ J) :
      HasDerivAt F ((u-(E+d))/t+finiteDysonReciprocalMoment x u 1) u :=
    hasDerivAt_dysonHeightPhase_real x t (E+d) u (fun i => by linarith [hu₀ u hu i])
  have hB (u : ℝ) (hu : u ∈ J) :
      (u-(E+d))/t+finiteDysonReciprocalMoment x u 1 =
        -N*d+(u-b)^2*∑ i, ((b-x i)^2)⁻¹*(u-x i)⁻¹ := by
    have hS : finiteDysonReciprocalMoment x u 1 =
        finiteDysonReciprocalMoment x b 1-(u-b)*N+
          (u-b)^2*∑ i, ((b-x i)^2)⁻¹*(u-x i)⁻¹ := by
      rw [← show finiteDysonReciprocalMoment x b 2 = N from hMass]
      unfold finiteDysonReciprocalMoment
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [pow_one]
      have hU : 0 < u-x i := (by norm_num : (0:ℝ)<1/2).trans (hu₀ u hu i)
      field_simp [(hb₀ i).ne',hU.ne']
      ring
    rw [hS,hE]
    exact real_saddle_slope_algebra (show N ≠ 0 from hN.ne')
  have hSlope (u : ℝ) (hu : u ∈ J) :
      (u-(E+d))/t+finiteDysonReciprocalMoment x u 1 ≤ -N*d/2 := by
    have hSum : (∑ i : Fin (m+1), ((b-x i)^2)⁻¹*(u-x i)⁻¹) ≤ 2*N := by
      rw [← show finiteDysonReciprocalMoment x b 2 = N from hMass]
      unfold finiteDysonReciprocalMoment
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) (hu₀ u hu i).le).trans_eq (by norm_num)
    have hSq : (u-b)^2 ≤ h^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩) 2
    rw [hB u hu]
    have h₁ := mul_le_mul_of_nonneg_left hSum (sq_nonneg (u-b))
    have h₂ := mul_le_mul_of_nonneg_right (hSq.trans hh₂) (by positivity : 0 ≤ 2*N)
    linarith only [h₁,h₂]
  have hh' : b-h ≤ b+h := by linarith
  have hFinal : F (b+h)-F (b-h) ≤ (-N*d/2)*((b+h)-(b-h)) :=
    @sub_le_mul_of_deriv_le F (fun u => (u-(E+d))/t+finiteDysonReciprocalMoment x u 1)
      (b-h) (b+h) (-N*d/2) hh' hF hSlope
  change F (b+h)-F (b-h) ≤ -N*d*h
  exact hFinal.trans_eq (by ring)

end
end AggarwalHuang

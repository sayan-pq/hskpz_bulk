import AggarwalHuang.DysonGeneralVerticalDescent

/-!
# Global Gaussian vertical descent for arbitrary finite Dyson data
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem dysonHeightMass_pair_ge_of_height_ge {n : ℕ} (x : Fin n → ℝ) (u : ℝ)
    {v q : ℝ} (hv : 0 < v) (hq : v ≤ q) :
    v^2*dysonHeightMassSq x u v ≤ q^2*
      ∑ i, (dysonDistanceSq (u-x i) q*dysonDistanceSq (u-x i) v)⁻¹ := by
  unfold dysonHeightMassSq
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let Dv := dysonDistanceSq (u-x i) v
  let Dq := dysonDistanceSq (u-x i) q
  have hDv : 0 < Dv := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hDq : 0 < Dq := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hv.trans_le hq))
  have hSq : v^2 ≤ q^2 := pow_le_pow_left₀ hv.le hq 2
  have hDen : v^2*Dq ≤ q^2*Dv := by
    have h := mul_le_mul_of_nonneg_right hSq (sq_nonneg (u-x i))
    dsimp only [Dv,Dq,dysonDistanceSq]
    nlinarith only [h]
  change v^2/Dv^2 ≤ q^2/(Dq*Dv)
  apply (div_le_div_iff₀ (pow_pos hDv 2) (mul_pos hDq hDv)).mpr
  have h := mul_le_mul_of_nonneg_right hDen hDv.le
  nlinarith only [h]

theorem dysonHeightPhase_vertical_upper_le {n : ℕ} (x : Fin n → ℝ)
    {t E u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hq : v ≤ q) :
    dysonHeightPhase t E x u q-dysonHeightPhase t E x u v ≤
      -(v^2*dysonHeightMassSq x u v/16)*(q-v)^2 := by
  let A := v^2*dysonHeightMassSq x u v/16
  let G (s : ℝ) := dysonHeightPhase t E x u s+A*(s-v)^2
  let D (s : ℝ) := s*(dysonHeightMass x u s-t⁻¹)+2*A*(s-v)
  have hD (s : ℝ) (hs : v ≤ s) : HasDerivAt G (D s) s := by
    have h := (hasDerivAt_dysonHeightPhase_height_of_pos (x := x) (u := u) (E := E) ht (hv.trans_le hs)).add
      ((((hasDerivAt_id s).sub_const v).pow 2).const_mul A)
    convert h using 1
    · rfl
    · simp only [D, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
      ring
  have hSign (s : ℝ) (hs : v ≤ s) : D s ≤ 0 := by
    let P := ∑ i, (dysonDistanceSq (u-x i) s*dysonDistanceSq (u-x i) v)⁻¹
    have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => inv_nonneg.mpr
      (mul_nonneg (by unfold dysonDistanceSq; positivity) (by unfold dysonDistanceSq; positivity))
    have hJ : 0 ≤ dysonHeightMassSq x u v := by unfold dysonHeightMassSq; positivity
    have hPair := dysonHeightMass_pair_ge_of_height_ge x u hv hs
    change v^2*dysonHeightMassSq x u v ≤ s^2*P at hPair
    have hSP : 0 ≤ s*v*P := mul_nonneg (mul_nonneg (hv.trans_le hs).le hv.le) hP
    have hB : -s*(s+v)*P+2*A ≤ 0 := by
      dsimp only [A]
      nlinarith only [hPair,hSP,mul_nonneg (sq_nonneg v) hJ]
    have hEq : D s = (-s*(s+v)*P+2*A)*(s-v) := by
      have h := dysonHeightMass_sub_factor x u (hv.trans_le hs) hv
      rw [hMass] at h
      unfold D
      rw [h]
      ring
    rw [hEq]
    exact mul_nonpos_of_nonpos_of_nonneg hB (sub_nonneg.mpr hs)
  have hAnti : AntitoneOn G (Ici v) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs => (hD s hs).continuousAt.continuousWithinAt) (f' := D)
    · intro s hs
      rw [interior_Ici] at hs
      exact (hD s hs.le).hasDerivWithinAt
    · rw [interior_Ici]
      exact fun s hs => hSign s hs.le
  have h := hAnti (mem_Ici.mpr (le_refl v)) hq hq
  dsimp only [G] at h
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  change _ ≤ -A*(q-v)^2
  linarith only [h]

/-- The arbitrary-data conjugate saddle has a global Gaussian vertical phase bound. -/
theorem dysonHeightPhase_vertical_gaussian_le {n : ℕ} (x : Fin n → ℝ)
    {t E u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hq : 0 < q) :
    dysonHeightPhase t E x u q-dysonHeightPhase t E x u v ≤
      -(v^2*dysonHeightMassSq x u v/64)*(q-v)^2 := by
  have hJ : 0 ≤ dysonHeightMassSq x u v := by unfold dysonHeightMassSq; positivity
  have hA : 0 ≤ v^2*dysonHeightMassSq x u v := mul_nonneg (sq_nonneg v) hJ
  by_cases hqv : v ≤ q
  · have h := dysonHeightPhase_vertical_upper_le x (E := E) ht hv hMass hqv
    nlinarith only [h,mul_nonneg hA (sq_nonneg (q-v))]
  · have hqv := le_of_not_ge hqv
    by_cases hq₂ : v/2 ≤ q
    · have h := dysonHeightPhase_vertical_local_le x (E := E) ht hv hMass
        (q := q) ⟨hq₂,hqv.trans (by linarith only [hv])⟩
      nlinarith only [h,mul_nonneg hA (sq_nonneg (q-v))]
    · have hq₂ := le_of_not_ge hq₂
      have h := dysonHeightPhase_vertical_local_le x (E := E) ht hv hMass
        (q := v/2) ⟨le_rfl,by linarith only [hv]⟩
      have hD : dysonHeightPhase t E x u q ≤ dysonHeightPhase t E x u (v/2) := by
        let D (s : ℝ) := s*(dysonHeightMass x u s-t⁻¹)
        have hDer (s : ℝ) (hs : s ∈ Icc q (v/2)) :
            HasDerivAt (dysonHeightPhase t E x u) (D s) s :=
          hasDerivAt_dysonHeightPhase_height_of_pos ht (hq.trans_le hs.1)
        have hMono : MonotoneOn (dysonHeightPhase t E x u) (Icc q (v/2)) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun s hs => (hDer s hs).continuousAt.continuousWithinAt) (f' := D)
          · intro s hs
            rw [interior_Icc] at hs
            exact (hDer s ⟨hs.1.le,hs.2.le⟩).hasDerivWithinAt
          · rw [interior_Icc]
            intro s hs
            have hS := hq.trans hs.1
            have hEq := dysonHeightMass_sub_factor x u hS hv
            rw [hMass] at hEq
            have hP : 0 ≤ ∑ i, (dysonDistanceSq (u-x i) s*dysonDistanceSq (u-x i) v)⁻¹ := by
              apply Finset.sum_nonneg
              intro i _
              unfold dysonDistanceSq
              positivity
            have hSq : 0 ≤ v^2-s^2 := by nlinarith only [hs.2,hS,hv]
            exact mul_nonneg hS.le (hEq.symm ▸ mul_nonneg hSq hP)
        exact hMono ⟨le_rfl,hq₂⟩ ⟨hq₂,le_rfl⟩ hq₂
      have hSq : (q-v)^2 ≤ v^2 := by nlinarith only [hq,hqv]
      have hMul := mul_le_mul_of_nonneg_left hSq hA
      nlinarith only [h,hD,hMul]

theorem re_finiteDysonPhase_vertical_gaussian_le {n : ℕ} (x : Fin n → ℝ)
    {t E u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hq : 0 < q) :
    (finiteDysonPhase t E x ((u:ℂ)+Complex.I*(q:ℂ))).re-
      (finiteDysonPhase t E x ((u:ℂ)+Complex.I*(v:ℂ))).re ≤
        -(v^2*dysonHeightMassSq x u v/64)*(q-v)^2 := by
  simpa only [← dysonHeightPhase_eq_phase_re] using
    dysonHeightPhase_vertical_gaussian_le x ht hv hMass hq

end
end AggarwalHuang

import AggarwalHuang.DysonHeightGraphPhase

/-!
# Uniform vertical descent at an arbitrary finite Dyson conjugate saddle
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem hasDerivAt_dysonHeightPhase_height_of_pos {n : ℕ} {x : Fin n → ℝ}
    {t E u q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    HasDerivAt (dysonHeightPhase t E x u) (q*(dysonHeightMass x u q-t⁻¹)) q := by
  have hQ := ((hasDerivAt_const q ((u-E)^2)).sub ((hasDerivAt_id q).pow 2)).div_const (2*t)
  have hD (i : Fin n) : 0 < dysonDistanceSq (u-x i) q :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hq)
  have hLog (i : Fin n) : HasDerivAt (fun q => Real.log (dysonDistanceSq (u-x i) q))
      (2*q/dysonDistanceSq (u-x i) q) q := by
    have hL := (hasDerivAt_const q ((u-x i)^2)).add ((hasDerivAt_id q).pow 2)
    convert hL.log (hD i).ne' using 1
    · rfl
    · simp only [dysonDistanceSq, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        mul_one, zero_add, Pi.add_apply, Pi.pow_apply]
  have hDsum := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hLog i)
  have hRe := hQ.add (hDsum.div_const 2)
  have hSum : (∑ i : Fin n, 2*q/dysonDistanceSq (u-x i) q) = 2*q*dysonHeightMass x u q := by
    unfold dysonHeightMass
    simp only [Finset.mul_sum,div_eq_mul_inv]
  rw [hSum] at hRe
  norm_num only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub] at hRe
  convert hRe using 1
  · rfl
  · field_simp [ht.ne']
    ring

theorem dysonHeightMass_sub_factor {n : ℕ} (x : Fin n → ℝ) (u : ℝ) {q v : ℝ}
    (hq : 0 < q) (hv : 0 < v) :
    dysonHeightMass x u q-dysonHeightMass x u v = (v^2-q^2)*
      ∑ i, (dysonDistanceSq (u-x i) q*dysonDistanceSq (u-x i) v)⁻¹ := by
  unfold dysonHeightMass
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hDq : 0 < dysonDistanceSq (u-x i) q := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hq)
  have hDv : 0 < dysonDistanceSq (u-x i) v := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  field_simp [hDq.ne',hDv.ne']
  unfold dysonDistanceSq
  ring

private theorem dysonHeightMass_pair_bound {n : ℕ} (x : Fin n → ℝ) (u : ℝ) {q v : ℝ}
    (hv : 0 < v) (hq : q ∈ Icc (v/2) (2*v)) :
    dysonHeightMassSq x u v/4 ≤
      ∑ i, (dysonDistanceSq (u-x i) q*dysonDistanceSq (u-x i) v)⁻¹ := by
  rw [dysonHeightMassSq,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have hq₀ : 0 < q := (half_pos hv).trans_le hq.1
  have hDv : 0 < dysonDistanceSq (u-x i) v := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hDq : 0 < dysonDistanceSq (u-x i) q := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hq₀)
  have hLe : dysonDistanceSq (u-x i) q ≤ 4*dysonDistanceSq (u-x i) v := by
    have hQ := pow_le_pow_left₀ hq₀.le hq.2 2
    unfold dysonDistanceSq
    nlinarith only [hQ,sq_nonneg (u-x i)]
  have hMul := mul_le_mul_of_nonneg_right hLe hDv.le
  have hInv := inv_anti₀ (mul_pos hDq hDv) hMul
  have he : (4*dysonDistanceSq (u-x i) v*dysonDistanceSq (u-x i) v)⁻¹ =
      (dysonDistanceSq (u-x i) v^2)⁻¹/4 := by field_simp
  rwa [he] at hInv

/-- Every positive conjugate saddle has a Gaussian vertical descent neighborhood. The bound
uses its actual squared-resolvent mass and requires no restriction on the initial coordinates. -/
theorem dysonHeightPhase_vertical_local_le {n : ℕ} (x : Fin n → ℝ)
    {t E u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hq : q ∈ Icc (v/2) (2*v)) :
    dysonHeightPhase t E x u q-dysonHeightPhase t E x u v ≤
      -(v^2*dysonHeightMassSq x u v/16)*(q-v)^2 := by
  let A := v^2*dysonHeightMassSq x u v/16
  let G (s : ℝ) := dysonHeightPhase t E x u s+A*(s-v)^2
  let D (s : ℝ) := s*(dysonHeightMass x u s-t⁻¹)+2*A*(s-v)
  have hD (s : ℝ) (hs : s ∈ Icc (v/2) (2*v)) : HasDerivAt G (D s) s := by
    have hPos := (half_pos hv).trans_le hs.1
    have h := (hasDerivAt_dysonHeightPhase_height_of_pos (x := x) (u := u) (E := E) ht hPos).add
      ((((hasDerivAt_id s).sub_const v).pow 2).const_mul A)
    convert h using 1
    · rfl
    · simp only [D, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
      ring
  have hC : ContinuousOn G (Icc (v/2) (2*v)) := fun s hs => (hD s hs).continuousAt.continuousWithinAt
  have hSign (s : ℝ) (hs : s ∈ Icc (v/2) (2*v)) :
      ∃ B ≤ (0:ℝ), D s = B*(s-v) := by
    let P := ∑ i, (dysonDistanceSq (u-x i) s*dysonDistanceSq (u-x i) v)⁻¹
    have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => inv_nonneg.mpr
      (mul_nonneg (by unfold dysonDistanceSq; positivity) (by unfold dysonDistanceSq; positivity))
    have hJ : 0 ≤ dysonHeightMassSq x u v := by unfold dysonHeightMassSq; positivity
    have hPair := dysonHeightMass_pair_bound x u hv hs
    have hS : v^2/2 ≤ s*(s+v) := by
      have hp : 0 ≤ s := (half_pos hv).le.trans hs.1
      have hm := mul_le_mul hs.1 (show v ≤ s+v by linarith only [hp]) hv.le hp
      nlinarith only [hm]
    have hB := mul_le_mul hS hPair (by positivity : 0 ≤ dysonHeightMassSq x u v/4)
      (mul_nonneg ((half_pos hv).le.trans hs.1) (by linarith only [hv,hs.1] : 0 ≤ s+v))
    refine ⟨-s*(s+v)*P+2*A,?_,?_⟩
    · dsimp only [A]
      change v^2/2*(dysonHeightMassSq x u v/4) ≤ s*(s+v)*P at hB
      linarith only [hB]
    · have hEq := dysonHeightMass_sub_factor x u ((half_pos hv).trans_le hs.1) hv
      rw [hMass] at hEq
      unfold D
      rw [hEq]
      ring
  have hLeft : MonotoneOn G (Icc (v/2) v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hC.mono (Icc_subset_Icc_right (by linarith only [hv])))
      (f' := D)
    · intro s hs
      rw [interior_Icc] at hs
      exact (hD s ⟨hs.1.le,hs.2.le.trans (by linarith only [hv])⟩).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨B,hB,he⟩ := hSign s ⟨hs.1.le,hs.2.le.trans (by linarith only [hv])⟩
      rw [he]
      exact mul_nonneg_of_nonpos_of_nonpos hB (sub_nonpos.mpr hs.2.le)
  have hRight : AntitoneOn G (Icc v (2*v)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hC.mono (Icc_subset_Icc_left (by linarith only [hv])))
      (f' := D)
    · intro s hs
      rw [interior_Icc] at hs
      exact (hD s ⟨(show v/2 ≤ v by linarith only [hv]).trans hs.1.le,hs.2.le⟩).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨B,hB,he⟩ := hSign s ⟨(show v/2 ≤ v by linarith only [hv]).trans hs.1.le,hs.2.le⟩
      rw [he]
      exact mul_nonpos_of_nonpos_of_nonneg hB (sub_nonneg.mpr hs.1.le)
  have hG : G q ≤ G v := by
    rcases le_total q v with h | h
    · exact hLeft ⟨hq.1,h⟩ ⟨by linarith only [hv],le_rfl⟩ h
    · exact hRight ⟨le_rfl,by linarith only [hv]⟩ ⟨h,hq.2⟩ h
  dsimp only [G] at hG
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hG
  change _ ≤ -A*(q-v)^2
  linarith only [hG]

theorem re_finiteDysonPhase_vertical_local_le {n : ℕ} (x : Fin n → ℝ)
    {t E u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hq : q ∈ Icc (v/2) (2*v)) :
    (finiteDysonPhase t E x ((u:ℂ)+Complex.I*(q:ℂ))).re-
      (finiteDysonPhase t E x ((u:ℂ)+Complex.I*(v:ℂ))).re ≤
        -(v^2*dysonHeightMassSq x u v/16)*(q-v)^2 := by
  simpa only [← dysonHeightPhase_eq_phase_re] using
    dysonHeightPhase_vertical_local_le x ht hv hMass hq

/-- The saddle height maximizes the phase on the whole positive vertical line. -/
theorem dysonHeightPhase_vertical_le {n : ℕ} (x : Fin n → ℝ)
    {t E u v q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (hq : 0 < q) :
    dysonHeightPhase t E x u q ≤ dysonHeightPhase t E x u v := by
  let D (s : ℝ) := s*(dysonHeightMass x u s-t⁻¹)
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt (dysonHeightPhase t E x u) (D s) s :=
    hasDerivAt_dysonHeightPhase_height_of_pos ht hs
  have hC : ContinuousOn (dysonHeightPhase t E x u) (Ioi 0) :=
    fun s hs => (hD s hs).continuousAt.continuousWithinAt
  have hLeft : MonotoneOn (dysonHeightPhase t E x u) (Ioc 0 v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (hC.mono fun _ hs => hs.1) (f' := D)
    · intro s hs
      rw [interior_Ioc] at hs
      exact (hD s hs.1).hasDerivWithinAt
    · rw [interior_Ioc]
      intro s hs
      have hJ := dysonHeightMass_sub_factor x u hs.1 hv
      rw [hMass] at hJ
      have hP : 0 ≤ ∑ i, (dysonDistanceSq (u-x i) s*dysonDistanceSq (u-x i) v)⁻¹ := by
        apply Finset.sum_nonneg
        intro i _
        unfold dysonDistanceSq
        positivity
      have hSq : 0 ≤ v^2-s^2 := by nlinarith only [hs.1,hs.2,hv]
      exact mul_nonneg hs.1.le (hJ.symm ▸ mul_nonneg hSq hP)
  have hRight : AntitoneOn (dysonHeightPhase t E x u) (Ici v) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (hC.mono fun _ hs => hv.trans_le hs) (f' := D)
    · intro s hs
      rw [interior_Ici] at hs
      exact (hD s (hv.trans hs)).hasDerivWithinAt
    · rw [interior_Ici]
      intro s hs
      have hJ := dysonHeightMass_sub_factor x u (hv.trans hs) hv
      rw [hMass] at hJ
      have hP : 0 ≤ ∑ i, (dysonDistanceSq (u-x i) s*dysonDistanceSq (u-x i) v)⁻¹ := by
        apply Finset.sum_nonneg
        intro i _
        unfold dysonDistanceSq
        positivity
      have hSq : v^2-s^2 ≤ 0 := by nlinarith only [show v < s from hs,hv]
      exact mul_nonpos_of_nonneg_of_nonpos (hv.trans hs).le (hJ.symm ▸ mul_nonpos_of_nonpos_of_nonneg hSq hP)
  rcases le_total q v with h | h
  · exact hLeft ⟨hq,h⟩ ⟨hv,le_rfl⟩ h
  · exact hRight (le_refl v) h h

end
end AggarwalHuang

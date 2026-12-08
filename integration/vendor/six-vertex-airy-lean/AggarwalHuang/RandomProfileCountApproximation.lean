import AggarwalHuang.ProfileMidrankCountMean
import AggarwalHuang.GUERankRigidity

/-!
# Counts from the random-profile rank brackets

This is the deterministic implication (11.19). It retains both the rank
padding and the height tolerance, with the density bound giving the cost
of moving the threshold.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Ordered rank brackets against an attained tail-quantile profile
control the count at every real threshold. -/
theorem count_error_of_rank_brackets
    {n : ℕ} (x : Fin n → ℝ) (hx : Antitone x)
    (T : ℝ → ℝ) (hAnti : Antitone T) (Γ : ℕ → ℝ)
    {k D δ : ℝ} (hk : 0 < k) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hBound : ∀ s,T s ∈ Icc (0:ℝ) ((n:ℝ)/k))
    (hLip : ∀ s t,|T s-T t| ≤ D*|s-t|)
    (hLevel : ∀ j < n,T (Γ j)=((j:ℝ)+1/2)/k)
    (m : ℕ)
    (hBand : ∀ i : Fin n,
      (i.val+m < n → Γ (i.val+m)-δ ≤ x i) ∧
      (m ≤ i.val → x i ≤ Γ (i.val-m)+δ)) :
    ∀ s,|(gueCountAbove s x:ℝ)-k*T s| ≤ (m:ℝ)+1/2+k*D*δ := by
  intro s
  let N := gueCountAbove s x
  have hN : N ≤ n := by simpa only [N,Fintype.card_fin] using gueCountAbove_le_card s x
  have hCost : 0 ≤ k*D*δ := by positivity
  have hKT : 0 ≤ k*T s := mul_nonneg hk.le (hBound s).1
  have hKTn : k*T s ≤ n := by
    have h := mul_le_mul_of_nonneg_left (hBound s).2 hk.le
    simpa only [mul_div_cancel₀ _ hk.ne'] using h
  have hUpper : k*T s-(N:ℝ) ≤ (m:ℝ)+1/2+k*D*δ := by
    by_cases hEnd : N+m < n
    · let i : Fin n := ⟨N,by omega⟩
      have hPoint : x i ≤ s := by
        by_contra! h
        have hCount := rank_succ_le_gueCountAbove hx h
        change N+1 ≤ N at hCount
        omega
      have hQ : Γ (N+m) ≤ s+δ := by
        have h := (hBand i).1 hEnd
        change Γ (N+m)-δ ≤ x i at h
        linarith only [h,hPoint]
      have hTail := hAnti hQ
      have hLip' := hLip s (s+δ)
      have hDist : |s-(s+δ)|=δ := by rw [sub_add_cancel_left,abs_neg,abs_of_nonneg hδ]
      rw [hDist] at hLip'
      have hDiff : T s-T (s+δ) ≤ D*δ := (le_abs_self _).trans hLip'
      have hLevel' := hLevel (N+m) hEnd
      have hScaled := mul_le_mul_of_nonneg_left hDiff hk.le
      have hTailScaled := mul_le_mul_of_nonneg_left hTail hk.le
      have hLevelScaled : k*T (Γ (N+m))=(N:ℝ)+(m:ℝ)+1/2 := by
        rw [hLevel',mul_div_cancel₀ _ hk.ne',Nat.cast_add]
      nlinarith only [hScaled,hTailScaled,hLevelScaled]
    · have hEnd' : n ≤ N+m := le_of_not_gt hEnd
      have hEndReal : (n:ℝ) ≤ (N:ℝ)+(m:ℝ) := by exact_mod_cast hEnd'
      linarith only [hKTn,hEndReal,hCost]
  have hLower : (N:ℝ)-k*T s ≤ (m:ℝ)+1/2+k*D*δ := by
    by_cases hStart : m < N
    · let i : Fin n := ⟨N-1,by omega⟩
      have hiM : m ≤ i.val := by dsimp only [i]; omega
      have hPoint : s < x i := by
        by_contra! h
        have hCount := gueCountAbove_le_rank hx h
        change N ≤ N-1 at hCount
        omega
      have hQ : s-δ ≤ Γ (i.val-m) := by
        have h := (hBand i).2 hiM
        linarith only [h,hPoint]
      have hTail := hAnti hQ
      have hLip' := hLip (s-δ) s
      have hDist : |s-δ-s|=δ := by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hδ]
      rw [hDist] at hLip'
      have hDiff : T (s-δ)-T s ≤ D*δ := (le_abs_self _).trans hLip'
      have hLevel' := hLevel (i.val-m) (by omega)
      have hScaled := mul_le_mul_of_nonneg_left hDiff hk.le
      have hTailScaled := mul_le_mul_of_nonneg_left hTail hk.le
      have hIndex : ((i.val-m:ℕ):ℝ)=(N:ℝ)-1-(m:ℝ) := by
        rw [Nat.cast_sub hiM]
        dsimp only [i]
        rw [Nat.cast_sub (show 1 ≤ N by omega),Nat.cast_one]
      have hLevelScaled : k*T (Γ (i.val-m))=(N:ℝ)-(m:ℝ)-1/2 := by
        rw [hLevel',mul_div_cancel₀ _ hk.ne',hIndex]
        ring
      nlinarith only [hScaled,hTailScaled,hLevelScaled]
    · have hStart' : N ≤ m := le_of_not_gt hStart
      have hStartReal : (N:ℝ) ≤ m := by exact_mod_cast hStart'
      linarith only [hStartReal,hKT,hCost]
  exact abs_le.mpr ⟨by linarith only [hUpper],hLower⟩

/-- A uniformly bounded density has the quantitative tail regularity
needed by the count conversion. -/
theorem boundedDensity_tail_abs_sub_le
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ → ℝ}
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    {D : ℝ} (hD : 0 ≤ D) (hρ : ∀ x,ρ x ≤ D) :
    ∀ s t,|ν.real (Ici s)-ν.real (Ici t)| ≤ D*|s-t| := by
  intro s t
  rcases le_total s t with h | h
  · have hTail := measureReal_mono (μ := ν) (Ici_subset_Ici.mpr h)
    rw [abs_of_nonneg (sub_nonneg.mpr hTail),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact boundedDensity_tail_sub_le hν hD hρ h
  · have hTail := measureReal_mono (μ := ν) (Ici_subset_Ici.mpr h)
    rw [abs_of_nonpos (sub_nonpos.mpr hTail),neg_sub,abs_of_nonneg (sub_nonneg.mpr h)]
    exact boundedDensity_tail_sub_le hν hD hρ h

end
end AggarwalHuang

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The lower density bound in the quantile regularity argument

The cubic density has a uniform modulus, including across its zero set.
A short quantile interval then contains a density maximum large enough
to give a lower bound at its center.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Topology

noncomputable section

theorem abs_cube_sub_le_of_density_deriv
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b C : ℝ} (hC : 0 ≤ C)
    (hn : ∀ x ∈ Icc a b, 0 ≤ ρ x)
    (hd : ∀ x ∈ Icc a b, 0 < ρ x →
      DifferentiableAt ℝ ρ x ∧ |deriv ρ x| ≤ C/(ρ x)^2)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |ρ x^3-ρ y^3| ≤ 3*C*|x-y| := by
  let f (t : ℝ) := ρ t^3
  have hF : Continuous f := hρ.pow _
  have hD (t : ℝ) (ht : t ∈ Icc a b) (hp : 0 < ρ t) :
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ 3*C := by
    obtain ⟨hDiff,hBound⟩ := hd t ht hp
    have hFD := hDiff.hasDerivAt.pow 3
    refine ⟨hFD.differentiableAt,?_⟩
    have he : deriv f t = 3*ρ t^2*deriv ρ t := by exact hFD.deriv
    rw [he]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*ρ t^2)]
    refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
    field_simp [hp.ne']
  have hSeg {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
      (hPos : ∀ t ∈ Ioo u v, 0 < ρ t) : |f u-f v| ≤ 3*C*(v-u) := by
    rcases huv.eq_or_lt with he | hl
    · simp [he]
    have hIn (t : ℝ) (ht : t ∈ Ioo u v) : t ∈ Icc a b :=
      ⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hl hF.continuousOn (fun t ht =>
      (hD t (hIn t ht) (hPos t ht)).1.differentiableWithinAt)
    have hB := (hD t (hIn t ht) (hPos t ht)).2
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hl)] at hB
    rw [abs_sub_comm]
    exact (div_le_iff₀ (sub_pos.mpr hl)).mp hB
  have hMono {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      |f u-f v| ≤ 3*C*(v-u) := by
    by_cases hp : ∀ t ∈ Ioo u v, 0 < ρ t
    · exact hSeg hu hv huv hp
    · push_neg at hp
      obtain ⟨t,ht,hz⟩ := hp
      let Z := Icc u v ∩ ρ ⁻¹' ({0} : Set ℝ)
      have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hρ)
      have hZero : ρ t = 0 := le_antisymm hz (hn t ⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩)
      have hZN : Z.Nonempty := ⟨t,⟨ht.1.le,ht.2.le⟩,hZero⟩
      let l := sInf Z
      let r := sSup Z
      have hl := hZ.sInf_mem hZN
      have hr := hZ.sSup_mem hZN
      have hlIn : l ∈ Icc a b := ⟨hu.1.trans hl.1.1,hl.1.2.trans hv.2⟩
      have hrIn : r ∈ Icc a b := ⟨hu.1.trans hr.1.1,hr.1.2.trans hv.2⟩
      have hLeft : ∀ s ∈ Ioo u l, 0 < ρ s := by
        intro s hs
        have hBound : l ≤ v := hl.1.2
        apply lt_of_le_of_ne (hn s ⟨hu.1.trans hs.1.le,(hs.2.le.trans hBound).trans hv.2⟩)
        intro he
        have hMem : s ∈ Z := ⟨⟨hs.1.le,hs.2.le.trans hBound⟩,he.symm⟩
        exact hs.2.not_ge (csInf_le hZ.bddBelow hMem)
      have hRight : ∀ s ∈ Ioo r v, 0 < ρ s := by
        intro s hs
        have hBound : u ≤ r := hr.1.1
        apply lt_of_le_of_ne (hn s ⟨hu.1.trans (hBound.trans hs.1.le),hs.2.le.trans hv.2⟩)
        intro he
        have hMem : s ∈ Z := ⟨⟨hBound.trans hs.1.le,hs.2.le⟩,he.symm⟩
        exact hs.1.not_ge (le_csSup hZ.bddAbove hMem)
      have h₁ := hSeg hu hlIn hl.1.1 hLeft
      have h₂ := hSeg hrIn hv hr.1.2 hRight
      have hL₀ : f l = 0 := by simp only [f,show ρ l = 0 from hl.2,zero_pow (by decide : (3:ℕ) ≠ 0)]
      have hR₀ : f r = 0 := by simp only [f,show ρ r = 0 from hr.2,zero_pow (by decide : (3:ℕ) ≠ 0)]
      have hu₀ : 0 ≤ f u := pow_nonneg (hn u hu) _
      have hv₀ : 0 ≤ f v := pow_nonneg (hn v hv) _
      rw [hL₀,sub_zero,abs_of_nonneg hu₀] at h₁
      rw [hR₀,zero_sub,abs_neg,abs_of_nonneg hv₀] at h₂
      have hBL := h₁.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hl.1.2 _) (by positivity))
      have hBR := h₂.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1.1 _) (by positivity))
      rw [abs_le]
      exact ⟨by linarith only [hBR,hu₀],by linarith only [hBL,hv₀]⟩
  change |f x-f y| ≤ _
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hMono hx hy h
  · rw [abs_sub_comm (f x) (f y),abs_of_nonneg (sub_nonneg.mpr h)]
    exact hMono hy hx h

theorem exists_density_ge_of_short_quantile_interval
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) {u v A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (huv : u ≤ v)
    (hLength : v-u ≤ A*ε) (hMass : (∫ x in u..v, ρ x) = ε) :
    ∃ x ∈ Icc u v, A⁻¹ ≤ ρ x := by
  obtain ⟨t,ht,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hρ.continuousOn
  refine ⟨t,ht,?_⟩
  have hOne : (∫ x in u..v, ρ x) ≤ ∫ _ in u..v, ρ t := by
    apply intervalIntegral.integral_mono_on huv (hρ.intervalIntegrable u v) intervalIntegrable_const
    exact fun x hx => hMax hx
  rw [hMass,intervalIntegral.integral_const,smul_eq_mul] at hOne
  have htpos : 0 < ρ t := by
    by_contra! he
    exact hε.not_ge (hOne.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) he))
  have h := hOne.trans (mul_le_mul_of_nonneg_right hLength htpos.le)
  have he : 1 ≤ A*ρ t := by
    rw [show A*ε*ρ t=ε*(A*ρ t) by ring] at h
    exact (mul_le_mul_iff_right₀ hε).mp (by simpa only [mul_one] using h)
  exact (inv_le_iff_one_le_mul₀ hA).mpr (by rwa [mul_comm])

/-- Positive density at the center follows once a nearby quantile
interval is short enough to preserve the lower bound for the cube. -/
theorem density_lower_of_short_quantile_interval
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b C u v x A ε : ℝ}
    (hC : 0 ≤ C) (hn : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hd : ∀ t ∈ Icc a b, 0 < ρ t →
      DifferentiableAt ℝ ρ t ∧ |deriv ρ t| ≤ C/(ρ t)^2)
    (hA : 0 < A) (hε : 0 < ε) (huv : u ≤ v)
    (hSub : Icc u v ⊆ Icc a b) (hx : x ∈ Icc a b)
    (hLength : v-u ≤ A*ε) (hMass : (∫ t in u..v, ρ t) = ε)
    (hNear : ∀ t ∈ Icc u v, |x-t| ≤ A*ε)
    (hScale : 3*C*(A*ε) ≤ (A⁻¹)^3/2) :
    A⁻¹/2 ≤ ρ x := by
  obtain ⟨t,ht,hT⟩ := exists_density_ge_of_short_quantile_interval hρ hA hε huv hLength hMass
  have hLip := (abs_cube_sub_le_of_density_deriv hρ hC hn hd hx (hSub ht)).trans
    ((mul_le_mul_of_nonneg_left (hNear t ht) (by positivity)).trans hScale)
  have hT₃ := pow_le_pow_left₀ (inv_nonneg.mpr hA.le) hT 3
  have hCube : (A⁻¹/2)^3 ≤ ρ x^3 := by
    rw [div_pow,show (2:ℝ)^3 = 8 by norm_num]
    linarith only [(abs_le.mp hLip).1,hT₃,pow_nonneg (inv_nonneg.mpr hA.le) 3]
  exact le_of_not_gt fun h => (pow_lt_pow_left₀ h (hn x hx) (by decide : (3:ℕ) ≠ 0)).not_ge hCube

end

end AggarwalHuang

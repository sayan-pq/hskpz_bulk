module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingEndpointMoment
public import HalfSpaceKPZ.Probability.LinearInterpolationMoments

/-! # Spatial interpolation of the normalized consecutive partition -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Real terminal pin coordinate of a physical endpoint. The consecutive
block's lowest physical strip lies (m) lattice levels from its other end. -/
@[expose] def oyCoalescingTerminalCoordinate (m N : ℕ) (t y : ℝ) : ℝ :=
  (N:ℝ)*t-(m:ℝ)-√(N:ℝ)*y

/-- Polygonal interpolation in the physical terminal coordinate, at fixed
positive physical time and on the common white-noise realization. -/
@[expose] def oyInterpolatedCoalescingWickPartition (m N : ℕ) (t y : ℝ)
    (ω : NoiseTests → ℝ) : ℝ :=
  linearInterpolate (fun k ↦ oyCoalescingWickPartition m N k.toNat t ω)
    (oyCoalescingTerminalCoordinate m N t y)

theorem continuous_oyInterpolatedCoalescingWickPartition (m N : ℕ) (t : ℝ) (ω : NoiseTests → ℝ) :
    Continuous (fun y ↦ oyInterpolatedCoalescingWickPartition m N t y ω) :=
  (continuous_linearInterpolate _).comp (by unfold oyCoalescingTerminalCoordinate; fun_prop)

/-- The actual fixed-duration rank-(m+1) polygonal partition inherits the
compact-uniform Hölder moment bound from consecutive grid pins. -/
theorem exists_eventually_lpIncrement_oyInterpolatedCoalescingWickPartition
    (m : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (p : ℕ) (hp : p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ y z : ℝ, |y| ≤ R → |z| ≤ R → |y-z| ≤ 1/2 →
      HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞)
        (oyInterpolatedCoalescingWickPartition m N t y) (oyInterpolatedCoalescingWickPartition m N t z)
        (C*|y-z|^(oyConsecutiveEndpointMomentExponent (m+1)/2)) := by
  let A : ℝ := R+(m:ℝ)+1
  let θ := oyConsecutiveEndpointMomentExponent (m+1)/2
  have hA : 0 ≤ A := by unfold A; positivity
  have hθ : 0 ≤ θ := div_nonneg (oyConsecutiveEndpointMomentExponent_pos _).le (by norm_num)
  have hθ₁ : θ ≤ 1 := by
    unfold θ oyConsecutiveEndpointMomentExponent
    have hE : (1:ℝ) ≤ ((oyConsecutiveExitExponent (m+1)+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos _)
    norm_num only [div_le_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
    exact (div_le_iff₀ (by positivity : 0 < (8:ℝ)*((oyConsecutiveExitExponent (m+1)+1:ℕ):ℝ))).mpr (by linarith)
  obtain ⟨C,hC,hInc⟩ := exists_eventually_lpIncrement_oyCoalescingWickPartition m ht hA p hp
  let _ : Fact (1 ≤ ((2*p:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*p by omega)⟩
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨B,hB⟩ := exists_nat_gt (t+A+m+1)
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hInc,hN.eventually_ge_atTop (B:ℝ),
    (Real.tendsto_sqrt_atTop.comp hN).eventually_ge_atTop (max 4 (A/t))] with N hIncN hLarge hRoot
  have hS₄ : 4 ≤ √(N:ℝ) := (le_max_left _ _).trans hRoot
  have hS : 0 < √(N:ℝ) := by linarith
  have hN₁ : 1 ≤ (N:ℝ) := Real.one_le_sqrt.mp (by linarith)
  have hSM : √(N:ℝ) ≤ (N:ℝ) := (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hAT : A ≤ √(N:ℝ)*t := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hRoot)
  have hCap : (N:ℝ)*t+√(N:ℝ)*A+m ≤ (N:ℝ)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hSM hA
    have h₂ := mul_le_mul_of_nonneg_left (show t+A+(m:ℝ) ≤ N by linarith) (show 0 ≤ (N:ℝ) by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hN₁ (show 0 ≤ (m:ℝ) by positivity)
    nlinarith only [h₁,h₂,h₃]
  intro y z hy hz hDist
  wlog hyz : y ≤ z generalizing y z
  · rw [abs_sub_comm]
    exact (this z y hz hy (by simpa only [abs_sub_comm] using hDist) (le_of_not_ge hyz)).symm
  let u := oyCoalescingTerminalCoordinate m N t z
  let v := oyCoalescingTerminalCoordinate m N t y
  let X (k : ℤ) := (oyCoalescingWickPartition m N k.toNat t : (NoiseTests → ℝ) → ℝ)
  have huv : u ≤ v := by dsimp [u,v,oyCoalescingTerminalCoordinate]; nlinarith [mul_le_mul_of_nonneg_left hyz hS.le]
  have hDiff : (√(N:ℝ))⁻¹*(v-u) = z-y := by
    dsimp [u,v,oyCoalescingTerminalCoordinate]
    field_simp [hS.ne']
    ring
  have hGrid (j : ℤ) (hlo : ⌊u⌋ ≤ j) (hhi : j ≤ ⌊v⌋+1) :
      0 ≤ j ∧ j.toNat+m ≤ N^2 ∧ |oyConsecutivePinCenter N t j.toNat| ≤ A := by
    have hLo : u-1 ≤ (j:ℝ) := by linarith [Int.lt_floor_add_one u,(Int.cast_le.mpr hlo : (⌊u⌋:ℝ) ≤ j)]
    have hHi' : (j:ℝ) ≤ (⌊v⌋:ℝ)+1 := by exact_mod_cast hhi
    have hHi : (j:ℝ) ≤ v+1 := by linarith [Int.floor_le v]
    have hLoC : -(√(N:ℝ)*A) ≤ (j:ℝ)-(N:ℝ)*t := by
      dsimp [u,oyCoalescingTerminalCoordinate] at hLo
      have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self z).trans hz) hS.le
      have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ √(N:ℝ) by linarith) (show 0 ≤ (m:ℝ)+1 by positivity)
      dsimp [A]
      nlinarith only [hLo,h₁,h₂]
    have hHiC : (j:ℝ)-(N:ℝ)*t ≤ √(N:ℝ)*A := by
      dsimp [v,oyCoalescingTerminalCoordinate] at hHi
      have h₁ := mul_le_mul_of_nonneg_left (show -R ≤ y by linarith [neg_abs_le y]) hS.le
      have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ √(N:ℝ) by linarith) (show 0 ≤ (m:ℝ)+1 by positivity)
      dsimp [A]
      nlinarith only [hHi,h₁,h₂]
    have hj : 0 ≤ j := by
      have h := mul_le_mul_of_nonneg_left hAT hS.le
      rw [← mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg N)] at h
      have hc : 0 ≤ (j:ℝ) := by linarith
      exact_mod_cast hc
    have hCast : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj)
    refine ⟨hj,?_,?_⟩
    · apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      linarith
    · rw [oyConsecutivePinCenter,hCast,abs_div,abs_of_pos hS,div_le_iff₀ hS,abs_le]
      simpa only [mul_comm A] using And.intro hLoC hHiC
  have hSpan (i j : ℤ) (hi : ⌊u⌋ ≤ i) (hi' : i ≤ ⌊v⌋+1) (hj : ⌊u⌋ ≤ j) (hj' : j ≤ ⌊v⌋+1) :
      |(i:ℝ)-(j:ℝ)|/√(N:ℝ) ≤ 1 := by
    have hLo (k : ℤ) (hk : ⌊u⌋ ≤ k) : u-1 ≤ (k:ℝ) := by
      linarith [Int.lt_floor_add_one u,(Int.cast_le.mpr hk : (⌊u⌋:ℝ) ≤ k)]
    have hHi (k : ℤ) (hk : k ≤ ⌊v⌋+1) : (k:ℝ) ≤ v+1 := by
      have hc : (k:ℝ) ≤ (⌊v⌋:ℝ)+1 := by exact_mod_cast hk
      linarith [Int.floor_le v]
    have hVU : v-u ≤ √(N:ℝ)/2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hyz)] at hDist
      have hS' := mul_le_mul_of_nonneg_left (show z-y ≤ 1/2 by linarith) hS.le
      dsimp [u,v,oyCoalescingTerminalCoordinate]
      nlinarith only [hS']
    rw [div_le_iff₀ hS,one_mul,abs_le]
    exact ⟨by linarith [hLo i hi,hHi j hj'],by linarith [hHi i hi',hLo j hj]⟩
  have hI (i j : ℤ) (hi : ⌊u⌋ ≤ i) (hi' : i ≤ ⌊v⌋+1) (hj : ⌊u⌋ ≤ j) (hj' : j ≤ ⌊v⌋+1) :
      HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞) (X i) (X j)
        (C*((√(N:ℝ))⁻¹*|(i:ℝ)-(j:ℝ)|)^θ) := by
    obtain ⟨hi₀,hiL,hiR⟩ := hGrid i hi hi'
    obtain ⟨hj₀,hjL,hjR⟩ := hGrid j hj hj'
    have hiC : (i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hi₀)
    have hjC : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj₀)
    have hs := hSpan i j hi hi' hj hj'
    have hsep : |(i.toNat:ℝ)-(j.toNat:ℝ)|/√(N:ℝ) ≤ 1 := by simpa only [hiC,hjC] using hs
    simpa only [X,θ,hiC,hjC,div_eq_inv_mul] using hIncN hiL hjL hiR hjR hsep
  have hP := hasLpIncrement_linearInterpolate X hC.le hθ hθ₁ (inv_nonneg.mpr hS.le) huv hI
  rw [hDiff] at hP
  rw [abs_sub_comm y z,abs_of_nonneg (sub_nonneg.mpr hyz)]
  exact hP

end HalfSpaceKPZ.Polymer

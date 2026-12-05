module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonizedReversal
public import HalfSpaceKPZ.Polymer.OConnellYorInterpolatedPointLimit
public import HalfSpaceKPZ.Probability.LinearInterpolationParameters

/-! # Interpolate the actual polymer in both endpoint coordinates -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Bilinear interpolation on the two affine endpoint grids of the same
Poissonized Brownian partition. -/
@[expose] noncomputable def oyBilinearBrownianProfile (N : ℕ) (t x y : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  linearInterpolate (fun i ↦ oyInterpolatedBrownianProfile N t (oyTerminalGridPoint N 0 i) y ω)
    (oyDiffusivePoint N (x,0)).1

theorem continuous_oyBilinearBrownianProfile (N : ℕ) (t : ℝ) (ω : NoiseTests → ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ oyBilinearBrownianProfile N t q.1 q.2 ω) := by
  let f (i : ℤ) (y : ℝ) := oyInterpolatedBrownianProfile N t (oyTerminalGridPoint N 0 i) y ω
  let g (q : ℝ × ℝ) := ((oyDiffusivePoint N (q.1,0)).1,q.2)
  have hg : Continuous g := by unfold g oyDiffusivePoint; fun_prop
  have hf (i : ℤ) : Continuous (f i) :=
    continuous_oyInterpolatedBrownianProfile N t (oyTerminalGridPoint N 0 i) ω
  have h := (continuous_linearInterpolate_parameter f hf).comp hg
  simpa only [Function.comp_def,oyBilinearBrownianProfile,f,g] using h

/-- All pairs of endpoints in a bounded square have admissible ranks
when the mesh is sufficiently fine. -/
theorem eventually_oyDiffusiveSquareRanks {t : ℝ} (ht : 0 < t) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ x y, |x| ≤ R → |y| ≤ R →
      0 ≤ oyDiffusiveRank N y t ∧ oyDiffusiveRank N y t < oyDiffusiveRank N x 0 := by
  filter_upwards [eventually_oyDiffusiveWindowRanks ht (-R) R] with N hN
  refine ⟨hN.1,fun x y hx hy ↦ ⟨(hN.2 y hy).1,(hN.2 y hy).2.trans_le ?_⟩⟩
  apply Int.floor_mono
  unfold oyDiffusivePoint
  change (N:ℝ)^2+√(N:ℝ)*(-R)-(N:ℝ)*0 ≤ (N:ℝ)^2+√(N:ℝ)*x-(N:ℝ)*0
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (Real.sqrt_nonneg (N:ℝ))]

private theorem oyGridVertex_mem_window {N : ℕ} (hN : 1 ≤ (N:ℝ)) (s R u v : ℝ)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (i : ℤ)
    (h₀ : ⌊(oyDiffusivePoint N (u,s)).1⌋ ≤ i) (h₁ : i ≤ ⌊(oyDiffusivePoint N (v,s)).1⌋+1) :
    |oyTerminalGridPoint N s i| ≤ R+1 := by
  have hRoot : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hN)
  have hRoot₁ := (Real.one_le_sqrt).mpr hN
  have hDiff (a : ℝ) : (oyTerminalGridPoint N s i)-a = ((i:ℝ)-(oyDiffusivePoint N (a,s)).1)/√(N:ℝ) := by
    unfold oyTerminalGridPoint oyDiffusivePoint
    field_simp [hRoot.ne']; ring
  have hLo : (oyDiffusivePoint N (u,s)).1-1 ≤ (i:ℝ) := by
    linarith [Int.lt_floor_add_one (oyDiffusivePoint N (u,s)).1,(Int.cast_le.mpr h₀ : (_:ℝ) ≤ i)]
  have hHi' : (i:ℝ) ≤ (⌊(oyDiffusivePoint N (v,s)).1⌋:ℝ)+1 := by exact_mod_cast h₁
  have hHi : (i:ℝ) ≤ (oyDiffusivePoint N (v,s)).1+1 := by linarith [Int.floor_le (oyDiffusivePoint N (v,s)).1]
  have hA : -(1:ℝ) ≤ oyTerminalGridPoint N s i-u := by
    rw [hDiff]; exact (le_div_iff₀ hRoot).mpr (by linarith)
  have hB : oyTerminalGridPoint N s i-v ≤ 1 := by
    rw [hDiff]; exact (div_le_iff₀ hRoot).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith [neg_abs_le u],by linarith [le_abs_self v]⟩

private theorem hasLpIncrement_affine_oyGridInterpolate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} (hN : 1 ≤ (N:ℝ)) (s R : ℝ) (X : ℤ → Ω → ℝ)
    {B a b : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hX : ∀ i j : ℤ, |oyTerminalGridPoint N s i| ≤ R+1 → |oyTerminalGridPoint N s j| ≤ R+1 →
      HasLpIncrement μ p (X i) (X j) (B*(|(i:ℝ)-(j:ℝ)|/√(N:ℝ))^(1/4:ℝ))) :
    HasLpIncrement μ p
      (fun ω ↦ linearInterpolate (fun i ↦ X i ω) (oyDiffusivePoint N (a,s)).1)
      (fun ω ↦ linearInterpolate (fun i ↦ X i ω) (oyDiffusivePoint N (b,s)).1) (3*B*|a-b|^(1/4:ℝ)) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm]
    exact (this (a := b) (b := a) hb ha (le_of_not_ge hab)).symm
  let u := (oyDiffusivePoint N (b,s)).1
  let v := (oyDiffusivePoint N (a,s)).1
  have hRoot : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hN)
  have huv : u ≤ v := by dsimp [u,v,oyDiffusivePoint]; linarith [mul_le_mul_of_nonneg_left hab hRoot.le]
  have hF (i j : ℤ) (hi : ⌊u⌋ ≤ i) (hi' : i ≤ ⌊v⌋+1) (hj : ⌊u⌋ ≤ j) (hj' : j ≤ ⌊v⌋+1) :
      HasLpIncrement μ p (X i) (X j) (B*((√(N:ℝ))⁻¹*|(i:ℝ)-(j:ℝ)|)^(1/4:ℝ)) := by
    rw [← div_eq_inv_mul]
    exact hX i j (oyGridVertex_mem_window hN s R b a hb ha i hi hi')
      (oyGridVertex_mem_window hN s R b a hb ha j hj hj')
  have hInc := hasLpIncrement_linearInterpolate X hB (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)
    (inv_nonneg.mpr hRoot.le) huv hF
  have he : (√(N:ℝ))⁻¹*(v-u) = |a-b| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    dsimp [u,v,oyDiffusivePoint]
    field_simp [hRoot.ne']; ring
  rw [he] at hInc
  exact hInc

/-- The bilinearly interpolated polymer has a quarter-Hölder moment modulus
on every bounded square, jointly in the initial and terminal points. -/
theorem exists_lp_oyBilinearBrownianProfile_increment {t : ℝ} (ht : 0 < t)
    (R : ℝ) (p : ℕ) (hp : p ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ a b : ℝ × ℝ,
      |a.1| ≤ R → |a.2| ≤ R → |b.1| ≤ R → |b.2| ≤ R →
      HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞)
        (oyBilinearBrownianProfile N t a.1 a.2) (oyBilinearBrownianProfile N t b.1 b.2)
        (B*dist a b^(1/4:ℝ)) := by
  obtain ⟨S,hS,hSource⟩ := exists_lp_oyPoissonizedWickPartitionL2_initial_increment ht p hp
  obtain ⟨T,hT,hTerminal⟩ := exists_lp_oyPoissonizedWickPartitionL2_increment ht p hp
  let _ : Fact (1 ≤ ((2*p:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*p by omega)⟩
  refine ⟨3*S+3*T,by positivity,?_⟩
  filter_upwards [eventually_oyDiffusiveSquareRanks ht (R+1),eventually_ge_atTop (1:ℕ)] with N hN hN₁
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN₁
  let I (i : ℤ) := oyTerminalGridPoint N 0 i
  let J (j : ℤ) := oyTerminalGridPoint N t j
  let X (i j : ℤ) := oyPoissonizedBrownianProfile N t (I i) (J j)
  let Y (i : ℤ) (y : ℝ) := oyInterpolatedBrownianProfile N t (I i) y
  have hI (i : ℤ) : oyDiffusiveRank N (I i) 0 = i := oyDiffusiveRank_oyTerminalGridPoint hN.1 _ _
  have hJ (j : ℤ) : oyDiffusiveRank N (J j) t = j := oyDiffusiveRank_oyTerminalGridPoint hN.1 _ _
  have hAE (i j : ℤ) : ⇑(oyPoissonizedWickPartitionL2 N t (I i) (J j)) =ᵐ[whiteNoiseLaw] X i j :=
    ae_oyPoissonizedWickPartitionL2_eq_BrownianProfile hN.1 ht _ _
  have hSraw (i k j : ℤ) (hi : |I i| ≤ R+1) (hk : |I k| ≤ R+1) (hj : |J j| ≤ R+1) :
      HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞) (X i j) (X k j)
        (S*(|(i:ℝ)-(k:ℝ)|/√(N:ℝ))^(1/4:ℝ)) := by
    have h₀ := hN.2 (I i) (J j) hi hj
    have h₁ := hN.2 (I k) (J j) hk hj
    simpa only [hI] using (hSource N hN.1 (I i) (I k) (J j) h₀.1 h₀.2 h₁.2).of_ae_eq (hAE i j) (hAE k j)
  have hTraw (i j k : ℤ) (hi : |I i| ≤ R+1) (hj : |J j| ≤ R+1) (hk : |J k| ≤ R+1) :
      HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞) (X i j) (X i k)
        (T*(|(j:ℝ)-(k:ℝ)|/√(N:ℝ))^(1/4:ℝ)) := by
    have h₀ := hN.2 (I i) (J j) hi hj
    have h₁ := hN.2 (I i) (J k) hi hk
    simpa only [hJ] using (hTerminal N hN.1 (I i) (J j) (J k) h₀.1 h₁.1 h₀.2 h₁.2).of_ae_eq (hAE i j) (hAE i k)
  have hSLift (i k : ℤ) (hi : |I i| ≤ R+1) (hk : |I k| ≤ R+1) {y : ℝ} (hy : |y| ≤ R) :
      HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞) (Y i y) (Y k y)
        (S*(|(i:ℝ)-(k:ℝ)|/√(N:ℝ))^(1/4:ℝ)) := by
    let j := ⌊(oyDiffusivePoint N (y,t)).1⌋
    have hJ₀ : |J j| ≤ R+1 := oyGridVertex_mem_window hN' t R y y hy hy j le_rfl (by omega)
    have hJ₁ : |J (j+1)| ≤ R+1 := oyGridVertex_mem_window hN' t R y y hy hy (j+1) (by omega) le_rfl
    exact hasLpIncrement_linearInterpolate_parameter (hSraw i k j hi hk hJ₀) (hSraw i k (j+1) hi hk hJ₁)
  have hTLift (i : ℤ) (hi : |I i| ≤ R+1) {y w : ℝ} (hy : |y| ≤ R) (hw : |w| ≤ R) :
      HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞) (Y i y) (Y i w) (3*T*|y-w|^(1/4:ℝ)) :=
    hasLpIncrement_affine_oyGridInterpolate hN' t R (X i) hT hy hw (fun j k ↦ hTraw i j k hi)
  intro a b ha₁ ha₂ hb₁ hb₂
  have hInitial : HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞)
      (oyBilinearBrownianProfile N t a.1 a.2) (oyBilinearBrownianProfile N t b.1 a.2)
      (3*S*|a.1-b.1|^(1/4:ℝ)) :=
    hasLpIncrement_affine_oyGridInterpolate hN' 0 R (fun i ↦ Y i a.2) hS ha₁ hb₁
      (fun i k hi hk ↦ hSLift i k hi hk ha₂)
  have hEnd : HasLpIncrement whiteNoiseLaw ((2*p:ℕ):ℝ≥0∞)
      (oyBilinearBrownianProfile N t b.1 a.2) (oyBilinearBrownianProfile N t b.1 b.2)
      (3*T*|a.2-b.2|^(1/4:ℝ)) := by
    let i := ⌊(oyDiffusivePoint N (b.1,0)).1⌋
    have hI₀ : |I i| ≤ R+1 := oyGridVertex_mem_window hN' 0 R b.1 b.1 hb₁ hb₁ i le_rfl (by omega)
    have hI₁ : |I (i+1)| ≤ R+1 := oyGridVertex_mem_window hN' 0 R b.1 b.1 hb₁ hb₁ (i+1) (by omega) le_rfl
    exact hasLpIncrement_linearInterpolate_parameter (hTLift i hI₀ ha₂ hb₂) (hTLift (i+1) hI₁ ha₂ hb₂)
  refine (hInitial.trans hEnd).mono ?_
  rw [add_mul]
  have hA : |a.1-b.1| ≤ dist a b := by rw [← Real.dist_eq,Prod.dist_eq]; exact le_max_left _ _
  have hB : |a.2-b.2| ≤ dist a b := by rw [← Real.dist_eq,Prod.dist_eq]; exact le_max_right _ _
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hA (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hB (by norm_num)) (by positivity))

end HalfSpaceKPZ.Polymer

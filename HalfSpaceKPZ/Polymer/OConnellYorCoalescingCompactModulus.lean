module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingInterpolation
public import HalfSpaceKPZ.Probability.GeometricGridModulus
public import HalfSpaceKPZ.Probability.DyadicCover

/-! # A compact stochastic modulus for the fixed-time ranked polymer -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem hasLpIncrement_window_of_near {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : ℝ → Ω → ℝ} {R C θ : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hθ : 0 < θ) {n : ℕ} (hn : 4*R < (n:ℝ))
    (hX : ∀ y z, |y| ≤ R → |z| ≤ R → |y-z| ≤ 1/2 → HasLpIncrement μ p (X y) (X z) (C*|y-z|^θ))
    {y z : ℝ} (hy : |y| ≤ R) (hz : |z| ≤ R) :
    HasLpIncrement μ p (X y) (X z) ((n:ℝ)*C*|y-z|^θ) := by
  have hn₀ : 0 < (n:ℝ) := (by positivity : 0 ≤ 4*R).trans_lt hn
  let s (i : ℕ) : ℝ := (1-(i:ℝ)/n)*y+((i:ℝ)/n)*z
  have hs₀ : s 0 = y := by simp [s]
  have hsn : s n = z := by simp [s,hn₀.ne']
  have hWin (i : ℕ) (hi : i ≤ n) : |s i| ≤ R := by
    let a := (i:ℝ)/n
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha₁ : a ≤ 1 := (div_le_iff₀ hn₀).mpr (by simpa only [one_mul] using (Nat.cast_le.mpr hi : (i:ℝ) ≤ n))
    change |(1-a)*y+a*z| ≤ R
    calc
      _ ≤ (1-a)*|y|+a*|z| := by
        simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha₁),abs_of_nonneg ha] using
          abs_add_le ((1-a)*y) (a*z)
      _ ≤ (1-a)*R+a*R := add_le_add
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha₁)) (mul_le_mul_of_nonneg_left hz ha)
      _ = R := by ring
  have hStep (i : ℕ) : |s i-s (i+1)| = |y-z|/(n:ℝ) := by
    have h : s i-s (i+1) = (y-z)/(n:ℝ) := by unfold s; push_cast; ring
    rw [h,abs_div,abs_of_pos hn₀]
  have hSep : |y-z|/(n:ℝ) ≤ 1/2 := by
    have habs := abs_sub y z
    apply (div_le_iff₀ hn₀).mpr
    linarith
  have hBound : |y-z|/(n:ℝ) ≤ |y-z| := by
    apply div_le_self (abs_nonneg _)
    exact_mod_cast (show 1 ≤ n from Nat.one_le_iff_ne_zero.mpr (by intro he; simp [he] at hn₀))
  have hI (i : ℕ) (hi : i ≤ n) : HasLpIncrement μ p (X y) (X (s i)) ((i:ℝ)*C*|y-z|^θ) := by
    induction i with
    | zero =>
      rw [hs₀]
      simpa only [sub_self,abs_zero,Real.zero_rpow hθ.ne',mul_zero,Nat.cast_zero,zero_mul] using
        hX y y hy hy (by norm_num)
    | succ i ih =>
      have h := hX (s i) (s (i+1)) (hWin i (by omega)) (hWin (i+1) hi) (by rw [hStep]; exact hSep)
      have h' := h.mono (show C*|s i-s (i+1)|^θ ≤ C*|y-z|^θ by
        rw [hStep]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hBound hθ.le) hC)
      refine ((ih (by omega)).trans h').mono ?_
      push_cast
      ring_nf
      exact le_rfl
  simpa only [hsn] using hI n le_rfl

/-- A summable increment tail for the normalized polygonal partition on
a compact physical terminal interval. -/
theorem exists_eventually_uniformIncrementTail_oyInterpolatedCoalescingWickPartition
    (m : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    let α := oyConsecutiveEndpointMomentExponent (m+1)/4
    ∃ M β p : ℝ, 0 ≤ M ∧ 0 < β ∧ 2^2*(1/2:ℝ)^(β-α*p) < 1 ∧
      ∀ᶠ N in atTop, UniformIncrementTail whiteNoiseLaw
        (fun y : Icc (-R) R ↦ oyInterpolatedCoalescingWickPartition m N t y.val) M β p := by
  intro α
  let θ := oyConsecutiveEndpointMomentExponent (m+1)/2
  have hα : α = θ/2 := by unfold α θ; ring
  have hθ : 0 < θ := div_pos (oyConsecutiveEndpointMomentExponent_pos _) (by norm_num)
  obtain ⟨p,hp⟩ := exists_nat_gt (2/θ)
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp; exact (not_lt_of_ge (by positivity : 0 ≤ 2/θ)) hp
  have hpP : 2 < (p:ℝ)*θ := (div_lt_iff₀ hθ).mp hp
  have hk : 2*p ≠ 0 := by omega
  let _ : Fact (1 ≤ ((2*p:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*p by omega)⟩
  obtain ⟨C,hC,hInc⟩ := exists_eventually_lpIncrement_oyInterpolatedCoalescingWickPartition m ht hR p hp₀
  obtain ⟨n,hn⟩ := exists_nat_gt (4*R)
  let M : ℝ := (n:ℝ)*C
  let D := Icc (-R) R
  let X (N : ℕ) (y : D) := oyInterpolatedCoalescingWickPartition m N t y.val
  have hTail : ∀ᶠ N in atTop, UniformIncrementTail whiteNoiseLaw (X N) (M^(2*p)) (θ*((2*p:ℕ):ℝ)) ((2*p:ℕ):ℝ) := by
    filter_upwards [hInc] with N hN
    intro y z τ hτ
    have hY : |y.val| ≤ R := abs_le.mpr y.property
    have hZ : |z.val| ≤ R := abs_le.mpr z.property
    obtain ⟨F,hF,hB⟩ := hasLpIncrement_window_of_near hR hC.le hθ hn hN hY hZ
    refine (measure_lt_dist_le_of_ae_eq_Lp hk F hF hτ).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity)).trans_eq ?_
    show (M*|y.val-z.val|^θ)^(2*p)/τ^(2*p) = _
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),← Real.rpow_natCast τ]
    rfl
  have hRate : (2:ℝ)^2*(1/2:ℝ)^(θ*((2*p:ℕ):ℝ)-(θ/2)*((2*p:ℕ):ℝ)) < 1 := by
    have h : θ*((2*p:ℕ):ℝ)-(θ/2)*((2*p:ℕ):ℝ) = (p:ℝ)*θ := by push_cast; ring
    rw [h]
    have h' := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1) hpP
    rw [Real.rpow_two] at h'
    linarith
  exact ⟨_,_,_,by positivity,by positivity,hα.symm ▸ hRate,hTail⟩

/-- On every compact physical terminal window, the actual fixed-time
polygonal normalized O'Connell–Yor partition has an eventual common modulus
of continuity in probability. -/
theorem eventually_modulus_oyInterpolatedCoalescingWickPartition
    (m : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop,
      whiteNoiseLaw {ω | ∃ y ∈ Icc (-R) R, ∃ z ∈ Icc (-R) R, |y-z| < δ ∧
        η < |oyInterpolatedCoalescingWickPartition m N t y ω -
          oyInterpolatedCoalescingWickPartition m N t z ω|} ≤ ε := by
  obtain ⟨M,β,p,hM,hβ,hRate,hTail⟩ := exists_eventually_uniformIncrementTail_oyInterpolatedCoalescingWickPartition m ht hR
  have hα : 0 < oyConsecutiveEndpointMomentExponent (m+1)/4 :=
    div_pos (oyConsecutiveEndpointMomentExponent_pos _) (by norm_num)
  let D := Icc (-R) R
  let X (N : ℕ) (y : D) := oyInterpolatedCoalescingWickPartition m N t y.val
  have hCont : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun y ↦ X N y ω) := fun N ↦
    ae_of_all _ fun ω ↦ (continuous_oyInterpolatedCoalescingWickPartition m N t ω).comp continuous_subtypeVal
  let : Nonempty D := ⟨⟨0,by constructor <;> linarith⟩⟩
  obtain ⟨L,hL⟩ := exists_nat_gt R
  let f (x : D) : Fin 1 → ℝ := fun _ ↦ x.val
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_pi_const]
    rfl
  obtain ⟨grid,pick,hCover⟩ := exists_geometricGrids_of_isometry f hf L
    (fun x _ ↦ (abs_le.mpr x.property).trans hL.le)
  obtain ⟨δ,hδ,hBound⟩ := eventually_modulus_of_geometricGrid_incrementTail whiteNoiseLaw X hCont
    hM hβ.le hα hTail ((2*L+1)^1) (2^1) (by simpa only [pow_one,Nat.cast_ofNat] using hRate)
    grid pick hCover hη hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hBound] with N hN
  refine (measure_mono ?_).trans hN
  intro ω hω
  obtain ⟨y,hy,z,hz,hd,hη⟩ := hω
  exact ⟨⟨y,hy⟩,⟨z,hz⟩,hd,hη⟩

end HalfSpaceKPZ.Polymer

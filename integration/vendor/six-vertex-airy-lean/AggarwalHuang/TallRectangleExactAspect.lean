import AggarwalHuang.TallRectangleContinuum

/-!
# Exact aspect ratios for Sections 12.1 and 16.3

For arbitrary initial aspect ratios, the rounded reference count in
Theorem 12.4 gives a varying aspect ratio in Proposition 16.3.
For the characterization one can use a cofinal family on which
both counts are exact integer multiples of the base rank.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

@[irreducible] private def tallAspectRootExponent : ℕ := 2 ^ 4000

/-- The square root of the chosen aspect ratio. -/
@[irreducible] def tallExactAspectRoot (q : ℕ) : ℕ := q ^ tallAspectRootExponent

/-- Choose a square with exact roots at both scales in Theorem 12.4. -/
def tallExactAspect (q : ℕ) : ℝ := (tallExactAspectRoot q : ℝ)^2

theorem tallExactAspectRoot_pos {q : ℕ} (hq : 0 < q) : 0 < tallExactAspectRoot q := by
  unfold tallExactAspectRoot
  exact pow_pos hq _

theorem tallExactAspectRoot_eq_zero {q : ℕ} (hq : q = 0) : tallExactAspectRoot q = 0 := by
  have hExp : tallAspectRootExponent ≠ 0 := by
    unfold tallAspectRootExponent
    exact pow_ne_zero _ (by decide)
  unfold tallExactAspectRoot
  exact (pow_eq_zero_iff hExp).2 hq

theorem pow_le_tallExactAspectRoot {q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ 4000) :
    q^((2:ℕ)^n) ≤ tallExactAspectRoot q := by
  have hExp : (2:ℕ)^n ≤ tallAspectRootExponent := by
    unfold tallAspectRootExponent
    exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hn
  unfold tallExactAspectRoot
  exact pow_le_pow_right₀ hq hExp

theorem tallExactAspect_one_le {q : ℕ} (hq : 1 ≤ q) : 1 ≤ tallExactAspect q := by
  have hA : (1:ℝ) ≤ tallExactAspectRoot q :=
    by exact_mod_cast tallExactAspectRoot_pos hq
  unfold tallExactAspect
  simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hA 2

theorem tallExactAspect_ge {q : ℕ} (hq : 1 ≤ q) : (q:ℝ) ≤ tallExactAspect q := by
  have hRoot : q ≤ tallExactAspectRoot q := by
    unfold tallExactAspectRoot
    have hn : tallAspectRootExponent ≠ 0 := by
      unfold tallAspectRootExponent
      exact pow_ne_zero 4000 (by decide : (2 : ℕ) ≠ 0)
    exact le_self_pow hq hn
  have hRoot' : (1:ℝ) ≤ tallExactAspectRoot q := by
    exact_mod_cast tallExactAspectRoot_pos hq
  exact (by exact_mod_cast hRoot : (q:ℝ) ≤ tallExactAspectRoot q).trans
    (le_self_pow₀ hRoot' (by decide))

theorem tallExactAspect_mass (q : ℕ) :
    tallExactAspect q ^ (3/2:ℝ) = (tallExactAspectRoot q : ℝ)^3 := by
  unfold tallExactAspect
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    show (((2:ℕ):ℝ)*(3/2:ℝ))=3 by norm_num]
  exact Real.rpow_natCast (tallExactAspectRoot q:ℝ) 3

private theorem tallExactAspect_as_rpow (q : ℕ) :
    tallExactAspect q = (q:ℝ)^((2:ℝ)^4001) := by
  unfold tallExactAspect tallExactAspectRoot tallAspectRootExponent
  simp only [Nat.cast_pow]
  rw [← pow_mul, ← pow_succ]
  rw [← Real.rpow_natCast]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

private theorem tallExactAspect_rpow {q m d : ℕ} (h : d+m=4001) :
    tallExactAspect q ^ ((2:ℝ)^(-(m:ℤ))) = (q ^ ((2:ℕ)^d) : ℕ) := by
  have hP : ((2:ℝ)^4001)*((2:ℝ)^(-(m:ℤ))) = (2:ℝ)^d := by
    rw [← h,pow_add,zpow_neg,zpow_natCast,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  have hCast : (2:ℝ)^d = ((2:ℕ)^d:ℕ) := by exact_mod_cast (rfl : (2:ℕ)^d = (2:ℕ)^d)
  rw [tallExactAspect_as_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),hP,hCast,Real.rpow_natCast,
    Nat.cast_pow]

/-- The dimension of the free reference bridge is a fixed multiple of the base rank. -/
theorem tallExactAspect_referenceCount (q k : ℕ) :
    ⌈tallExactAspect q ^ ((2:ℝ)^(-(3000:ℤ))) * (k:ℝ)⌉₊ =
      q^((2:ℕ)^1001)*k := by
  have h := tallExactAspect_rpow (q := q) (m := 3000) (d := 1001) (by decide)
  change tallExactAspect q ^ ((2:ℝ)^(-(3000:ℤ))) = _ at h
  rw [h,← Nat.cast_mul,Nat.ceil_natCast]

theorem tallExactAspect_holderCount (q k : ℕ) :
    ⌈tallExactAspect q ^ ((2:ℝ)^(-(2000:ℤ))) * (k:ℝ)⌉₊ =
      q^((2:ℕ)^2001)*k := by
  have h := tallExactAspect_rpow (q := q) (m := 2000) (d := 2001) (by decide)
  change tallExactAspect q ^ ((2:ℝ)^(-(2000:ℤ))) = _ at h
  rw [h,← Nat.cast_mul,Nat.ceil_natCast]

/-- The smaller number of ranks controlled by the upper coupling. -/
theorem tallExactAspect_comparisonCount (q k : ℕ) :
    tallRectangleComparisonCount (tallExactAspect q) k = q^2*k := by
  unfold tallRectangleComparisonCount
  have h := tallExactAspect_rpow (q := q) (m := 4000) (d := 1) (by decide)
  change tallExactAspect q ^ ((2:ℝ)^(-(4000:ℤ))) = _ at h
  rw [h,← Nat.cast_mul,Nat.ceil_natCast]
  simp

/-- The effective aspect of the free reference is independent of the base rank. -/
def tallExactReferenceAspect (q : ℕ) : ℝ :=
  ((q^((2:ℕ)^1001):ℕ):ℝ)^(2/3:ℝ)

theorem tallExactReferenceAspect_mass (q : ℕ) :
    tallExactReferenceAspect q ^ (3/2:ℝ) = ((q^((2:ℕ)^1001):ℕ):ℝ) := by
  unfold tallExactReferenceAspect
  rw [← Real.rpow_mul (Nat.cast_nonneg _),show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one]

theorem tallExactReferenceAspect_one_le {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ tallExactReferenceAspect q := by
  unfold tallExactReferenceAspect
  apply Real.one_le_rpow _ (by norm_num)
  exact_mod_cast (one_le_pow₀ hq : 1 ≤ q^((2:ℕ)^1001))

theorem tallExactReferenceAspect_eq (q : ℕ) :
    tallExactReferenceAspect q =
      tallExactAspect q ^ (((2:ℝ)^(-(3000:ℤ)))*(2/3:ℝ)) := by
  have h := tallExactAspect_rpow (q := q) (m := 3000) (d := 1001) (by decide)
  change tallExactAspect q ^ ((2:ℝ)^(-(3000:ℤ))) = _ at h
  have hNonneg : 0 ≤ tallExactAspect q := sq_nonneg (tallExactAspectRoot q:ℝ)
  rw [tallExactReferenceAspect,← h,Real.rpow_mul hNonneg]

set_option linter.constructorNameAsVariable false in
/-- Any fixed lower bound on the effective aspect is achieved by a
corresponding fixed lower bound on the outer aspect. -/
theorem tallExactReferenceAspect_eventually_ge {C : ℝ} (hC : 0 < C) :
    ∃ D > 1, ∀ q : ℕ, D ≤ tallExactAspect q → C ≤ tallExactReferenceAspect q := by
  let s := ((2:ℝ)^(-(3000:ℤ)))*(2/3:ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨max 2 (C^s⁻¹),one_lt_two.trans_le (le_max_left _ _),fun q hq => ?_⟩
  rw [tallExactReferenceAspect_eq]
  change C ≤ (tallExactAspect q)^s
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _)
    ((le_max_right (2:ℝ) (C^s⁻¹)).trans hq) hs.le
  rw [← Real.rpow_mul hC.le,inv_mul_cancel₀ hs.ne',Real.rpow_one] at h
  exact h

/-- Proposition 16.1 restricted to the cofinal family of exact aspect ratios. -/
def HasExactTallRectangleAiryProfiles (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∀ R ≥ 1, ∃ C > 1,
    ∀ θ ∈ Ioo (0:ℝ) (1/2), θ < C⁻¹ →
    ∀ ϖ ∈ Ioo (0:ℝ) (1/2), ∀ q : ℕ, C+θ^(-((2:ℝ)^6000)) ≤ tallExactAspect q →
    ∀ᶠ k : ℕ in atTop,
      let N := (tallExactAspectRoot q)^3*k
      μ (boundaryTallRectangleEvent N k 4 B (tallExactAspect q) ∩
        onScaleGapEvent N (onScaleInterval k 4) R)ᶜ ≤ ENNReal.ofReal ϖ →
      LocalAiryProfileGood μ C θ ϖ k

theorem hasExactTallRectangleAiryProfiles_of_all {μ : Measure Ensemble}
    (hProfile : HasTallRectangleAiryProfiles μ) : HasExactTallRectangleAiryProfiles μ := by
  intro B hB R hR
  obtain ⟨C,hC,hProfile⟩ := hProfile B hB R hR
  refine ⟨C,hC,?_⟩
  intro θ hθ hθC ϖ hϖ q hQ
  have hq : 0 < q := by
    by_contra! h
    have h0 : q = 0 := Nat.eq_zero_of_le_zero h
    have hExp : (2 : ℝ)^4001 ≠ 0 := pow_ne_zero 4001 two_ne_zero
    rw [tallExactAspect_as_rpow, h0, Nat.cast_zero, Real.zero_rpow hExp] at hQ
    have hp : 0 < θ^(-((2:ℝ)^6000)) := Real.rpow_pos_of_pos hθ.1 _
    exact (not_lt_of_ge hQ) (add_pos (zero_lt_one.trans hC) hp)
  filter_upwards [hProfile θ hθ hθC ϖ hϖ (tallExactAspect q) hQ] with k hk
  let N : ℕ := (tallExactAspectRoot q)^3*k
  have hN : k ≤ N := Nat.le_mul_of_pos_left k (pow_pos (tallExactAspectRoot_pos hq) 3)
  have hCast : (N:ℝ) = (tallExactAspect q)^(3/2:ℝ)*(k:ℝ) := by
    unfold N
    rw [Nat.cast_mul, Nat.cast_pow, tallExactAspect_mass]
  exact hk N hN hCast

/-- The cofinal range of aspect ratios suffices for the local profile law. -/
theorem hasLocalAiryProfiles_of_exactTallRectangle {μ : Measure Ensemble}
    (hRect : HasFixedTallRectangleEstimates μ) (hProfile : HasExactTallRectangleAiryProfiles μ) :
    HasLocalAiryProfiles μ := by
  obtain ⟨B,hB,R,hR,L₀,hL₀,hRect⟩ := hRect
  obtain ⟨C,hC,hProfile⟩ := hProfile B hB.le R hR.le
  refine ⟨C,hC,?_⟩
  intro θ hθ hθC ϖ hϖ
  let Q := max L₀ (C+θ^(-((2:ℝ)^6000)))
  obtain ⟨q,hq⟩ := exists_nat_gt Q
  have hq₁ : 1 ≤ q := by
    have h := hL₀.trans_lt ((le_max_left _ _).trans_lt hq)
    exact Nat.le_of_lt (by exact_mod_cast h)
  have hL : Q ≤ tallExactAspect q := hq.le.trans (tallExactAspect_ge hq₁)
  filter_upwards [hRect (tallExactAspectRoot q) ((le_max_left _ _).trans hL) ϖ hϖ.1,
    hProfile θ hθ hθC ϖ hϖ q ((le_max_right _ _).trans hL)] with k hBTR hP
  exact hP hBTR

end

end AggarwalHuang

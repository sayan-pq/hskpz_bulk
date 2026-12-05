module

public import HalfSpaceKPZ.Polymer.PolymerWindowMean
public import HalfSpaceKPZ.Polymer.PolymerWindowLimit
import HalfSpaceKPZ.Polymer.SpatialGaussianTail
import HalfSpaceKPZ.Polymer.RobinGaussian
import HalfSpaceKPZ.Polymer.SimpleWalkGaussian

/-! # Uniform Gaussian annealed bounds for rounded spatial windows -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The annealed normalized partitions retain Gaussian decay throughout a
compact positive range of rescaled durations, uniformly in both spatial endpoints. -/
theorem integral_normalizedLogGammaPartition_le_gaussian (α : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (kind : WalkKind) (p q : EvenSite), time p ≤ time q →
      τ * N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T * N →
      walkSpatialDomain kind (position p) → walkSpatialDomain kind (position q) →
      (∫ ω, normalizedLogGammaPartition N kind α p q ω ∂environmentLaw (latticeTheta N)) ≤
        D * exp (-((position q - position p : ℤ) : ℝ)^2 / (4 * T * N)) := by
  let A := α - 1 / 2
  obtain ⟨G,hG,hfull⟩ := simpleWalkMass_le_gaussian
  obtain ⟨H,hH,hrobin⟩ := reflectedTiltedTransition_le_gaussian A hT
  let D := (2 * H + G) / sqrt τ
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  have hsqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsqrt.eventually_ge_atTop 1,
    hsqrt.eventually_ge_atTop (2 * (|A| + 1))] with N hN hN₁ hsize
  intro kind p q hpq hlow hhigh hi hj
  change 1 ≤ sqrt (N : ℝ) at hN₁
  change 2 * (|A| + 1) ≤ sqrt (N : ℝ) at hsize
  let n := stepCount p q
  let k : ℝ := ((position q - position p : ℤ) : ℝ)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn : 0 < n := by exact_mod_cast ((mul_pos hτ hNr).trans_le hlow)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hratio : sqrt (N : ℝ) / sqrt (n : ℝ) ≤ 1 / sqrt τ := by
    apply (div_le_div_iff₀ (sqrt_pos.2 hnr) (sqrt_pos.2 hτ)).2
    rw [one_mul, ← sqrt_mul hNr.le, mul_comm (N : ℝ)]
    exact sqrt_le_sqrt hlow
  have hexp : exp (-k^2 / (4 * n)) ≤ exp (-k^2 / (4 * T * N)) := by
    apply exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hbulk (hkind : kind ≠ .reflected)
      (hb : walkTransitionMass kind n (position p) (position q) ≤ G / sqrt n * exp (-k^2 / (4 * n))) :
      (∫ ω, normalizedLogGammaPartition N kind α p q ω ∂environmentLaw (latticeTheta N)) ≤
        D * exp (-k^2 / (4 * T * N)) := by
    rw [integral_normalizedLogGammaPartition_bulk hN₁ hkind α p q hpq]
    calc
      _ ≤ (sqrt (N : ℝ) / 2) * (G / sqrt n * exp (-k^2 / (4 * n))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (G / 2) * (sqrt (N : ℝ) / sqrt n) * exp (-k^2 / (4 * n)) := by ring
      _ ≤ (G / 2) * (1 / sqrt τ) * exp (-k^2 / (4 * T * N)) := by
        gcongr
      _ ≤ D * exp (-k^2 / (4 * T * N)) := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        dsimp [D]
        have hsτ := sqrt_pos.2 hτ
        rw [mul_one_div, div_le_div_iff_of_pos_right hsτ]
        linarith
  cases kind
  · apply hbulk (by intro h; cases h)
    rw [walkTransitionMass_full]
    exact hfull n hn _
  · apply hbulk (by intro h; cases h)
    have hi' := hi.resolve_left (by intro h; cases h)
    have hj' := hj.resolve_left (by intro h; cases h)
    rw [walkTransitionMass_killed_nonneg hi' hj']
    exact (sub_le_self _ (simpleWalkMass_nonneg _ _)).trans (hfull n hn _)
  · have hi' := hi.resolve_left (by intro h; cases h)
    have hj' := hj.resolve_left (by intro h; cases h)
    have hd : 0 < sqrt (N : ℝ) + A := by linarith [neg_abs_le A, abs_nonneg A]
    have hm₀ : 0 ≤ walkDiffusiveTilt α N := div_nonneg (sqrt_nonneg _) hd.le
    have hm : walkDiffusiveTilt α N ≤ 2 := by
      change sqrt (N : ℝ) / (sqrt (N : ℝ) + A) ≤ 2
      exact (div_le_iff₀ hd).2 (by linarith [neg_abs_le A])
    have hc : (if position q = 0 then walkDiffusiveTilt α N else 1) ≤ 2 := by
      split_ifs <;> linarith
    have hc₀ : 0 ≤ (if position q = 0 then walkDiffusiveTilt α N else 1) := by
      split_ifs <;> positivity
    have hE : robinEndpointFactor N q ≤ sqrt N := by
      unfold robinEndpointFactor
      split_ifs <;> linarith [sqrt_nonneg (N : ℝ)]
    have hE₀ : 0 ≤ robinEndpointFactor N q := by
      unfold robinEndpointFactor
      split_ifs <;> positivity
    have hr := hrobin N n hN (by linarith) hn hhigh _ _ hi' hj'
    change reflectedTiltedTransition (walkDiffusiveTilt α N) n (position p) (position q) ≤
      H / sqrt n * exp (-k^2 / (4 * n)) at hr
    rw [integral_normalizedLogGammaPartition_robin hN hsize p q hpq]
    calc
      _ ≤ sqrt (N : ℝ) * (H / sqrt n * exp (-k^2 / (4 * n))) * 2 := by
        have hR₀ := reflectedTiltedTransition_nonneg hm₀ n (position p) (position q)
        exact mul_le_mul (mul_le_mul hE hr hR₀ (sqrt_nonneg _)) hc hc₀ (by positivity)
      _ = (2 * H) * (sqrt (N : ℝ) / sqrt n) * exp (-k^2 / (4 * n)) := by ring
      _ ≤ (2 * H) * (1 / sqrt τ) * exp (-k^2 / (4 * T * N)) := by gcongr
      _ ≤ D * exp (-k^2 / (4 * T * N)) := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        dsimp [D]
        rw [mul_one_div, div_le_div_iff_of_pos_right (sqrt_pos.2 hτ)]
        linarith

private theorem roundEvenSpace_error (N : ℕ) (hN : 1 ≤ sqrt (N : ℝ)) (x s : ℝ) :
    x - 2 ≤ (position (approximateEvenSite N (x,s)) : ℝ) / sqrt (N : ℝ) ∧
    (position (approximateEvenSite N (x,s)) : ℝ) / sqrt (N : ℝ) ≤ x := by
  have hs : 0 < sqrt (N : ℝ) := by linarith
  rw [position_approximateEvenSite]
  push_cast
  constructor
  · apply (le_div_iff₀ hs).mpr
    rw [sub_mul]
    linarith [Int.lt_floor_add_one (x * sqrt (N : ℝ) / 2)]
  · apply (div_le_iff₀ hs).mpr
    linarith [Int.floor_le (x * sqrt (N : ℝ) / 2)]

/-- The same Gaussian envelope holds in the continuum spatial coordinates of
the rounding. Its constants are independent of both rounded endpoints. -/
theorem integral_roundedLogGammaPartition_le_gaussian (α : ℝ) {s t : ℝ} (hst : s < t) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (x y : ℝ),
      walkSpatialDomain kind x → walkSpatialDomain kind y →
      (∫ ω, normalizedLogGammaPartition N kind α (approximateEvenSite N (x,s))
        (approximateEvenSite N (y,t)) ω ∂environmentLaw (latticeTheta N)) ≤ D * exp (-c * (y-x)^2) := by
  let T := t - s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  obtain ⟨D,hD,hbound⟩ := integral_normalizedLogGammaPartition_le_gaussian α
    (show 0 < (t-s)/2 by linarith) hT
  let p (N : ℕ) (x : ℝ) := approximateEvenSite N (x,s)
  let q (N : ℕ) (y : ℝ) := approximateEvenSite N (y,t)
  have hsqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨D * exp (1/T),1/(8*T),by positivity,by positivity,?_⟩
  filter_upwards [hbound,eventually_rounded_duration_window hst,hsqrt.eventually_ge_atTop 1] with N hd hwin hN
  intro kind x y hx hy
  let X := (position (p N x) : ℝ) / sqrt (N : ℝ)
  let Y := (position (q N y) : ℝ) / sqrt (N : ℝ)
  have hs : 0 < sqrt (N : ℝ) := by
    change 1 ≤ sqrt (N : ℝ) at hN
    linarith
  have hNr : 0 < (N : ℝ) := sqrt_pos.mp hs
  obtain ⟨htime,hlow,hhigh⟩ := hwin x y
  have hh := hd kind (p N x) (q N y) htime hlow hhigh
    (walkSpatialDomain_approximateEvenSite kind N x s hx)
    (walkSpatialDomain_approximateEvenSite kind N y t hy)
  have hX : x - 2 ≤ X ∧ X ≤ x := roundEvenSpace_error N hN x s
  have hY : y - 2 ≤ Y ∧ Y ≤ y := roundEvenSpace_error N hN y t
  have he : (y-x-(Y-X))^2 ≤ 4 := by
    have h₁ : 0 ≤ 2 - (y-x-(Y-X)) := by linarith [hX.1,hX.2,hY.1,hY.2]
    have h₂ : 0 ≤ 2 + (y-x-(Y-X)) := by linarith [hX.1,hX.2,hY.1,hY.2]
    nlinarith [mul_nonneg h₁ h₂]
  have hsq : (y-x)^2 / 2 ≤ (Y-X)^2 + 4 := by
    nlinarith [sq_nonneg ((Y-X) - (y-x-(Y-X)))]
  have hr : ((position (q N y) - position (p N x) : ℤ) : ℝ)^2 / (4*T*N) =
      (Y-X)^2 / (4*T) := by
    push_cast
    dsimp only [Y,X]
    rw [← sub_div,div_pow,Real.sq_sqrt hNr.le]
    ring_nf
  refine hh.trans ?_
  rw [neg_div,hr,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hD.le
  have hk := div_le_div_of_nonneg_right hsq (show 0 ≤ 4*T by positivity)
  field_simp at hk ⊢
  linarith

/-- Spatial tails at a varying initial or terminal point have vanishing
annealed mean uniformly over the diffusive rows. The remaining endpoint is
fixed and the weight may grow exponentially in the varying coordinate. -/
theorem exists_roundedLogGammaPartition_weighted_tail (kind : WalkKind) (α y drift : ℝ)
    (hy : walkSpatialDomain kind y) {s t : ℝ} (hst : s < t) (varyStart : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ N : ℕ in atTop, ∀ L ≥ R,
      let F (ω : Environment) := ∫ x in Ioi L, exp (drift*x) *
        normalizedLogGammaPartition N kind α
          (approximateEvenSite N (if varyStart then x else y,s))
          (approximateEvenSite N (if varyStart then y else x,t)) ω
      Integrable F (environmentLaw (latticeTheta N)) ∧
        (∫ ω, ‖F ω‖ ∂environmentLaw (latticeTheta N)) ≤ ε := by
  obtain ⟨D,c,hD,hc,hGauss⟩ := integral_roundedLogGammaPartition_le_gaussian α hst
  obtain ⟨R,hR,hTail⟩ := exists_weighted_tail_bound_of_gaussian_mean D c y drift hc hD.le hε
  obtain ⟨K,_,hK⟩ := normalizedLogGammaPartition_moments_uniform α
    (show 0 < (t-s)/2 by linarith) (show 0 < t-s+1 by linarith)
  have hθ : ∀ᶠ N : ℕ in atTop, 0 < latticeTheta N + α := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (-α)]
      with N hN
    change -α < sqrt (N : ℝ) at hN
    unfold latticeTheta
    linarith
  let a (x : ℝ) := if varyStart then x else y
  let b (x : ℝ) := if varyStart then y else x
  have ha : Measurable a := by cases varyStart <;> first | exact measurable_id | exact measurable_const
  have hb : Measurable b := by cases varyStart <;> first | exact measurable_id | exact measurable_const
  have hdom (x : ℝ) (hx : R < x) : walkSpatialDomain kind (a x) ∧ walkSpatialDomain kind (b x) := by
    have hx' : walkSpatialDomain kind x := Or.inr (hR.trans hx.le)
    cases varyStart
    · exact ⟨hy,hx'⟩
    · exact ⟨hx',hy⟩
  refine ⟨R,hR,?_⟩
  filter_upwards [hGauss,hK,hθ,eventually_rounded_duration_window hst] with N hGN hKN hθN htime
  let p (x : ℝ) := approximateEvenSite N (a x,s)
  let q (x : ℝ) := approximateEvenSite N (b x,t)
  let μ := environmentLaw (latticeTheta N)
  let F x := normalizedLogGammaPartition N kind α (p x) (q x)
  have hFm : Measurable (Function.uncurry F) :=
    measurable_rounded_partition N kind α s t (x := a) (y := b) ha hb
  have hFi (x : ℝ) (hx : R < x) : Integrable (F x) μ := by
    obtain ⟨ht,hl,hu⟩ := htime (a x) (b x)
    have hlat : walkSpatialDomain kind (position (p x)) ∧ walkSpatialDomain kind (position (q x)) :=
      ⟨walkSpatialDomain_approximateEvenSite kind N _ _ (hdom x hx).1,
       walkSpatialDomain_approximateEvenSite kind N _ _ (hdom x hx).2⟩
    have hdom' (hk : kind = .reflected) : 0 ≤ position (p x) ∧ 0 ≤ position (q x) := by
      simpa [p,q,hk,walkSpatialDomain] using hlat
    have hI := (hKN kind (p x) (q x) ht hl hu hdom').1
    have hLp := (memLp_two_iff_integrable_sq_norm
      (measurable_normalizedLogGammaPartition N kind α (p x) (q x)).aestronglyMeasurable).mpr hI
    exact hLp.integrable (by norm_num)
  have hpos (x : ℝ) (_ : R < x) : ∀ᵐ ω ∂μ, 0 ≤ F x ω := by
    filter_upwards [normalizedLogGammaPartition_order hθN le_rfl (p x) (q x)] with ω hω
    cases kind
    · exact hω.1.trans hω.2.1
    · exact hω.1
    · exact hω.1.trans hω.2.2.1
  have hmean (x : ℝ) (hx : R < x) : (∫ ω, F x ω ∂μ) ≤ D * exp (-c*(x-y)^2) := by
    have h := hGN kind (a x) (b x) (hdom x hx).1 (hdom x hx).2
    cases varyStart
    · exact h
    · rw [show (x-y)^2 = (y-x)^2 by ring]
      exact h
  exact hTail μ F hFm hFi hpos hmean

end HalfSpaceKPZ.Polymer

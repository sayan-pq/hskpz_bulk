module

public import HalfSpaceKPZ.Probability.BrownianSoftBlockMidpointLowWall
import HalfSpaceKPZ.Probability.BrownianSoftBridgeLowWall
import HalfSpaceKPZ.Probability.GaussianMoment

/-! # Uniform long-window low-wall comparison for scaled Gibbs blocks -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem gaussianReal_centered_mass_Icc_sqrt {v : ℝ≥0} (hv : 0 < v) :
    gaussianReal 0 v (Icc (-√(v:ℝ)) (√(v:ℝ))) = gaussianReal 0 1 (Icc (-1) 1) := by
  have h₀ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := gaussianReal_const_mul h₀ (√(v:ℝ))
  have hV : NNReal.mk ((√(v:ℝ))^2) (sq_nonneg _) = v :=
    NNReal.eq (sq_sqrt v.coe_nonneg)
  rw [hV,mul_one,mul_zero] at h
  have hMap : (gaussianReal 0 1).map (fun x : ℝ ↦ √(v:ℝ)*x) = gaussianReal 0 v := h.map_eq
  rw [← hMap,Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  have hs : 0 < √(v:ℝ) := sqrt_pos.mpr hv
  change (-√(v:ℝ) ≤ √(v:ℝ)*x ∧ √(v:ℝ)*x ≤ √(v:ℝ)) ↔ -1 ≤ x ∧ x ≤ 1
  rw [show -√(v:ℝ) = √(v:ℝ)*(-1) by ring]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨(mul_le_mul_iff_right₀ hs).mp h₁,(mul_le_mul_iff_right₀ hs).mp (h₂.trans_eq (mul_one _).symm)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨mul_le_mul_of_nonneg_left h₁ hs.le,(mul_le_mul_of_nonneg_left h₂ hs.le).trans_eq (mul_one _)⟩

/-- The common-midpoint comparison uses this Gaussian fourth-moment bound
uniformly in the finite block size. -/
def scaledBlockLowWallTail (T : ℝ≥0) : ℝ≥0∞ :=
  (ENNReal.ofReal (exp (-1))*gaussianReal 0 1 (Icc (-1) 1))⁻¹ *
    ENNReal.ofReal (((8*√2)^4*gaussianFourthMoment/16) / (T:ℝ)^6)

theorem tendsto_scaledBlockLowWallTail : Tendsto scaledBlockLowWallTail atTop (𝓝 0) := by
  have hBin : 0 < gaussianReal 0 1 (Icc (-1) 1) := by
    by_contra! h
    have hVol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (le_antisymm h bot_le :
      gaussianReal 0 1 (Icc (-1) 1) = 0)
    norm_num [Real.volume_Icc] at hVol
  have hConst : (ENNReal.ofReal (exp (-1))*gaussianReal 0 1 (Icc (-1) 1))⁻¹ ≠ ∞ := by
    simpa using mul_ne_zero (show ENNReal.ofReal (exp (-1)) ≠ 0 by positivity) (ne_of_gt hBin)
  have hT : Tendsto (fun T : ℝ≥0 ↦ (T:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hDecay : Tendsto (fun T : ℝ≥0 ↦ ((8*√2)^4*gaussianFourthMoment/16)/(T:ℝ)^6) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp hT))
  have hReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDecay
  unfold scaledBlockLowWallTail
  simpa only [ENNReal.ofReal_zero, mul_zero,Function.comp_def] using
    ENNReal.Tendsto.const_mul hReal (Or.inr hConst)

private theorem gaussianReal_commonMidpoint_tail_le (m : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    gaussianReal 0 ((T/4)/((m:ℝ≥0)+1)) (Ici ((T:ℝ)^2/(8*√2))) ≤
      ENNReal.ofReal (((8*√2)^4*gaussianFourthMoment/16)/(T:ℝ)^6) := by
  let v := (T/4)/((m:ℝ≥0)+1)
  let R := (T:ℝ)^2/(8*√2)
  have hT' : 0 < (T:ℝ) := hT
  have hs : 0 < √(2:ℝ) := by positivity
  have hR : 0 < R := by unfold R; positivity
  have hXV : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id,Measure.map_id⟩
  refine (measure_mono (s := Ici R) (t := {x : ℝ | R ≤ |id x|}) (fun x hx ↦
    (show R ≤ x from hx).trans (le_abs_self x))).trans
      ((measure_abs_ge_of_hasLaw_gaussianReal hXV hR).trans (ENNReal.ofReal_le_ofReal ?_))
  have hv : (v:ℝ) ≤ (T:ℝ)/4 := by
    change ((T:ℝ)/4)/((m:ℝ)+1) ≤ (T:ℝ)/4
    exact div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) m])
  calc
    _ ≤ ((T:ℝ)/4)^2*gaussianFourthMoment/R^4 := by
      gcongr
      exact gaussianFourthMoment_nonneg
    _ = _ := by unfold R; field_simp; ring

/-- On a uniformly low wall, a tightly bounded finite prefix is unlikely
to rise by a quadratic amount above the chord joining its mean pins. -/
theorem eventually_brownianSoftNearestLowerCompactKernel_blockCommonMidpointRise_le
    (m : ℕ) {T : ℝ≥0} (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ (p : BrownianCompactOneLowerParameters m T),
      |(gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2| ≤ M →
      (∀ s, p.2 s ≤ -(3*M+√2*√(((T/4)/((m:ℝ≥0)+1):ℝ≥0):ℝ)+1)) →
      ∀ {S : Set (Fin (m+1) → C(Iic T,ℝ))}, MeasurableSet S →
      (∀ q ∈ S, ∀ i s, |q i s| ≤ M) →
      (∀ q ∈ S, (gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2+(T:ℝ)^2/8 ≤
        gaussianVectorMean m (fun i ↦ q i ⟨T/2,(div_lt_self hT (by norm_num)).le⟩)) →
      brownianSoftNearestLowerCompactKernel m (√2) hT
        (scaledPrefactorExponentialBridgeHamiltonian 2 c) p S ≤ scaledBlockLowWallTail T := by
  let v : ℝ≥0 := (T/4)/((m:ℝ≥0)+1)
  let R : ℝ := (T:ℝ)^2/(8*√2)
  have hV : 0 < v := by unfold v; positivity
  have hs : 0 < √(2:ℝ) := by positivity
  have hR : √2*R = (T:ℝ)^2/8 := by unfold R; field_simp
  filter_upwards [eventually_interaction_ge_exp_neg_one (T := T) (by norm_num : 0 ≤ (2:ℝ))] with c hLow
  intro p hPin hWall S mS hCap hRise
  have h := brownianSoftNearestLowerCompactKernel_commonMidpointRise_le_of_lowWall m hs hT
    (scaledPrefactorExponentialBridgeHamiltonian 2 c)
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c) hM
    (sqrt_pos.mpr (show 0 < (v:ℝ) from hV))
    (R := R) (by positivity) ENNReal.ofReal_ne_top hLow p hPin hWall mS hCap
    (by simpa only [hR] using hRise)
  refine h.trans ?_
  unfold scaledBlockLowWallTail
  rw [gaussianReal_centered_mass_Icc_sqrt hV]
  exact mul_le_mul' le_rfl (gaussianReal_commonMidpoint_tail_le m hT)

end HalfSpaceKPZ

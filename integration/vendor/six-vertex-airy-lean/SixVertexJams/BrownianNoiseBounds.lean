import SixVertexJams.DyadicBrownianLaw
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Almost-sure bounds for midpoint noise

The fourth moment of the standard normal controls the unions at each
dyadic level. The level failures are summable under the Gaussian product.
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

def levelNoiseBound (n : ℕ) : ℝ := (4 / 3 : ℝ) ^ n

def normalFourthMoment : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (4 : ℕ)) ∂gaussianReal 0 1

theorem normalFourthMoment_ne_top : normalFourthMoment ≠ ∞ := by
  have hp : MemLp (id : ℝ → ℝ) (4 : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal (4 : ℝ≥0)
  have hi := hp.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  have hfin := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hfin
  have h : normalFourthMoment < ∞ := by
    simpa only [normalFourthMoment, id_eq, Real.norm_eq_abs, Real.enorm_eq_ofReal (pow_nonneg (abs_nonneg _) _)] using hfin
  exact h.ne

theorem gaussian_tail_level (n : ℕ) :
    gaussianReal 0 1 {x : ℝ | levelNoiseBound n < |x|} ≤
      normalFourthMoment * ((ENNReal.ofReal (3 / 4 : ℝ)) ^ (4 : ℕ)) ^ n := by
  let c : ℝ := (3 / 4 : ℝ) ^ n
  have hc : 0 < c := by dsimp [c]; positivity
  have hprod : c * levelNoiseBound n = 1 := by
    dsimp [c, levelNoiseBound]
    rw [← mul_pow]
    norm_num
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (c ^ (4 : ℕ)) * ENNReal.ofReal (|x| ^ (4 : ℕ))) := by
    fun_prop
  have h := meas_le_lintegral₀ (μ := gaussianReal 0 1) hmeas.aemeasurable
    (s := {x : ℝ | levelNoiseBound n < |x|}) (fun x hx => by
      have hle : 1 ≤ c * |x| := hprod ▸ mul_le_mul_of_nonneg_left hx.le hc.le
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c ^ (4 : ℕ)), ← mul_pow, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using pow_le_pow_left₀ zero_le_one hle 4))
  rw [lintegral_const_mul _ (by fun_prop)] at h
  have he : ENNReal.ofReal (c ^ (4 : ℕ)) = (ENNReal.ofReal (3 / 4 : ℝ) ^ (4 : ℕ)) ^ n := by
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ c)]
    dsimp [c]
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4), ← pow_mul, Nat.mul_comm n, pow_mul]
  rw [he, mul_comm] at h
  exact h

def normalLevelFailure (n : ℕ) : Set NoiseSpace :=
  ⋃ j : Fin (2 ^ n), {ω | levelNoiseBound n < |ω (freshIndex n j)|}

private theorem normalProduct_normalLevelFailure_le (n : ℕ) :
    normalProduct (normalLevelFailure n) ≤
      normalFourthMoment * (2 * (ENNReal.ofReal (3 / 4 : ℝ)) ^ (4 : ℕ)) ^ n := by
  have hL (j : Fin (2 ^ n)) :
      normalProduct {ω : NoiseSpace | levelNoiseBound n < |ω (freshIndex n j)|} ≤
        normalFourthMoment * (ENNReal.ofReal (3 / 4 : ℝ) ^ (4 : ℕ)) ^ n := by
    let X : NoiseSpace → ℝ := fun ω => ω (freshIndex n j)
    let E := {x : ℝ | levelNoiseBound n < |x|}
    have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
    change normalProduct (X ⁻¹' E) ≤ _
    rw [← Measure.map_apply (measurable_noise_coordinate _) hE, noise_coordinate_law]
    exact gaussian_tail_level n
  unfold normalLevelFailure
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hL j).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_pow]
  rw [mul_left_comm (2 ^ n), mul_comm (2 ^ n)]

theorem ae_eventually_levelNoiseBound :
    ∀ᵐ ω ∂normalProduct, ∀ᶠ n in atTop, ∀ j : Fin (2 ^ n), |ω (freshIndex n j)| ≤ levelNoiseBound n := by
  let r : ℝ≥0∞ := 2 * (ENNReal.ofReal (3 / 4 : ℝ)) ^ (4 : ℕ)
  have hr : r < 1 := by
    dsimp [r]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 (by norm_num)
  have hs : (∑' n, normalProduct (normalLevelFailure n)) ≠ ∞ := by
    have hle := ENNReal.tsum_le_tsum normalProduct_normalLevelFailure_le
    refine ne_top_of_le_ne_top ?_ hle
    change (∑' n : ℕ, normalFourthMoment * r ^ n) ≠ ∞
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top normalFourthMoment_ne_top ((tsum_geometric_lt_top).2 hr).ne
  filter_upwards [ae_eventually_notMem (μ := normalProduct) hs] with ω hω
  filter_upwards [hω] with n hn j
  by_contra! hbad
  exact hn (mem_iUnion.mpr ⟨j, hbad⟩)

end

end SixVertexJams.Brownian

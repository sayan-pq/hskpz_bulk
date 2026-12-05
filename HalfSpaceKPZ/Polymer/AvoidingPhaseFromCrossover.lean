module

public import HalfSpaceKPZ.Polymer.QuenchedConfinementFromCrossover
public import HalfSpaceKPZ.Polymer.AvoidingPhaseLimit

/-! # The avoiding limit from the exact finite-time Laplace identity -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- In the full moving-duration setting of (5.16), the exact finite-time
full-space Laplace law suffices for the avoiding Tracy–Widom limit. -/
theorem tendstoInDistribution_avoiding_of_crossoverLaw
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (T β t : ℕ → ℝ) {t₀ : ℝ}
    (hT₀ : ∀ N, 0 < T N) (hβ₀ : ∀ N, 0 < β N) (htPos : ∀ N, 0 < t N) (ht₀ : 0 < t₀)
    (hT : Tendsto T atTop atTop) (hβ : Tendsto β atTop atTop) (ht : Tendsto t atTop (𝓝 t₀)) :
    let d (N : ℕ) := β N*(T N)^(2/3:ℝ)
    let u (N : ℕ) := T N*t N
    let hd (N : ℕ) : 0 ≤ d N := (mul_pos (hβ₀ N) (rpow_pos_of_pos (hT₀ N) _)).le
    let hu (N : ℕ) : 0 < u N := mul_pos (hT₀ N) (htPos N)
    TendstoInDistribution (fun N ω ↦
      (log (D.kernel ⟨((d N,0),(d N,u N)),hd N,hd N,hu N⟩ ω)+u N/24)/(T N)^(1/3:ℝ))
      atTop (fun z : ℝ ↦ z*(t₀/2)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  intro d u hd hu
  have hd₀ (N : ℕ) : 0 < d N := mul_pos (hβ₀ N) (rpow_pos_of_pos (hT₀ N) _)
  have hU : Tendsto u atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hT.const_mul_atTop (half_pos ht₀))
    filter_upwards [ht.eventually_const_lt (show t₀/2 < t₀ by linarith)] with N hN
    exact (mul_le_mul_of_nonneg_right hN.le (hT₀ N).le).trans_eq (mul_comm _ _)
  let a (N : ℕ) : SpaceTime := (d N,0)
  let b (N : ℕ) : SpaceTime := (d N,u N)
  choose P hMarkov hP hS using fun N ↦ exists_quenchedContinuousBridge F mF (a N) (b N) (hu N)
  let _ (N : ℕ) := hMarkov N
  have hTight := isTightMeasureSet_bridgeSupDisplacement_of_crossoverLaw F mF hLaw d (fun _ ↦ 0) u hu
    (by simpa only [sub_zero] using hU) P hP hS
  have hRatio : Tendsto (fun N ↦ d N/(u N)^(2/3:ℝ)) atTop atTop := by
    have hUpper (N : ℕ) : d N/(u N)^(2/3:ℝ) = β N/(t N)^(2/3:ℝ) := by
      dsimp only [d,u]
      rw [mul_rpow (hT₀ N).le (htPos N).le,mul_comm ((T N)^(2/3:ℝ)),
        mul_div_mul_right _ _ (rpow_pos_of_pos (hT₀ N) _).ne']
    simp_rw [hUpper]
    have hr : 0 < (t₀+1)^(2/3:ℝ) := rpow_pos_of_pos (by positivity) _
    refine tendsto_atTop_mono' _ ?_ (hβ.atTop_div_const hr)
    filter_upwards [ht.eventually_lt_const (show t₀ < t₀+1 by linarith)] with N hN
    exact div_le_div_of_nonneg_left (hβ₀ N).le (rpow_pos_of_pos (htPos N) _)
      (rpow_le_rpow (htPos N).le hN.le (by norm_num))
  have hConf := tendstoInMeasure_bridge_positive_of_sup_tight a b hu P d (fun N ↦ (u N)^(2/3:ℝ))
    (fun N ↦ rpow_pos_of_pos (hu N) _) hRatio (by simpa only [sub_zero,a,b] using hTight)
  have hFull := tendstoInDistribution_fullSHE_origin_of_crossoverLaw F mF hLaw u hu hU
  have hResult := tendstoInDistribution_avoiding_of_confinement (fun z : ℝ ↦ z/(2:ℝ)^(1/3:ℝ))
    T t d hT₀ hT htPos ht hd₀ D F mD mF P hP hS hConf hFull
  refine hResult.congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun z ↦ ?_)
  rw [div_rpow ht₀.le (by norm_num : (0:ℝ) ≤ 2)]
  ring

end HalfSpaceKPZ.Polymer

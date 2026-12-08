import AggarwalHuang.BridgeLowerCut
import AggarwalHuang.BridgeWallLower
import AggarwalHuang.SemicircleComparison

/-!
# The lower comparison on the symmetric critical subinterval
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem physicalTime_mem_Icc {a b : ℝ} (hab : a ≤ b) (u : UnitTime) :
    physicalTime a b u ∈ Icc a b := by
  rw [physicalTime_apply]
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) u.property.1
  have h₂ := mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr hab)
  constructor <;> linarith

/-- Turn the smooth approximation to the physical floor into a unit
wall, without requiring the approximating function outside the cut. -/
def normalizedSmoothWall {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ)
    (hC : ContinuousOn h (Icc (-T) T)) (δ d : ℝ) : UnitPath :=
  ⟨fun v => (h (physicalTime (-T) T v)-δ)/d,
    ((hC.comp_continuous (physicalTime (-T) T).continuous
      (fun v => physicalTime_mem_Icc (by linarith) v)).sub continuous_const).div_const _⟩

def normalizedSemicircleWall (T C η d : ℝ) : UnitPath :=
  ⟨fun v => (semicircleWall T C (physicalTime (-T) T v)-η)/d, by
    have h : Continuous (semicircleWall T C) := by unfold semicircleWall; fun_prop
    exact ((h.comp (physicalTime (-T) T).continuous).sub continuous_const).div_const _⟩

theorem normalizedSmoothWall_sub_semicircle_midpoint {T C δ d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hδ : 0 ≤ δ) (hC : 2+Real.sqrt 2*δ ≤ C)
    {h : ℝ → ℝ} (hCont : ContinuousOn h (Icc (-T) T))
    (hDeriv : ∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ h s ∧
      DifferentiableAt ℝ (deriv h) s ∧ |deriv (deriv h) s+Real.sqrt 2| ≤ δ)
    (η : ℝ) (u v w : UnitTime) (hw : (w:ℝ) = ((u:ℝ)+(v:ℝ))/2) :
    let F := normalizedSmoothWall hT h hCont δ d
    let G := normalizedSemicircleWall T C η d
    F w-G w ≤ ((F u-G u)+(F v-G v))/2 := by
  intro F G
  have hConc := concaveOn_semicircleWall_sub (h := h) hδ hC hCont
    (fun s hs => (hDeriv s hs).1) (fun s hs => (hDeriv s hs).2.1) (fun s hs => by
      have h := (abs_le.mp (hDeriv s hs).2.2).1
      linarith)
  let t := physicalTime (-T) T
  have htu := physicalTime_mem_Icc (a := -T) (b := T) (by linarith) u
  have htv := physicalTime_mem_Icc (a := -T) (b := T) (by linarith) v
  have hMid : (1/2:ℝ) • t u + (1/2:ℝ) • t v = t w := by
    simp only [t,physicalTime_apply,hw,smul_eq_mul]
    ring
  have hI := hConc.2 htu htv (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2 = 1)
  change (1/2:ℝ) • (semicircleWall T C (t u)-h (t u)) +
      (1/2:ℝ) • (semicircleWall T C (t v)-h (t v)) ≤
    (semicircleWall T C ((1/2:ℝ) • t u+(1/2:ℝ) • t v)-
      h ((1/2:ℝ) • t u+(1/2:ℝ) • t v)) at hI
  rw [hMid] at hI
  simp only [smul_eq_mul] at hI
  change (h (t w)-δ)/d-(semicircleWall T C (t w)-η)/d ≤
    (((h (t u)-δ)/d-(semicircleWall T C (t u)-η)/d)+
      ((h (t v)-δ)/d-(semicircleWall T C (t v)-η)/d))/2
  field_simp [hd.ne']
  nlinarith only [hI]

/-- Positivity of the full bridge acceptance follows from its normalized
law being a probability. -/
theorem blockBridgeMeasure_acceptance_pos_of_isProbability
    {m : ℕ} {a b : ℝ} {L : Ensemble}
    (hProb : IsProbabilityMeasure (avoidanceBlockMeasure 1 a b 0 m L)) :
    0 < blockBridgeMeasure 1 a b 0 m L {p | AcceptsBlock a b 0 m L p} := by
  by_contra! h
  have hZero := nonpos_iff_eq_zero.mp h
  have he := hProb.measure_univ
  rw [avoidanceBlockMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    hZero,mul_zero] at he
  exact zero_ne_one he

theorem eventually_criticalLowerWindow {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4))
    (hMin : ∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) (t : ℝ) :
    ∀ᶠ m in atTop, let T := criticalRadius m (δ m)
      t ∈ Ioo (-T) T ∧ T < criticalRight m := by
  have hCount : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hTime : Tendsto criticalTimeScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hCount
  filter_upwards [hTime.eventually_gt_atTop |t|,eventually_ge_atTop (2^(20:ℕ))] with m hm hM
  intro T
  have hn : 1 < criticalCount m := by
    have hm' : 0 < m := by omega
    have hReal : (0:ℝ) < m := by exact_mod_cast hm'
    unfold criticalCount
    linarith
  have hT : criticalTimeScale m ≤ T :=
    (le_div_iff₀ (hδ m).1).mpr (mul_le_of_le_one_right (criticalTimeScale_pos m).le
      ((hδ m).2.trans (by norm_num)).le)
  have h1 : T ≤ criticalCount m^(1/2:ℝ) := criticalRadius_le_count_sqrt (hMin m hM)
  have h2 : criticalCount m^(1/2:ℝ) < criticalRight m := by
    unfold criticalRight
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)
  exact ⟨abs_lt.mp (hm.trans_le hT),h1.trans_lt h2⟩

end

end AggarwalHuang

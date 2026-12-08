import AggarwalHuang.HermiteSaddleBound
import SixVertexJams.AiryDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The normalized Hermite saddle integral converges to Airy
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open SixVertexJams.Airy
open scoped Topology Interval

noncomputable section

def hermiteLocalIntegrand (h u v : ℝ) : ℂ :=
  Complex.exp (hermiteSaddlePhase h u v / (h:ℂ)^3)

def hermiteLocalIntegral (h u : ℝ) : ℂ :=
  ∫ v in (-Real.pi/h)..(Real.pi/h), hermiteLocalIntegrand h u v

private theorem continuous_hermiteLocalIntegrand (h u : ℝ) :
    Continuous (hermiteLocalIntegrand h u) := by
  unfold hermiteLocalIntegrand hermiteSaddlePhase
  fun_prop

private theorem integrable_hermiteSaddle_envelope (u : ℝ) :
    Integrable (fun v : ℝ => Real.exp (3+|u| - v^2/Real.pi^2)) := by
  have hπ : 0 < Real.pi^2 := pow_pos Real.pi_pos _
  have hI := (integrable_exp_neg_mul_sq (inv_pos.mpr hπ)).const_mul (Real.exp (3+|u|))
  convert hI using 1
  funext v
  rw [← Real.exp_add]
  congr 1
  ring


private theorem abs_mul_eventually_small {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {h u : α → ℝ} {x : ℝ}
    (hh : Tendsto h l (𝓝 (0:ℝ))) (hu : Tendsto u l (𝓝 x)) :
    ∀ᶠ a in l, |u a| *h a ≤ 1 := by
  have hT := ((continuous_abs.tendsto x).comp hu).mul hh
  have hT' : Tendsto (fun a => |u a| *h a) l (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,mul_zero] using hT
  exact hT'.eventually_le_const zero_lt_one

/-- Dominated convergence on the expanding contour, using the cubic
local expansion and a Gaussian bound on its entire rescaled arc. -/
theorem tendsto_hermiteLocalIntegral_moving {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {h u : α → ℝ} {x : ℝ}
    (hh : Tendsto h l (𝓝[>] (0:ℝ))) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun a => hermiteLocalIntegral (h a) (u a)) l
      (𝓝 (∫ v : ℝ, airyVertical x 1 (-v))) := by
  let g (a : α) := (Ioc (-Real.pi/h a) (Real.pi/h a)).indicator (hermiteLocalIntegrand (h a) (u a))
  let M := |x|+1
  have hPos : ∀ᶠ a in l, 0 < h a :=
    hh.eventually (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioi 0)
  have hH : Tendsto h l (𝓝 (0:ℝ)) := hh.mono_right nhdsWithin_le_nhds
  have hSmall : ∀ᶠ a in l, h a ≤ 1/2 ∧ |u a| *h a ≤ 1 ∧ |u a| ≤ M :=
    (hH.eventually_le_const (by norm_num)).and ((abs_mul_eventually_small hH hu).and
      (((continuous_abs.tendsto x).comp hu).eventually_le_const (lt_add_one _)))
  have hG : ∀ᶠ a in l, AEStronglyMeasurable (g a) volume :=
    Eventually.of_forall fun a =>
      ((continuous_hermiteLocalIntegrand (h a) (u a)).measurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
  have hBound : ∀ᶠ a in l, ∀ᵐ v : ℝ ∂volume, ‖g a v‖ ≤ Real.exp (3+M - v^2/Real.pi^2) := by
    filter_upwards [hPos,hSmall] with a hp hs
    filter_upwards with v
    by_cases hv : v ∈ Ioc (-Real.pi/h a) (Real.pi/h a)
    · dsimp only [g]
      rw [indicator_of_mem hv]
      have hV : |h a*v| ≤ Real.pi := by
        apply abs_le.mpr
        have hL := (div_lt_iff₀ hp).mp hv.1
        have hU := (le_div_iff₀ hp).mp hv.2
        exact ⟨by nlinarith only [hL],by nlinarith only [hU]⟩
      have hU : -1 ≤ u a*h a := by
        have hAbs : |u a*h a| ≤ 1 := by simpa only [abs_mul,abs_of_pos hp] using hs.2.1
        exact (abs_le.mp hAbs).1
      exact (hermiteSaddlePhase_gaussian_bound hp hs.1 hU hV).trans
        (Real.exp_le_exp.mpr (by linarith only [neg_le_abs (u a),hs.2.2]))
    · dsimp only [g]
      rw [indicator_of_notMem hv,norm_zero]
      positivity
  have hPoint (v : ℝ) : Tendsto (fun a => g a v) l (𝓝 (airyVertical x 1 (-v))) := by
    have hPhase := (Complex.continuous_exp.tendsto _).comp
      (tendsto_hermiteSaddlePhase_moving_div_cube hh hu v)
    have he : Complex.exp ((1-(v:ℂ)*I)^3/3-(x:ℂ)*(1-(v:ℂ)*I)) = airyVertical x 1 (-v) := by
      unfold airyVertical airyEntire
      push_cast
      congr 1
      ring
    have hEventually : ∀ᶠ a in l, |h a*v| < Real.pi := by
      exact ((continuous_abs.tendsto (0*v)).comp (hH.mul_const v)).eventually_lt_const
        (by simpa only [zero_mul,abs_zero] using Real.pi_pos)
    rw [← he]
    refine hPhase.congr' ?_
    filter_upwards [hPos,hEventually] with a hp hv
    have hm : v ∈ Ioc (-Real.pi/h a) (Real.pi/h a) := by
      have hh := abs_lt.mp hv
      exact ⟨(div_lt_iff₀ hp).mpr (by nlinarith only [hh.1]),
        (le_div_iff₀ hp).mpr (by nlinarith only [hh.2])⟩
    dsimp only [g]
    rw [indicator_of_mem hm]
    rfl
  have hEnv : Integrable (fun v : ℝ => Real.exp (3+M-v^2/Real.pi^2)) := by
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    simpa only [abs_of_nonneg hM] using integrable_hermiteSaddle_envelope M
  have hT := tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => Real.exp (3 + M - v^2/Real.pi^2)) hG hBound hEnv (ae_of_all _ hPoint)
  refine hT.congr' ?_
  filter_upwards [hPos] with a hp
  dsimp only [g]
  rw [integral_indicator measurableSet_Ioc,hermiteLocalIntegral,
    intervalIntegral.integral_of_le]
  have hπ : 0 ≤ Real.pi/h a := div_nonneg Real.pi_pos.le hp.le
  rw [neg_div]
  exact (neg_nonpos.mpr hπ).trans hπ

theorem tendsto_hermiteLocalIntegral (u : ℝ) :
    Tendsto (fun h => hermiteLocalIntegral h u) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v : ℝ, airyVertical u 1 (-v))) :=
  tendsto_hermiteLocalIntegral_moving (h := fun h : ℝ => h) tendsto_id tendsto_const_nhds


theorem norm_hermiteLocalIntegral_le_exp {h u : ℝ} (hh : 0 < h) (hh' : h ≤ 1/2)
    (hu : -1 ≤ u*h) :
    ‖hermiteLocalIntegral h u‖ ≤
      (∫ v : ℝ, Real.exp (3-v^2/Real.pi^2))*Real.exp (-u) := by
  let G := fun v : ℝ => Real.exp (3-v^2/Real.pi^2)
  have hG : Integrable G := by
    simpa only [G,abs_zero,add_zero] using integrable_hermiteSaddle_envelope 0
  let f := hermiteLocalIntegrand h u
  let I := Ioc (-Real.pi/h) (Real.pi/h)
  have hπ : 0 ≤ Real.pi/h := div_nonneg Real.pi_pos.le hh.le
  have hOrder : -Real.pi/h ≤ Real.pi/h := by
    rw [neg_div]
    exact (neg_nonpos.mpr hπ).trans hπ
  rw [hermiteLocalIntegral, intervalIntegral.integral_of_le hOrder]
  change ‖∫ v in I, f v‖ ≤ (∫ v, G v)*Real.exp (-u)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hF : Integrable (fun v => ‖f v‖) (volume.restrict I) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hOrder).mp
      ((continuous_hermiteLocalIntegrand h u).norm.intervalIntegrable _ _)
  have hB (v : ℝ) (hv : v ∈ I) : ‖f v‖ ≤ Real.exp (-u)*G v := by
    have hR : |h*v| ≤ Real.pi := by
      have hL := (div_lt_iff₀ hh).mp hv.1
      have hU := (le_div_iff₀ hh).mp hv.2
      exact abs_le.mpr ⟨by nlinarith only [hL],by nlinarith only [hU]⟩
    refine (hermiteSaddlePhase_gaussian_bound hh hh' hu hR).trans_eq ?_
    dsimp only [G]
    rw [← Real.exp_add]
    congr 1
    ring
  have hGa : Integrable (fun v => Real.exp (-u)*G v) := hG.const_mul _
  calc
    _ ≤ ∫ v in I, Real.exp (-u)*G v := by
      apply integral_mono_ae hF hGa.restrict
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := -Real.pi/h) (b := Real.pi/h))] with v hv
      exact hB v hv
    _ ≤ ∫ v, Real.exp (-u)*G v :=
      setIntegral_le_integral hGa (ae_of_all _ fun v => by unfold G; positivity)
    _ = _ := by rw [integral_const_mul,mul_comm]

end

end AggarwalHuang

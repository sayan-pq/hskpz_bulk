import AggarwalHuang.VerticalGraphNegConjugate
import Mathlib.Topology.Order.Compact

/-! # A strict graph-side far arm has a uniform positive real gap -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

theorem exists_pos_uniform_lower_on_Iic_of_tendsto_atBot
    (f : ℝ → ℝ) {b : ℝ} (hCont : ContinuousOn f (Iic b))
    (hPos : ∀ r ∈ Iic b,0 < f r) (hEnd : Tendsto f atBot atTop) :
    ∃ d : ℝ,0 < d ∧ ∀ r ∈ Iic b,d ≤ f r := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp (hEnd.eventually (eventually_ge_atTop (1:ℝ)))
  let c := min a b
  have hcb : c ≤ b := min_le_right _ _
  obtain ⟨z,hz,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcb)
    (hCont.mono (fun r hr => hr.2))
  refine ⟨min 1 (f z),lt_min (by norm_num) (hPos z hz.2),?_⟩
  intro r hr
  by_cases hrc : r ≤ c
  · exact (min_le_left _ _).trans (ha r (hrc.trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans (hMin ⟨(not_le.mp hrc).le,hr⟩)

theorem exists_pos_uniform_lower_on_Ici_of_tendsto_atTop
    (f : ℝ → ℝ) {b : ℝ} (hCont : ContinuousOn f (Ici b))
    (hPos : ∀ r ∈ Ici b,0 < f r) (hEnd : Tendsto f atTop atTop) :
    ∃ d : ℝ,0 < d ∧ ∀ r ∈ Ici b,d ≤ f r := by
  have hC : ContinuousOn (fun r => f (-r)) (Iic (-b)) :=
    hCont.comp continuous_neg.continuousOn (fun r hr => by change b ≤ -r;change r ≤ -b at hr;linarith only [hr])
  obtain ⟨d,hd,h⟩ := exists_pos_uniform_lower_on_Iic_of_tendsto_atBot (fun r => f (-r)) hC
    (fun r hr => hPos (-r) (by change b ≤ -r;change r ≤ -b at hr;linarith only [hr]))
    (hEnd.comp tendsto_neg_atBot_atTop)
  refine ⟨d,hd,?_⟩
  intro r hr
  simpa only [neg_neg] using h (-r) (by change -r ≤ -b;change b ≤ r at hr;linarith only [hr])

theorem VerticalGraph.exists_uniform_left_far_gap (G : VerticalGraph)
    (S : ℝ → ℂ) (hS : Continuous S) {B R : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hEnd : Tendsto (fun r => (S r).re) atBot atBot)
    (hLeft : ∀ r ≤ -R,(S r).re < (G.path (S r).im).re) :
    ∃ d : ℝ,0 < d ∧ ∀ r ≤ -R,d ≤ (G.path (S r).im).re-(S r).re := by
  let f := fun r => (G.path (S r).im).re-(S r).re
  have hCont : Continuous f := by
    exact (Complex.continuous_re.comp (G.continuous_path.comp (Complex.continuous_im.comp hS))).sub
      (Complex.continuous_re.comp hS)
  have hLow (r : ℝ) : -B-(S r).re ≤ f r := by
    have h := (abs_le.mp (hBound (S r).im)).1
    dsimp only [f]
    linarith only [h]
  have hLower : Tendsto (fun r => -B-(S r).re) atBot atTop :=
    tendsto_atTop.mpr fun k => by
      filter_upwards [hEnd.eventually (eventually_le_atBot (-B-k))] with r hr
      linarith only [hr]
  exact exists_pos_uniform_lower_on_Iic_of_tendsto_atBot f hCont.continuousOn
    (fun r hr => sub_pos.mpr (hLeft r hr)) (tendsto_atTop_mono hLow hLower)

theorem VerticalGraph.exists_uniform_right_far_gap (G : VerticalGraph)
    (S : ℝ → ℂ) (hS : Continuous S) {B R : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hEnd : Tendsto (fun r => (S r).re) atTop atTop)
    (hRight : ∀ r,R ≤ r →(G.path (S r).im).re < (S r).re) :
    ∃ d : ℝ,0 < d ∧ ∀ r,R ≤ r → d ≤ (S r).re-(G.path (S r).im).re := by
  let f := fun r => (S r).re-(G.path (S r).im).re
  have hCont : Continuous f := by
    exact (Complex.continuous_re.comp hS).sub
      (Complex.continuous_re.comp (G.continuous_path.comp (Complex.continuous_im.comp hS)))
  have hLow (r : ℝ) : (S r).re-B ≤ f r := by
    have h := (abs_le.mp (hBound (S r).im)).2
    dsimp only [f]
    linarith only [h]
  have hLower : Tendsto (fun r => (S r).re-B) atTop atTop := tendsto_atTop.mpr fun k => by
    filter_upwards [hEnd.eventually (eventually_ge_atTop (B+k))] with r hr
    linarith only [hr]
  exact exists_pos_uniform_lower_on_Ici_of_tendsto_atTop f hCont.continuousOn
    (fun r hr => sub_pos.mpr (hRight r hr)) (tendsto_atTop_mono hLow hLower)

end
end AggarwalHuang

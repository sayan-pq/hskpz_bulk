module

public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Vanishing interval probabilities under diffuse weak limits -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- If weak convergence has a diffuse limit, then deterministic
rescaling by a diverging factor sends the probability of every bounded
interval to zero, uniformly over the chosen recenterings. -/
theorem tendsto_measure_abs_affine_le_of_atomless_weakLimit
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (hν : ∀ x : ℝ, (ν : Measure ℝ) {x} = 0)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (b : ℕ → ℝ) (M : ℝ) :
    Tendsto (fun n ↦ (μ n : Measure ℝ) {x | |a n*x+b n| ≤ M}) atTop (𝓝 0) := by
  let d (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  let D (k : ℕ) := {p : ℝ × ℝ | |p.1-p.2| ≤ d k}
  let ρ (n : ℕ) := (μ n).prod (μ n)
  let σ := ν.prod ν
  have hρ : Tendsto ρ atTop (𝓝 σ) := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hμ)
  have cD (k : ℕ) : IsClosed (D k) := isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const
  have pD (k : ℕ) : 0 < d k := by unfold d; positivity
  have hD : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAnti : Antitone D := by
    intro j k hjk p hp
    have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
    have hjk' : (j:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hjk 1
    have hp' : |p.1-p.2| ≤ d k := hp
    exact hp'.trans (div_le_div_of_nonneg_left zero_le_one hj hjk')
  have hSet : ⋂ k, D k = {p : ℝ × ℝ | p.1 = p.2} := by
    ext p
    rw [mem_iInter]
    constructor
    · intro hp
      have hb : |p.1-p.2| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hD hp
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))
    · intro hp k
      change |p.1-p.2| ≤ d k
      rw [show p.1 = p.2 from hp,sub_self,abs_zero]
      exact (pD k).le
  have hZero : (σ : Measure (ℝ × ℝ)) {p | p.1=p.2} = 0 := by
    change ((ν : Measure ℝ).prod (ν : Measure ℝ)) {p | p.1=p.2} = 0
    rw [Measure.prod_apply ((isClosed_eq continuous_fst continuous_snd).measurableSet)]
    simp only [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1=p.2} = {x} from
      fun x ↦ by ext y; change (x=y) ↔ (y=x); exact eq_comm,hν,lintegral_zero]
  have hLim := tendsto_measure_iInter_atTop (μ := (σ : Measure (ℝ × ℝ)))
    (fun k ↦ (cD k).measurableSet.nullMeasurableSet) hAnti ⟨0,measure_ne_top _ _⟩
  rw [hSet,hZero] at hLim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (hLim.eventually_lt_const (show 0 < ε*ε from ENNReal.mul_pos hε.ne' hε.ne')).exists
  have hMass := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ (cD k)
  have hM : ∀ᶠ n in atTop, (ρ n : Measure (ℝ × ℝ)) (D k) < ε*ε :=
    eventually_lt_of_limsup_lt (hMass.trans_lt hk)
  filter_upwards [hM,ha.eventually_gt_atTop (2*M/d k),ha.eventually_gt_atTop 0] with n hm hs hpos
  let I := {x : ℝ | |a n*x+b n| ≤ M}
  have mI : MeasurableSet I := (isClosed_le ((continuous_id.const_mul (a n)).add continuous_const).abs continuous_const).measurableSet
  have hSub : I ×ˢ I ⊆ D k := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change |x-y| ≤ d k
    have hd := (div_lt_iff₀ (pD k)).mp hs
    have h := (abs_sub (a n*x+b n) (a n*y+b n)).trans (add_le_add hx hy)
    rw [show a n*x+b n-(a n*y+b n) = a n*(x-y) by ring,abs_mul,abs_of_pos hpos] at h
    exact le_of_lt <| lt_of_mul_lt_mul_left (by linarith only [h,hd]) hpos.le
  have hw : (μ n : Measure ℝ) I * (μ n : Measure ℝ) I ≤ (ρ n : Measure (ℝ × ℝ)) (D k) := by
    change _ ≤ ((μ n : Measure ℝ).prod (μ n : Measure ℝ)) (D k)
    rw [← Measure.prod_prod]
    exact measure_mono hSub
  exact le_of_lt (lt_of_not_ge fun h ↦ (not_le_of_gt (hw.trans_lt hm)) (mul_le_mul' h h))

end HalfSpaceKPZ

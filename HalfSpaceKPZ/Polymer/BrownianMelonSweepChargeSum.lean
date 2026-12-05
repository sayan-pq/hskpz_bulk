module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepChargeEnvelope
public import HalfSpaceKPZ.Polymer.SquareRootWidthSum
import HalfSpaceKPZ.Polymer.BrownianMelonSweepRecordObstruction

/-! # Summing the capped frozen charges over a growing sweep -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Terminal charge of step `j` in the original sweep with bottom driver
`k`. It reads the relevant suffix by shifting the Brownian driver array. -/
@[expose] def brownianMelonDriverCappedFrozenSuffixCharge
    (k j : ℕ) (s t : ℝ≥0) (L : ℝ) (p : ℕ → C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  let D := L*√(((j:ℝ)+2)*(t:ℝ))
  let v (i : ℕ) := p ((k-(j+1))+i)
  (brownianMelonDriverCappedFrozen j s t D).indicator
    (fun q ↦ ENNReal.ofReal (brownianMelonDriverDeletionGap j t (Fin.last j) q)) v

theorem measurable_brownianMelonDriverCappedFrozenSuffixCharge
    (k j : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (L : ℝ) :
    Measurable (brownianMelonDriverCappedFrozenSuffixCharge k j s t L) := by
  let D := L*√(((j:ℝ)+2)*(t:ℝ))
  have h := (measurable_brownianMelonDriverTopDeletionGap j t).ennreal_ofReal.indicator
    (measurableSet_brownianMelonDriverCappedFrozen j hst D)
  exact h.comp (Measurable.of_eval fun i ↦ measurable_pi_apply ((k-(j+1))+i))

/-- All positive-index capped frozen charges can be summed without any
independence assumption. The resulting bound is independent of width. -/
theorem exists_lintegral_sum_brownianMelonDriverCappedFrozenSuffixCharge_le
    {L : ℝ} (hL : 1 ≤ L) : ∃ C : ℝ, 0 < C ∧
    ∀ (k q : ℕ) {s t : ℝ≥0}, 0 < s → s < t →
      ∫⁻ p, ∑ j ∈ Finset.range q, brownianMelonDriverCappedFrozenSuffixCharge k (j+1) s t L p
        ∂brownianMelonDriverLaw ≤ ENNReal.ofReal (C*(t:ℝ)/√((t:ℝ)-(s:ℝ))) := by
  obtain ⟨C,hC,hEnv⟩ := exists_lintegral_brownianMelonDriverTopDeletionGap_cappedFrozen_envelope hL
  refine ⟨4*C,by positivity,?_⟩
  intro k q s t hs hst
  let T : ℝ := t
  let Δ : ℝ := (t:ℝ)-(s:ℝ)
  let r := Δ/T
  have hT : 0 < T := NNReal.coe_pos.mpr (hs.trans hst)
  have hΔ : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hr : 0 < r := div_pos hΔ hT
  let W (j : ℕ) : ℝ := (√((j:ℝ)+1)*(1+((j:ℝ)+1)*r))⁻¹
  have hI (j : ℕ) : (∫⁻ p, brownianMelonDriverCappedFrozenSuffixCharge k (j+1) s t L p
      ∂brownianMelonDriverLaw) ≤ ENNReal.ofReal ((C*√T)*W j) := by
    let m := j+1
    let D := L*√(((m:ℝ)+2)*(t:ℝ))
    let A := brownianMelonDriverCappedFrozen m s t D
    let f := A.indicator (fun p ↦ ENNReal.ofReal (brownianMelonDriverDeletionGap m t (Fin.last m) p))
    let Z (p : ℕ → C(ℝ≥0,ℝ)) (i : ℕ) := p ((k-(m+1))+i)
    have mZ : Measurable Z := Measurable.of_eval fun i ↦ measurable_pi_apply ((k-(m+1))+i)
    have hZ : MeasurePreserving Z brownianMelonDriverLaw brownianMelonDriverLaw :=
      ⟨mZ,map_brownianMelonDriverLaw_shiftRank (k-(m+1))⟩
    have mA : MeasurableSet A := measurableSet_brownianMelonDriverCappedFrozen m hst.le D
    have mf : Measurable f := (measurable_brownianMelonDriverTopDeletionGap m t).ennreal_ofReal.indicator mA
    change (∫⁻ p, f (Z p) ∂brownianMelonDriverLaw) ≤ _
    rw [hZ.lintegral_comp mf,show f = A.indicator _ from rfl,lintegral_indicator mA]
    have h := hEnv (show 0 < m by unfold m; omega) hs hst
    change _ ≤ ENNReal.ofReal (C*√T/(√(m:ℝ)*(1+(m:ℝ)*Δ/T))) at h
    refine h.trans_eq ?_
    congr 1
    unfold W m r
    rw [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_div_assoc]
  rw [lintegral_finsetSum _ (fun j _ ↦ measurable_brownianMelonDriverCappedFrozenSuffixCharge k (j+1) hst.le L)]
  calc
    _ ≤ ∑ j ∈ Finset.range q, ENNReal.ofReal ((C*√T)*W j) := Finset.sum_le_sum fun j _ ↦ hI j
    _ = ENNReal.ofReal ((C*√T)*(∑ j ∈ Finset.range q, W j)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by unfold W; positivity),Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((C*√T)*(4/√r)) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_one_add_le q hr) (by positivity))
    _ = _ := by
      congr 1
      change C*√T*(4/√r) = 4*C*T/√Δ
      rw [show √r = √Δ/√T by unfold r; exact sqrt_div hΔ.le T]
      field_simp
      ring_nf
      rw [sq_sqrt hT.le]

end HalfSpaceKPZ.Polymer

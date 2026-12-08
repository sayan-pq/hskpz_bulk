import AggarwalHuang.ProfileMidrankCountMean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the random profile classical locations

Rational tail tests suffice for monotone tails. This establishes the
measurability of the profile bracket events used in Proposition 11.2.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- The upper-tail quantile of a measurable family of antitone tails
is measurable. Only its rational tail sections are needed. -/
theorem measurable_upperTailQuantile_of_rational_tails
    {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℝ → ℝ) (r : Ω → ℝ)
    (hr : Measurable r) (hTail : ∀ q : ℚ,Measurable (fun ω => F ω (q:ℝ)))
    (hAnti : ∀ ω,Antitone (F ω))
    (hNonempty : ∀ ω,({x : ℝ | r ω ≤ F ω x}).Nonempty)
    (hBounded : ∀ ω,BddAbove {x : ℝ | r ω ≤ F ω x}) :
    Measurable (fun ω => upperTailQuantile (F ω) (r ω)) := by
  classical
  apply measurable_of_Ioi
  intro a
  have hSet : (fun ω => upperTailQuantile (F ω) (r ω)) ⁻¹' Ioi a=
      ⋃ q : ℚ,if a < (q:ℝ) then {ω | r ω ≤ F ω (q:ℝ)} else ∅ := by
    ext ω
    constructor
    · intro hω
      change a < upperTailQuantile (F ω) (r ω) at hω
      obtain ⟨x,hx,hax⟩ := exists_lt_of_lt_csSup (hNonempty ω) hω
      obtain ⟨q,haq,hqx⟩ := exists_rat_btwn hax
      apply mem_iUnion.mpr
      refine ⟨q,?_⟩
      rw [if_pos haq]
      exact hx.trans (hAnti ω hqx.le)
    · intro hω
      obtain ⟨q,hq⟩ := mem_iUnion.mp hω
      split_ifs at hq with hqPos
      · change a < upperTailQuantile (F ω) (r ω)
        exact hqPos.trans_le (le_csSup (hBounded ω) hq)
      · exact False.elim hq
  rw [hSet]
  apply MeasurableSet.iUnion
  intro q
  split_ifs
  · exact measurableSet_le hr (hTail q)
  · exact MeasurableSet.empty

/-- A common positive finite mass and pointwise compact support make
all finite classical locations measurable from the rational tail sections. -/
theorem measurable_finiteClassicalLocation_of_rational_tails
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Ω → Measure ℝ) [∀ ω,IsFiniteMeasure (μ ω)]
    {M : ℝ} (hM : 0 < M) (hMass : ∀ ω,(μ ω).real univ=M)
    (hSupport : ∀ ω,∃ a b : ℝ,μ ω (Icc a b)ᶜ=0)
    (hTail : ∀ q : ℚ,Measurable (fun ω => (μ ω).real (Ici (q:ℝ))))
    {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Measurable (fun ω => finiteClassicalLocation (μ ω) n j) := by
  by_cases hj : j < 1
  · simpa only [finiteClassicalLocation,if_pos hj] using
      (measurable_const : Measurable (fun _ : Ω => (⊤:EReal)))
  by_cases hj' : (n:ℤ) < j
  · simpa only [finiteClassicalLocation,if_neg hj,if_pos hj'] using
      (measurable_const : Measurable (fun _ : Ω => (⊥:EReal)))
  have hj₀ : 1 ≤ j := le_of_not_gt hj
  have hj₁ : j ≤ n := le_of_not_gt hj'
  let r := M*(2*(j:ℝ)-1)/(2*(n:ℝ))
  have hnReal : 0 < (n:ℝ) := by exact_mod_cast hn
  have hjReal : 1 ≤ (j:ℝ) := by exact_mod_cast hj₀
  have hjN : (j:ℝ) ≤ n := by exact_mod_cast hj₁
  have hrPos : 0 < r := div_pos (mul_pos hM (by linarith only [hjReal])) (by positivity)
  have hrM : r ≤ M := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hjN]) hM.le
  have hLevels (ω : Ω) : ({x : ℝ | r ≤ (μ ω).real (Ici x)}).Nonempty ∧
      BddAbove {x : ℝ | r ≤ (μ ω).real (Ici x)} := by
    obtain ⟨a,b,hSupp⟩ := hSupport ω
    exact upperTailQuantile_levels_of_compact_support hSupp hrPos (by rw [hMass]; exact hrM)
  have hQ := measurable_upperTailQuantile_of_rational_tails
    (fun ω x => (μ ω).real (Ici x)) (fun _ => r) measurable_const hTail
    (fun ω _ _ h => measureReal_mono (μ := μ ω) (Ici_subset_Ici.mpr h))
    (fun ω => (hLevels ω).1) (fun ω => (hLevels ω).2)
  have hE := continuous_coe_real_ereal.measurable.comp hQ
  simpa only [r,Function.comp_def,finiteClassicalLocation,if_neg hj,if_neg hj',hMass] using hE

/-- For an explicit jointly measurable random density, the classical
locations are measurable without a separate profile-selection premise. -/
theorem measurable_density_finiteClassicalLocation
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Ω → ℝ → ℝ)
    (hMeas : Measurable (Function.uncurry ρ))
    (hInt : ∀ ω,Integrable (ρ ω) volume) (hNonneg : ∀ ω x,0 ≤ ρ ω x)
    {M : ℝ} (hM : 0 < M) (hMass : ∀ ω,(∫ x,ρ ω x)=M)
    (hSupport : ∀ ω,∃ a b : ℝ,∀ x ∉ Icc a b,ρ ω x=0)
    {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Measurable (fun ω => finiteClassicalLocation
      (volume.withDensity (fun x => ENNReal.ofReal (ρ ω x))) n j) := by
  let μ := fun ω => volume.withDensity (fun x => ENNReal.ofReal (ρ ω x))
  have hUniv (ω : Ω) : μ ω univ=ENNReal.ofReal M := by
    rw [show μ ω=volume.withDensity (fun x => ENNReal.ofReal (ρ ω x)) from rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hInt ω) (ae_of_all _ (hNonneg ω)),hMass ω]
  haveI (ω : Ω) : IsFiniteMeasure (μ ω) := ⟨by rw [hUniv]; exact ENNReal.ofReal_lt_top⟩
  have hRealMass (ω : Ω) : (μ ω).real univ=M := by
    rw [measureReal_def,hUniv,ENNReal.toReal_ofReal hM.le]
  have hTail (q : ℚ) : Measurable (fun ω => (μ ω).real (Ici (q:ℝ))) := by
    have hFunction : (fun ω => (μ ω).real (Ici (q:ℝ)))=
        fun ω => ∫ x in Ici (q:ℝ),ρ ω x := by
      funext ω
      rw [measureReal_def,show μ ω=volume.withDensity (fun x => ENNReal.ofReal (ρ ω x)) from rfl,
        withDensity_apply _ measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal (hInt ω).integrableOn
          (ae_of_all _ (hNonneg ω)),
        ENNReal.toReal_ofReal (integral_nonneg (hNonneg ω))]
    rw [hFunction]
    exact (hMeas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ici (q:ℝ)))).measurable
  exact measurable_finiteClassicalLocation_of_rational_tails μ hM hRealMass
    (fun ω => by
      obtain ⟨a,b,hSupp⟩ := hSupport ω
      exact ⟨a,b,density_support_zero rfl hSupp⟩) hTail hn j

end
end AggarwalHuang

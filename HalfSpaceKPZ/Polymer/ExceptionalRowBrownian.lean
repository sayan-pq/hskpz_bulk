module

public import HalfSpaceKPZ.Polymer.GammaRowBrownian
public import HalfSpaceKPZ.Polymer.InverseGamma
import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-! # Brownian finite-dimensional limits of the normalized exceptional row -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Independent unit-rate inverse-gamma weights on the exceptional row.
The shape is `sqrt N + α + 1/2` for all sufficiently large `N`. -/
@[expose] noncomputable def exceptionalRowLaw (α : ℝ) (N : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ inverseGammaMeasure (max 1 (sqrt (N : ℝ) + (α + 1/2))))

instance (α : ℝ) (N : ℕ) : IsProbabilityMeasure (exceptionalRowLaw α N) := by
  unfold exceptionalRowLaw
  let _ := isProbabilityMeasure_inverseGammaMeasure
    (zero_lt_one.trans_le (le_max_left 1 (sqrt (N : ℝ) + (α + 1/2))))
  infer_instance

/-- A prefix at the mesh `1 / sqrt N`, with one factor `sqrt N` per site. -/
@[expose] noncomputable def exceptionalRowLogPrefix (N : ℕ) (x : ℝ≥0) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊, log (sqrt (N : ℝ) * w i)

theorem measurable_exceptionalRowLogPrefix (N : ℕ) (x : ℝ≥0) :
    Measurable (exceptionalRowLogPrefix N x) := by
  unfold exceptionalRowLogPrefix
  exact Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).const_mul _).log

private theorem map_reciprocal_gammaRowLaw (α : ℝ) (N : ℕ) :
    (gammaRowLaw (α + 1/2) N).map (fun w i ↦ (w i)⁻¹) = exceptionalRowLaw α N := by
  unfold gammaRowLaw exceptionalRowLaw inverseGammaMeasure
  let _ := isProbabilityMeasure_gammaMeasure
    (zero_lt_one.trans_le (le_max_left 1 (sqrt (N : ℝ) + (α + 1/2)))) zero_lt_one
  exact Measure.infinitePi_map_pi _ (fun _ ↦ measurable_inv)

private theorem measurePreserving_neg_rowBrownian :
    MeasurePreserving (fun p : C(ℝ≥0, ℝ) ↦ -p) brownianPathLaw brownianPathLaw := by
  have hm : Measurable (fun p : C(ℝ≥0, ℝ) ↦ -p) :=
    ContinuousMap.measurable_iff_eval.mpr fun x ↦
      (ContinuousMap.measurable_eval (Y := ℝ) x).neg
  refine ⟨hm, ?_⟩
  have : IsFiniteMeasure (brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ -p)) :=
    brownianPathLaw.isFiniteMeasure_map _
  apply measure_eq_of_map_finset_eval_eq
  intro s
  have hs : Measurable (fun p : C(ℝ≥0, ℝ) ↦ s.restrict (⇑p)) :=
    Measurable.of_eval fun x ↦ ContinuousMap.measurable_eval (Y := ℝ) (x : ℝ≥0)
  rw [Measure.map_map hs hm]
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  exact (hB.neg.hasLaw s).map_eq.trans (hB.hasLaw s).map_eq.symm

/-- The normalized log prefixes jointly converge at every finite set of
locations to a Brownian motion with drift `-α`. -/
theorem tendstoInDistribution_exceptionalRowLogPrefix {J : Type*} [Fintype J]
    (α : ℝ) (x : J → ℝ≥0) :
    TendstoInDistribution
      (fun N w ↦ WithLp.toLp 2 (fun j ↦ exceptionalRowLogPrefix N (x j) w)) atTop
      (fun B : C(ℝ≥0, ℝ) ↦ WithLp.toLp 2 (fun j ↦ B (x j) - α * (x j : ℝ)))
      (exceptionalRowLaw α) brownianPathLaw := by
  let R (w : ℕ → ℝ) := fun i ↦ (w i)⁻¹
  let X (N : ℕ) (w : ℕ → ℝ) := WithLp.toLp 2 (fun j ↦ exceptionalRowLogPrefix N (x j) w)
  let Y (p : C(ℝ≥0, ℝ)) := WithLp.toLp 2 (fun j ↦ p (x j) - α * (x j : ℝ))
  have hR : Measurable R := Measurable.of_eval fun _ ↦ (measurable_pi_apply _).inv
  have hX (N : ℕ) : Measurable (X N) :=
    (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ measurable_exceptionalRowLogPrefix N (x j))
  have hY : Measurable Y :=
    (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ (ContinuousMap.measurable_eval (Y := ℝ) (x j)).sub_const _)
  have h := (tendstoInDistribution_gammaRowWalk (α + 1/2) x).continuous_comp
    (g := fun z : WithLp 2 (J → ℝ) ↦ -z) continuous_neg
  refine ⟨fun N ↦ (hX N).aemeasurable, hY.aemeasurable, ?_⟩
  have hlim :
      (fun p : C(ℝ≥0, ℝ) ↦ -WithLp.toLp 2 (fun j ↦ p (x j) + (α + 1/2 - 1/2) * (x j : ℝ))) =
        Y ∘ (fun p ↦ -p) := by
    funext p
    apply WithLp.ofLp_injective
    funext j
    change -(p (x j) + (α + 1/2 - 1/2) * (x j : ℝ)) = -p (x j) - α * (x j : ℝ)
    rw [add_sub_cancel_right, neg_add, sub_eq_add_neg]
  have he (N : ℕ) (hN : 0 < N) :
      (fun w ↦ -WithLp.toLp 2 (fun j ↦ gammaRowWalk N (x j) w)) =ᵐ[gammaRowLaw (α + 1/2) N]
        X N ∘ R := by
    let a := max 1 (sqrt (N : ℝ) + (α + 1/2))
    let _ := isProbabilityMeasure_gammaMeasure
      (zero_lt_one.trans_le (le_max_left 1 (sqrt (N : ℝ) + (α + 1/2))) : 0 < a) zero_lt_one
    have hpos : ∀ᵐ w ∂gammaRowLaw (α + 1/2) N, ∀ i, 0 < w i := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gammaMeasure a 1) i).quasiMeasurePreserving.ae
        (gammaMeasure_ae_pos a)
    filter_upwards [hpos] with w hw
    apply WithLp.ofLp_injective
    funext j
    change -(∑ i ∈ Finset.range ⌊(x j : ℝ) * sqrt (N : ℝ)⌋₊,
      (log (w i) - log (sqrt (N : ℝ)))) = exceptionalRowLogPrefix N (x j) (R w)
    rw [exceptionalRowLogPrefix, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hs : sqrt (N : ℝ) ≠ 0 := (sqrt_pos.2 (by exact_mod_cast hN)).ne'
    rw [show R w i = (w i)⁻¹ from rfl, log_mul hs (inv_ne_zero (hw i).ne'), log_inv,
      neg_sub, sub_eq_add_neg]
  have hmap (N : ℕ) (hN : 0 < N) :
      (gammaRowLaw (α + 1/2) N).map
        (fun w ↦ -WithLp.toLp 2 (fun j ↦ gammaRowWalk N (x j) w)) =
        (exceptionalRowLaw α N).map (X N) := by
    rw [← map_reciprocal_gammaRowLaw, Measure.map_map (hX N) hR]
    exact Measure.map_congr (he N hN)
  have hh := h.tendsto
  change Tendsto (fun N ↦ ((gammaRowLaw (α + 1/2) N).map
    (fun w ↦ -WithLp.toLp 2 (fun j ↦ gammaRowWalk N (x j) w))).toProbabilityMeasure) atTop
    (𝓝 ((brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦
      -WithLp.toLp 2 (fun j ↦ p (x j) + (α + 1/2 - 1/2) * (x j : ℝ)))).toProbabilityMeasure)) at hh
  have hlimLaw :
      (brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦
        -WithLp.toLp 2 (fun j ↦ p (x j) + (α + 1/2 - 1/2) * (x j : ℝ)))).toProbabilityMeasure =
        (brownianPathLaw.map Y).toProbabilityMeasure := by
    apply (Measure.toProbabilityMeasure_inj _ _).mpr
    rw [hlim, ← Measure.map_map hY measurePreserving_neg_rowBrownian.measurable,
      measurePreserving_neg_rowBrownian.map_eq]
  rw [hlimLaw] at hh
  exact hh.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun N hN ↦
    Measure.toProbabilityMeasure_inj _ _ |>.mpr (hmap N hN))


/-- The weights used to integrate the ordinary full-space kernel after leaving
the exceptional row. -/
@[expose] noncomputable def exceptionalRowPrefixWeight (N : ℕ) (x : ℝ≥0) (w : ℕ → ℝ) : ℝ :=
  exp (exceptionalRowLogPrefix N x w)

theorem measurable_exceptionalRowPrefixWeight (N : ℕ) :
    Measurable (Function.uncurry (exceptionalRowPrefixWeight N)) := by
  let F (z : ℕ × (ℕ → ℝ)) :=
    exp (∑ i ∈ Finset.range z.1, log (sqrt (N : ℝ) * z.2 i))
  have hF : Measurable F := measurable_from_prod_countable_right fun m ↦ by
    change Measurable (fun w : ℕ → ℝ ↦
      exp (∑ i ∈ Finset.range m, log (sqrt (N : ℝ) * w i)))
    exact (Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).const_mul _).log).exp
  have hm : Measurable (fun x : ℝ≥0 ↦ ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊) :=
    Nat.measurable_floor.comp (measurable_subtypeVal.mul_const _)
  exact hF.comp ((hm.comp measurable_fst).prodMk measurable_snd)

theorem tendstoInDistribution_exceptionalRowPrefixWeight {J : Type*} [Fintype J]
    (α : ℝ) (x : J → ℝ≥0) :
    TendstoInDistribution
      (fun N w ↦ WithLp.toLp 2 (fun j ↦ exceptionalRowPrefixWeight N (x j) w)) atTop
      (fun B : C(ℝ≥0, ℝ) ↦ WithLp.toLp 2 (fun j ↦ exp (B (x j) - α * (x j : ℝ))))
      (exceptionalRowLaw α) brownianPathLaw := by
  let e (u : PiLp 2 (fun _ : J ↦ ℝ)) := WithLp.toLp 2 (fun j ↦ exp (u j))
  have he : Continuous e := (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp
    (continuous_pi fun j ↦ continuous_exp.comp (PiLp.continuous_apply 2 _ j))
  exact (tendstoInDistribution_exceptionalRowLogPrefix α x).continuous_comp (g := e) he

theorem ae_exceptionalRowPrefixWeight_eq_prod (α : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ≥0) :
    exceptionalRowPrefixWeight N x =ᵐ[exceptionalRowLaw α N] fun w ↦
      ∏ i ∈ Finset.range ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊, (sqrt (N : ℝ) * w i) := by
  let a := max 1 (sqrt (N : ℝ) + (α + 1/2))
  let _ := isProbabilityMeasure_inverseGammaMeasure
    (zero_lt_one.trans_le (le_max_left 1 (sqrt (N : ℝ) + (α + 1/2))) : 0 < a)
  have hw : ∀ᵐ w ∂exceptionalRowLaw α N, ∀ i, 0 < w i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ inverseGammaMeasure a) i).quasiMeasurePreserving.ae
      (inverseGammaMeasure_ae_pos a)
  have hs : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  filter_upwards [hw] with w hw
  unfold exceptionalRowPrefixWeight exceptionalRowLogPrefix
  rw [exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ exp_log (mul_pos hs (hw i))

/-- Exact second moments of the prefix product, under the inverse-gamma row law. -/
theorem integral_exceptionalRowPrefixWeight_sq (α : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ≥0)
    (ha : 2 < max 1 (sqrt (N : ℝ) + (α + 1/2))) :
    let a := max 1 (sqrt (N : ℝ) + (α + 1/2))
    let μ := exceptionalRowLaw α N
    Integrable (fun w ↦ exceptionalRowPrefixWeight N x w ^ 2) μ ∧
      (∫ w, exceptionalRowPrefixWeight N x w ^ 2 ∂μ) =
        (((sqrt (N : ℝ))^2) / ((a - 1)*(a - 2))) ^ ⌊(x : ℝ) * sqrt (N : ℝ)⌋₊ := by
  intro a μ
  let ν := inverseGammaMeasure a
  let s := sqrt (N : ℝ)
  let S := Finset.range ⌊(x : ℝ) * s⌋₊
  let g (y : ℝ) := (s * y)^2
  let F (w : S → ℝ) := ∏ i, g (w i)
  let _ := isProbabilityMeasure_inverseGammaMeasure (show 0 < a from zero_lt_two.trans ha)
  have hg : Measurable g := (measurable_id.const_mul _).pow_const 2
  have hi : Integrable g ν := by
    simp only [g, mul_pow]
    exact (integrable_inverseGamma_natPow (n := 2) (zero_lt_two.trans ha)
      (by exact_mod_cast ha)).const_mul _
  have hmoment : (∫ y, g y ∂ν) = s^2 / ((a - 1)*(a - 2)) := by
    rw [show g = fun y ↦ s^2 * y^2 by funext; simp [g, mul_pow],
      integral_const_mul, integral_inverseGamma_sq (a := a) ha, div_eq_mul_inv]
    simp only [one_mul, div_eq_mul_inv]
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)
  have hres : Measurable (fun w : ℕ → ℝ ↦ S.restrict w) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hmap : μ.map (fun w : ℕ → ℝ ↦ S.restrict w) = Measure.pi (fun _ : S ↦ ν) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ ν)
  have he : (fun w ↦ exceptionalRowPrefixWeight N x w ^ 2) =ᵐ[μ] F ∘ (fun w ↦ S.restrict w) := by
    filter_upwards [ae_exceptionalRowPrefixWeight_eq_prod α hN x] with w hw
    change exceptionalRowPrefixWeight N x w ^ 2 = ∏ i : S, (s * w i.val)^2
    rw [hw, Finset.prod_pow]
    exact congrArg (fun y : ℝ ↦ y^2) ((Finset.prod_coe_sort S (fun i ↦ s * w i)).symm)
  refine ⟨?_, ?_⟩
  · have hFi : Integrable F (Measure.pi (fun _ : S ↦ ν)) := Integrable.fintype_prod_dep fun _ ↦ hi
    rw [← hmap] at hFi
    exact ((integrable_map_measure hF.aestronglyMeasurable hres.aemeasurable).mp hFi).congr he.symm
  · rw [integral_congr_ae he]
    change (∫ w, F (S.restrict w) ∂μ) = _
    have hcomp : (∫ w, F (S.restrict w) ∂μ) = ∫ w, F w ∂Measure.pi (fun _ : S ↦ ν) :=
      integral_restrict_infinitePi (fun _ : ℕ ↦ ν) hF.aestronglyMeasurable
    rw [hcomp]
    unfold F
    rw [integral_fintype_prod_eq_prod (fun _ : S ↦ g)]
    simp only [hmoment, Finset.prod_const, Finset.card_univ, Fintype.card_coe, S, Finset.card_range, s]


private theorem div_offset_le_exp {s d : ℝ} (hs : 0 < s) (hd : 2 * |d| ≤ s) :
    s / (s + d) ≤ exp (2 * |d| / s) := by
  have hden : s / 2 ≤ s + d := by
    have := neg_abs_le d
    linarith
  have hpos : 0 < s + d := (half_pos hs).trans_le hden
  calc
    s / (s + d) = 1 + (-d) / (s + d) := by field_simp; ring
    _ ≤ 1 + |d| / (s + d) := by gcongr; exact neg_le_abs _
    _ ≤ 1 + |d| / (s / 2) :=
      add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hs) hden) _
    _ = 2 * |d| / s + 1 := by field_simp; ring
    _ ≤ exp (2 * |d| / s) := add_one_le_exp _

/-- An exponential spatial envelope for the actual independent row's second
moments. It implies compact-window uniform integrability and can be combined
with a Gaussian bulk bound to remove the row cutoff. -/
theorem eventually_exceptionalRowPrefixWeight_sq_le (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ℝ≥0,
      let μ := exceptionalRowLaw α N
      Integrable (fun w ↦ exceptionalRowPrefixWeight N x w ^ 2) μ ∧
      (∫ w, exceptionalRowPrefixWeight N x w ^ 2 ∂μ) ≤ exp (C * (x : ℝ)) := by
  let c := α + 1/2
  let C := 2 * |c - 1| + 2 * |c - 2|
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hoff : Tendsto (fun N : ℕ ↦ sqrt (N : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hs
  filter_upwards [eventually_gt_atTop (0 : ℕ), hoff.eventually_gt_atTop (2 : ℝ),
    hs.eventually_ge_atTop (2 * |c - 1|), hs.eventually_ge_atTop (2 * |c - 2|)]
    with N hN ha h₁ h₂
  intro x μ
  let s := sqrt (N : ℝ)
  let m := ⌊(x : ℝ) * s⌋₊
  have hs₀ : 0 < s := sqrt_pos.2 (by exact_mod_cast hN)
  have hshape : max 1 (s + c) = s + c := max_eq_right (by linarith)
  obtain ⟨hi, he⟩ := integral_exceptionalRowPrefixWeight_sq α hN x (by
    change 2 < max 1 (s + c)
    rwa [hshape])
  refine ⟨hi, ?_⟩
  have hden₁ : 0 < s + c - 1 := by linarith
  have hden₂ : 0 < s + c - 2 := by linarith
  rw [he, hshape]
  change (s^2 / ((s + c - 1) * (s + c - 2))) ^ m ≤ exp (C * (x : ℝ))
  have hmul : s^2 / ((s + c - 1) * (s + c - 2)) =
      (s / (s + (c - 1))) * (s / (s + (c - 2))) := by
    rw [pow_two, mul_div_mul_comm, ← add_sub_assoc, ← add_sub_assoc]
  have hbase : s^2 / ((s + c - 1) * (s + c - 2)) ≤ exp (C / s) := by
    rw [hmul, show C / s = 2 * |c - 1| / s + 2 * |c - 2| / s by exact add_div _ _ _, exp_add]
    exact mul_le_mul (div_offset_le_exp hs₀ h₁) (div_offset_le_exp hs₀ h₂)
      (div_nonneg hs₀.le (by linarith)) (exp_nonneg _)
  have hm : (m : ℝ) ≤ (x : ℝ) * s := Nat.floor_le (by positivity)
  calc
    _ ≤ (exp (C / s)) ^ m := by gcongr
    _ = exp ((m : ℝ) * (C / s)) := by rw [← exp_natCast_mul]
    _ ≤ exp (C * (x : ℝ)) := by
      apply exp_le_exp.mpr
      calc
        _ ≤ ((x : ℝ) * s) * (C / s) := mul_le_mul_of_nonneg_right hm (div_nonneg hC hs₀.le)
        _ = C * (x : ℝ) := by field_simp

end HalfSpaceKPZ.Polymer

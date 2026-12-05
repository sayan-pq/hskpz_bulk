module

public import HalfSpaceKPZ.Polymer.LogGammaEnvironment
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Local beta-gamma updates for the stationary half-space polymer -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private noncomputable def positiveGammaPDF (a x : ℝ) : ℝ≥0∞ :=
  if 0 < x then gammaPDF a 1 x else 0

@[fun_prop] private theorem measurable_positiveGammaPDF (a : ℝ) : Measurable (positiveGammaPDF a) :=
  Measurable.ite measurableSet_Ioi (measurable_gammaPDFReal a 1).ennreal_ofReal measurable_const

private theorem gammaMeasure_eq_withDensity_positiveGammaPDF (a : ℝ) :
    gammaMeasure a 1 = volume.withDensity (positiveGammaPDF a) := by
  unfold gammaMeasure
  apply withDensity_congr_ae
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  by_cases hp : 0 < x
  · simp [positiveGammaPDF, hp]
  · rw [positiveGammaPDF, ite_eq_right hp, gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hx)]

/-- Split a positive total into its two parts, using the fraction in the
first coordinate. -/
@[expose] def gammaSplit (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * z.1, z.2 * (1 - z.1))

/-- Recover the fraction and total of two gamma coordinates. -/
@[expose] noncomputable def gammaFractionTotal (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (z.1 + z.2), z.1 + z.2)

theorem measurable_gammaSplit : Measurable gammaSplit := by
  unfold gammaSplit
  fun_prop

theorem measurable_gammaFractionTotal : Measurable gammaFractionTotal := by
  unfold gammaFractionTotal
  fun_prop

private theorem positiveGammaPDF_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s r : ℝ) :
    ENNReal.ofReal s * (positiveGammaPDF a (s * r) * positiveGammaPDF b (s * (1 - r))) =
      positiveGammaPDF (a + b) s * betaPDF a b r := by
  by_cases hs : 0 < s
  · by_cases hr : 0 < r
    · by_cases hr₁ : r < 1
      · have hsr : 0 < s * r := mul_pos hs hr
        have h₁r : 0 < 1 - r := sub_pos.mpr hr₁
        have hs₁r : 0 < s * (1 - r) := mul_pos hs h₁r
        have hP : s * (s ^ (a - 1)) * (s ^ (b - 1)) = s ^ (a + b - 1) := by
          calc
            _ = s ^ (1 : ℝ) * s ^ (a - 1) * s ^ (b - 1) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
        have hE : Real.exp (-(s * r)) * Real.exp (-(s * (1 - r))) = Real.exp (-s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hreal : s * (gammaPDFReal a 1 (s * r) * gammaPDFReal b 1 (s * (1 - r))) =
            gammaPDFReal (a + b) 1 s * betaPDFReal a b r := by
          simp only [gammaPDFReal, betaPDFReal, ite_eq_left hsr.le, ite_eq_left hs₁r.le,
            ite_eq_left hs.le, ite_eq_left (show 0 < r ∧ r < 1 from ⟨hr, hr₁⟩), Real.one_rpow, one_mul,
            Real.mul_rpow hs.le hr.le, Real.mul_rpow hs.le h₁r.le]
          calc
            _ = (s * s ^ (a - 1) * s ^ (b - 1)) *
                (Real.exp (-(s * r)) * Real.exp (-(s * (1 - r)))) *
                (r ^ (a - 1) * (1 - r) ^ (b - 1)) / (Real.Gamma a * Real.Gamma b) := by ring
            _ = _ := by
              rw [hP, hE]
              unfold beta
              field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
                (Real.Gamma_pos_of_pos (add_pos ha hb)).ne']
        simp only [positiveGammaPDF, ite_eq_left hs, ite_eq_left hsr, ite_eq_left hs₁r,
          gammaPDF, betaPDF]
        rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha zero_lt_one _),
          ← ENNReal.ofReal_mul hs.le, hreal, ENNReal.ofReal_mul (gammaPDFReal_nonneg
            (add_pos ha hb) zero_lt_one _)]
      · have hnon : s * (1 - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)
        simp [positiveGammaPDF, not_lt.mpr hnon, betaPDF_eq_zero_of_one_le (le_of_not_gt hr₁)]
    · have hnon : s * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hr)
      simp [positiveGammaPDF, not_lt.mpr hnon, betaPDF_eq_zero_of_nonpos (le_of_not_gt hr)]
  · simp [positiveGammaPDF, hs, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hs)]

private theorem lintegral_scale_positive (f : ℝ → ℝ≥0∞) (hf : Measurable f) {s : ℝ} (hs : 0 < s) :
    (∫⁻ x, f x) = ENNReal.ofReal s * ∫⁻ r, f (s * r) := by
  calc
    _ = ∫⁻ x, f x ∂(ENNReal.ofReal s • (volume : Measure ℝ).map (s * ·)) := by
      have h := Real.smul_map_volume_mul_left hs.ne'
      rw [abs_of_pos hs] at h
      rw [h]
    _ = _ := by rw [lintegral_smul_measure, lintegral_map hf (measurable_const_mul s)]; rfl

private theorem lintegral_product_positiveGammaPDF (a b : ℝ) (F : ℝ × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ z, F z ∂((gammaMeasure a 1).prod (gammaMeasure b 1))) =
      ∫⁻ x, ∫⁻ y, (positiveGammaPDF a x * positiveGammaPDF b y) * F (x, y) := by
  rw [gammaMeasure_eq_withDensity_positiveGammaPDF,
    gammaMeasure_eq_withDensity_positiveGammaPDF, prod_withDensity
      (measurable_positiveGammaPDF _) (measurable_positiveGammaPDF _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
    lintegral_prod _ (by fun_prop)]
  rfl

@[fun_prop] private theorem measurable_betaPDF (a b : ℝ) : Measurable (betaPDF a b) :=
  (measurable_betaPDFReal a b).ennreal_ofReal

/-- The beta-gamma splitting law for independent positive variables. -/
theorem map_gammaSplit_beta_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((betaMeasure a b).prod (gammaMeasure (a + b) 1)).map gammaSplit =
      (gammaMeasure a 1).prod (gammaMeasure b 1) := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map hF measurable_gammaSplit, lintegral_product_positiveGammaPDF _ _ _ hF]
  let K (x t : ℝ) := (positiveGammaPDF a x * positiveGammaPDF b (t - x)) * F (x, t - x)
  have hK : Measurable (Function.uncurry K) := by
    change Measurable (fun z : ℝ × ℝ ↦
      (positiveGammaPDF a z.1 * positiveGammaPDF b (z.2 - z.1)) * F (z.1, z.2 - z.1))
    fun_prop
  have hTranslate (x : ℝ) :
      (∫⁻ y, (positiveGammaPDF a x * positiveGammaPDF b y) * F (x, y)) = ∫⁻ t, K x t := by
    have h := lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) (K x) x
    simpa only [K, add_sub_cancel_left] using h
  simp_rw [hTranslate]
  rw [lintegral_lintegral_swap hK.aemeasurable]
  have hG : Measurable (fun z ↦ F (gammaSplit z)) := hF.comp measurable_gammaSplit
  have hD : Measurable (fun z : ℝ × ℝ ↦ betaPDF a b z.1 * positiveGammaPDF (a + b) z.2) :=
    ((measurable_betaPDF a b).comp measurable_fst).mul
      ((measurable_positiveGammaPDF _).comp measurable_snd)
  rw [betaMeasure, gammaMeasure_eq_withDensity_positiveGammaPDF,
    prod_withDensity (measurable_betaPDF a b) (measurable_positiveGammaPDF _),
    lintegral_withDensity_eq_lintegral_mul _ hD hG,
    lintegral_prod_symm _ (hD.mul hG).aemeasurable]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · have hk₁ : Measurable (K · t) := hK.comp (measurable_id.prodMk measurable_const)
    have hk₂ : Measurable (fun r : ℝ ↦ K (t * r) t) :=
      hK.comp ((measurable_const_mul t).prodMk measurable_const)
    rw [lintegral_scale_positive (K · t) hk₁ ht, ← lintegral_const_mul _ hk₂]
    apply lintegral_congr
    intro r
    change (betaPDF a b r * positiveGammaPDF (a + b) t) * F (gammaSplit (r, t)) =
      ENNReal.ofReal t * K (t * r) t
    have ht' : t - t * r = t * (1 - r) := by ring
    dsimp only [K]
    rw [ht', ← mul_assoc, positiveGammaPDF_split ha hb]
    simp only [gammaSplit, mul_comm (betaPDF a b r)]
  · have hzero (x : ℝ) : K x t = 0 := by
      by_cases hx : 0 < x
      · have hn : ¬ 0 < t - x := by linarith
        simp only [K, positiveGammaPDF, ite_eq_left hx, ite_eq_right hn, mul_zero, zero_mul]
      · simp only [K, positiveGammaPDF, ite_eq_right hx, zero_mul]
    simp [hzero, positiveGammaPDF, ht]

/-- Independent gamma coordinates have a beta fraction independent from
their gamma total. -/
theorem map_gammaFractionTotal_gamma_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((gammaMeasure a 1).prod (gammaMeasure b 1)).map gammaFractionTotal =
      (betaMeasure a b).prod (gammaMeasure (a + b) 1) := by
  let μ := (betaMeasure a b).prod (gammaMeasure (a + b) 1)
  rw [← map_gammaSplit_beta_gamma ha hb, Measure.map_map measurable_gammaFractionTotal measurable_gammaSplit]
  have hpres : QuasiMeasurePreserving Prod.snd μ (gammaMeasure (a + b) 1) :=
    Measure.quasiMeasurePreserving_snd
  have hpos : ∀ᵐ z ∂μ, 0 < z.2 := hpres.ae (gammaMeasure_ae_pos (a + b))
  calc
    μ.map (gammaFractionTotal ∘ gammaSplit) = μ.map id := by
      apply Measure.map_congr
      filter_upwards [hpos] with z hz
      change gammaFractionTotal (gammaSplit z) = z
      have hsum : z.2 * z.1 + z.2 * (1 - z.1) = z.2 := by ring
      apply Prod.ext
      · change z.2 * z.1 / (z.2 * z.1 + z.2 * (1 - z.1)) = z.1
        rw [hsum]
        field_simp [hz.ne']
      · exact hsum
    _ = μ := Measure.map_id

/-- The two outgoing reciprocal ratios when the third argument is the fresh
reciprocal bulk weight. -/
@[expose] noncomputable def stationaryGammaUpdate (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  gammaSplit ((gammaFractionTotal z.1).1, z.2)

theorem measurable_stationaryGammaUpdate : Measurable stationaryGammaUpdate :=
  measurable_gammaSplit.comp
    ((measurable_fst.comp (measurable_gammaFractionTotal.comp measurable_fst)).prodMk measurable_snd)

/-- The bulk Burke update preserves the product law of the two reciprocal
ratios using a fresh, independent gamma variable of the summed shape. -/
theorem map_stationaryGammaUpdate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (((gammaMeasure a 1).prod (gammaMeasure b 1)).prod
      (gammaMeasure (a + b) 1)).map stationaryGammaUpdate =
      (gammaMeasure a 1).prod (gammaMeasure b 1) := by
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  let f := Prod.fst ∘ gammaFractionTotal
  have hf : Measurable f := measurable_fst.comp measurable_gammaFractionTotal
  have hfrac : ((gammaMeasure a 1).prod (gammaMeasure b 1)).map f = betaMeasure a b := by
    rw [← Measure.map_map measurable_fst measurable_gammaFractionTotal,
      map_gammaFractionTotal_gamma_gamma ha hb, Measure.map_fst_prod]
    simp
  change ((((gammaMeasure a 1).prod (gammaMeasure b 1)).prod
      (gammaMeasure (a + b) 1)).map (gammaSplit ∘ Prod.map f id)) = _
  rw [← Measure.map_map measurable_gammaSplit (hf.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, hfrac]
  exact map_gammaSplit_beta_gamma ha hb

/-- Taking the reciprocal of the inverse-gamma draw recovers the unit-rate
gamma law. -/
theorem map_reciprocal_inverseGammaMeasure (a : ℝ) :
    (inverseGammaMeasure a).map (fun x : ℝ ↦ x⁻¹) = gammaMeasure a 1 := by
  rw [inverseGammaMeasure, Measure.map_map measurable_inv measurable_inv]
  simp

/-- At a new wall site the outgoing vertical ratio is the fresh diagonal
weight, so its reciprocal has exactly the stationary vertical gamma law. -/
theorem map_stationary_diagonal_reciprocal {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α) (j : ℤ) :
    (environmentLaw θ).map (fun ω ↦ (boundaryWeight θ α ω j)⁻¹) =
      gammaMeasure (θ + α) 1 := by
  change (environmentLaw θ).map ((fun x : ℝ ↦ x⁻¹) ∘ fun ω ↦ boundaryWeight θ α ω j) = _
  rw [← Measure.map_map measurable_inv (measurable_environment_boundaryWeight θ α j),
    map_environment_boundaryWeight hθ hα, map_reciprocal_inverseGammaMeasure]

/-- A bulk draw has the summed stationary shape in reciprocal coordinates. -/
theorem map_stationary_bulk_reciprocal {θ α : ℝ} (hθ : 0 < θ) (p : Site) :
    (environmentLaw θ).map (fun ω ↦ (bulkWeight ω p)⁻¹) =
      gammaMeasure ((θ - α) + (θ + α)) 1 := by
  change (environmentLaw θ).map ((fun x : ℝ ↦ x⁻¹) ∘ fun ω ↦ bulkWeight ω p) = _
  rw [← Measure.map_map measurable_inv (measurable_environment_bulkWeight p),
    map_environment_bulkWeight hθ, map_reciprocal_inverseGammaMeasure]
  congr 2
  ring

/-- A bulk update consumes two incoming reciprocals and one fresh reciprocal
weight. A wall update consumes only the fresh diagonal reciprocal. -/
abbrev StationaryGammaInput : Bool → Type
  | false => (ℝ × ℝ) × ℝ
  | true => ℝ

/-- There are two outgoing reciprocals in the bulk and only a vertical one
at the wall. -/
abbrev StationaryGammaOutput : Bool → Type
  | false => ℝ × ℝ
  | true => ℝ

instance (wall : Bool) : MeasurableSpace (StationaryGammaInput wall) := by
  cases wall <;> exact inferInstanceAs (MeasurableSpace _)

instance (wall : Bool) : MeasurableSpace (StationaryGammaOutput wall) := by
  cases wall <;> exact inferInstanceAs (MeasurableSpace _)

/-- The law of the incoming data with horizontal shape `a` and vertical
shape `b`. -/
@[expose] noncomputable def stationaryGammaInputLaw (a b : ℝ) :
    (wall : Bool) → Measure (StationaryGammaInput wall)
  | false => ((gammaMeasure a 1).prod (gammaMeasure b 1)).prod (gammaMeasure (a + b) 1)
  | true => gammaMeasure b 1

/-- The product law of the outgoing data. -/
@[expose] noncomputable def stationaryGammaOutputLaw (a b : ℝ) :
    (wall : Bool) → Measure (StationaryGammaOutput wall)
  | false => (gammaMeasure a 1).prod (gammaMeasure b 1)
  | true => gammaMeasure b 1

/-- The interior Burke update and the diagonal update with one outgoing
vertical reciprocal. -/
@[expose] noncomputable def stationaryGammaBlockUpdate :
    (wall : Bool) → StationaryGammaInput wall → StationaryGammaOutput wall
  | false => stationaryGammaUpdate
  | true => id

theorem measurable_stationaryGammaBlockUpdate (wall : Bool) :
    Measurable (stationaryGammaBlockUpdate wall) := by
  cases wall
  · exact measurable_stationaryGammaUpdate
  · exact measurable_id

theorem map_stationaryGammaBlockUpdate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (wall : Bool) :
    (stationaryGammaInputLaw a b wall).map (stationaryGammaBlockUpdate wall) =
      stationaryGammaOutputLaw a b wall := by
  cases wall
  · exact map_stationaryGammaUpdate ha hb
  · exact Measure.map_id

/-- Independent bulk and diagonal update blocks yield independent outgoing
ratios with the same horizontal and vertical shapes. The product can be
over any index type. -/
theorem map_stationaryGammaBlocks {I : Type*} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (wall : I → Bool) :
    (Measure.infinitePi (fun i ↦ stationaryGammaInputLaw a b (wall i))).map
      (fun z i ↦ stationaryGammaBlockUpdate (wall i) (z i)) =
        Measure.infinitePi (fun i ↦ stationaryGammaOutputLaw a b (wall i)) := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  let inst (i : I) : IsProbabilityMeasure (stationaryGammaInputLaw a b (wall i)) := by
    generalize wall i = flag
    cases flag <;> unfold stationaryGammaInputLaw <;> infer_instance
  rw [Measure.infinitePi_map_pi _ (fun i ↦ measurable_stationaryGammaBlockUpdate (wall i))]
  simp_rw [map_stationaryGammaBlockUpdate ha hb]

/-- In weight coordinates the reciprocal update agrees with the two ratios
of the inclusive lattice recurrence. -/
theorem stationaryGammaUpdate_eq_reciprocal_ratios {x y w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    stationaryGammaUpdate ((x⁻¹, y⁻¹), w⁻¹) =
      ((w * (1 + x / y))⁻¹, (w * (1 + y / x))⁻¹) := by
  have hxy : 0 < x⁻¹ + y⁻¹ := by positivity
  have hxy₁ : 0 < 1 + x / y := by positivity
  have hxy₂ : 0 < 1 + y / x := by positivity
  apply Prod.ext <;> simp only [stationaryGammaUpdate, gammaSplit, gammaFractionTotal]
  · field_simp [hx.ne', hy.ne', hw.ne', hxy.ne', hxy₁.ne']
  · field_simp [hx.ne', hy.ne', hw.ne', hxy.ne', hxy₂.ne']
    ring

/-- Index zero is horizontal and index one is vertical in a bulk block.
The sole index of a wall block is vertical. -/
abbrev StationaryGammaArm (wall : Bool) := Fin (if wall then 1 else 2)

/-- The shape of each outgoing arm, indexed independently. -/
@[expose] noncomputable def stationaryGammaArmLaw (a b : ℝ) :
    (wall : Bool) → StationaryGammaArm wall → Measure ℝ
  | false => ![gammaMeasure a 1, gammaMeasure b 1]
  | true => fun _ ↦ gammaMeasure b 1

/-- Read the outgoing ratios of a single block as an indexed array. -/
@[expose] def stationaryGammaOutputEquiv :
    (wall : Bool) → StationaryGammaOutput wall ≃ᵐ (StationaryGammaArm wall → ℝ)
  | false => MeasurableEquiv.finTwoArrow.symm
  | true => (MeasurableEquiv.funUnique (Fin 1) ℝ).symm

theorem isProbabilityMeasure_stationaryGammaArmLaw {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (wall : Bool) (i : StationaryGammaArm wall) : IsProbabilityMeasure (stationaryGammaArmLaw a b wall i) := by
  cases wall
  · fin_cases i
    · exact isProbabilityMeasure_gammaMeasure ha zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one
  · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one

private theorem map_stationaryGammaOutputEquiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (wall : Bool) :
    (stationaryGammaOutputLaw a b wall).map (stationaryGammaOutputEquiv wall) =
      Measure.infinitePi (stationaryGammaArmLaw a b wall) := by
  let inst (i : StationaryGammaArm wall) : IsProbabilityMeasure (stationaryGammaArmLaw a b wall i) :=
    isProbabilityMeasure_stationaryGammaArmLaw ha hb wall i
  rw [Measure.infinitePi_eq_pi]
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  cases wall
  · exact (measurePreserving_finTwoArrow_vec (gammaMeasure a 1) (gammaMeasure b 1)).symm
      MeasurableEquiv.finTwoArrow |>.map_eq
  · exact (measurePreserving_funUnique (gammaMeasure b 1) (Fin 1)).symm
      (MeasurableEquiv.funUnique (Fin 1) ℝ) |>.map_eq

/-- Taking all outgoing arms together gives a product of the individual
gamma laws, including adjacent arms and all diagonal arms. -/
theorem map_stationaryGammaBlocks_arms {I : Type*} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (wall : I → Bool) :
    (Measure.infinitePi (fun i ↦ stationaryGammaInputLaw a b (wall i))).map
      (fun z (q : Σ i, StationaryGammaArm (wall i)) ↦ stationaryGammaOutputEquiv (wall q.1)
        (stationaryGammaBlockUpdate (wall q.1) (z q.1)) q.2) =
      Measure.infinitePi (fun q : Σ i, StationaryGammaArm (wall i) ↦ stationaryGammaArmLaw a b (wall q.1) q.2) := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let instOut (i : I) : IsProbabilityMeasure (stationaryGammaOutputLaw a b (wall i)) := by
    generalize wall i = flag
    cases flag <;> unfold stationaryGammaOutputLaw <;> infer_instance
  let instArm (i : I) (j : StationaryGammaArm (wall i)) :=
    isProbabilityMeasure_stationaryGammaArmLaw ha hb (wall i) j
  let f (z : (i : I) → StationaryGammaInput (wall i)) (i : I) :=
    stationaryGammaBlockUpdate (wall i) (z i)
  let g (z : (i : I) → StationaryGammaOutput (wall i)) (i : I) :=
    stationaryGammaOutputEquiv (wall i) (z i)
  let e := (MeasurableEquiv.piCurry (fun (i : I) (_ : StationaryGammaArm (wall i)) ↦ ℝ)).symm
  have hf : Measurable f := Measurable.of_eval fun i ↦
    (measurable_stationaryGammaBlockUpdate (wall i)).comp (measurable_pi_apply i)
  have hg : Measurable g := Measurable.of_eval fun i ↦
    (stationaryGammaOutputEquiv (wall i)).measurable.comp (measurable_pi_apply i)
  change (Measure.infinitePi _).map (e ∘ g ∘ f) = _
  rw [← Measure.map_map e.measurable (hg.comp hf), ← Measure.map_map hg hf,
    show (Measure.infinitePi (fun i ↦ stationaryGammaInputLaw a b (wall i))).map f = _ from
      map_stationaryGammaBlocks ha hb wall,
    Measure.infinitePi_map_pi _ (fun i ↦ (stationaryGammaOutputEquiv (wall i)).measurable)]
  simp_rw [map_stationaryGammaOutputEquiv ha hb]
  exact Measure.infinitePi_map_piCurry_symm (fun i ↦ stationaryGammaArmLaw a b (wall i))

/-- The first two bulk inputs are the horizontal and vertical reciprocals.
The third input, or the sole wall input, is fresh noise. -/
abbrev StationaryGammaInArm (wall : Bool) := Fin (if wall then 1 else 3)

/-- The independent scalar gamma inputs of one update block. -/
@[expose] noncomputable def stationaryGammaInArmLaw (a b : ℝ) :
    (wall : Bool) → StationaryGammaInArm wall → Measure ℝ
  | false => ![gammaMeasure a 1, gammaMeasure b 1, gammaMeasure (a + b) 1]
  | true => fun _ ↦ gammaMeasure b 1

theorem isProbabilityMeasure_stationaryGammaInArmLaw {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (wall : Bool) (i : StationaryGammaInArm wall) :
    IsProbabilityMeasure (stationaryGammaInArmLaw a b wall i) := by
  cases wall
  · fin_cases i
    · exact isProbabilityMeasure_gammaMeasure ha zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one

/-- Pack the independently indexed scalar inputs of one gamma update block. -/
@[expose] def stationaryGammaInputEquiv :
    (wall : Bool) → (StationaryGammaInArm wall → ℝ) ≃ᵐ StationaryGammaInput wall
  | false => ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)).trans
      MeasurableEquiv.prodComm
  | true => MeasurableEquiv.funUnique (Fin 1) ℝ

private theorem map_stationaryGammaInputEquiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (wall : Bool) :
    (Measure.infinitePi (stationaryGammaInArmLaw a b wall)).map (stationaryGammaInputEquiv wall) =
      stationaryGammaInputLaw a b wall := by
  let inst (i : StationaryGammaInArm wall) : IsProbabilityMeasure (stationaryGammaInArmLaw a b wall i) :=
    isProbabilityMeasure_stationaryGammaInArmLaw ha hb wall i
  rw [Measure.infinitePi_eq_pi]
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  cases wall
  · let instPair (j : Fin 2) : IsProbabilityMeasure (![gammaMeasure a 1, gammaMeasure b 1] j) := by
      fin_cases j
      · exact isProbabilityMeasure_gammaMeasure ha zero_lt_one
      · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one
    let splitLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
    let pair := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
    have hA := (measurePreserving_piFinSuccAbove (stationaryGammaInArmLaw a b false) (Fin.last 2)).map_eq
    have hμ : (fun j : Fin 2 ↦ stationaryGammaInArmLaw a b false ((Fin.last 2).succAbove j)) =
        ![gammaMeasure a 1, gammaMeasure b 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hμ] at hA
    have hPair : (Measure.pi ![gammaMeasure a 1, gammaMeasure b 1]).map pair =
        (gammaMeasure a 1).prod (gammaMeasure b 1) :=
      (measurePreserving_finTwoArrow_vec _ _).map_eq
    change (Measure.pi (stationaryGammaInArmLaw a b false)).map
        (Prod.swap ∘ Prod.map id pair ∘ splitLast) = _
    rw [← Measure.map_map measurable_swap ((measurable_id.prodMap pair.measurable).comp splitLast.measurable),
      ← Measure.map_map (measurable_id.prodMap pair.measurable) splitLast.measurable, hA,
      ← Measure.map_prod_map _ _ measurable_id pair.measurable, Measure.map_id, hPair]
    exact Measure.prod_swap
  · exact (measurePreserving_funUnique (gammaMeasure b 1) (Fin 1)).map_eq

/-- Grouping independent scalar gamma inputs by site gives independent
update blocks. -/
theorem map_stationaryGammaPackInputs {I : Type*} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (wall : I → Bool) :
    (Measure.infinitePi (fun p : Σ i, StationaryGammaInArm (wall i) ↦
      stationaryGammaInArmLaw a b (wall p.1) p.2)).map
      (fun z i ↦ stationaryGammaInputEquiv (wall i) (fun j ↦ z ⟨i,j⟩)) =
        Measure.infinitePi (fun i ↦ stationaryGammaInputLaw a b (wall i)) := by
  let inst (i : I) (j : StationaryGammaInArm (wall i)) :=
    isProbabilityMeasure_stationaryGammaInArmLaw ha hb (wall i) j
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : StationaryGammaInArm (wall i)) ↦ ℝ)
  let f (z : (i : I) → StationaryGammaInArm (wall i) → ℝ) (i : I) :=
    stationaryGammaInputEquiv (wall i) (z i)
  have hf : Measurable f := Measurable.of_eval fun i ↦
    (stationaryGammaInputEquiv (wall i)).measurable.comp (measurable_pi_apply i)
  change (Measure.infinitePi _).map (f ∘ e) = _
  rw [← Measure.map_map hf e.measurable,
    Measure.infinitePi_map_piCurry (fun i ↦ stationaryGammaInArmLaw a b (wall i)),
    Measure.infinitePi_map_pi _ (fun i ↦ (stationaryGammaInputEquiv (wall i)).measurable)]
  simp_rw [map_stationaryGammaInputEquiv ha hb]

end HalfSpaceKPZ.Polymer

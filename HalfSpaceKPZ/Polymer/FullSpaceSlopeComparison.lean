module

public import HalfSpaceKPZ.Polymer.FullStationaryProfileLaw
public import HalfSpaceKPZ.Polymer.FullSpaceTotalPositivity

/-! # Comparing spatial increments with Brownian initial data -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Retained source mass and a two-by-two minor bound the point increment
by the increment of the total source mass. -/
theorem logPointIncrement_le_logMassIncrement_of_retention
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hg₀ : ∀ x, 0 ≤ g x)
    (A : Set ℝ) (mA : MeasurableSet A) (hA : ∀ x ∈ A, b*f x ≤ a*g x) {q : ℝ} (hq : 0 < q)
    (hP : 0 < ∫ x, f x) (hQ : 0 < ∫ x, g x)
    (hRet : q*(∫ x, f x) ≤ ∫ x in A, f x) :
    log b-log a ≤ log (∫ x, g x)-log (∫ x, f x)-log q := by
  have hInt : b*(∫ x in A,f x) ≤ a*(∫ x in A,g x) := by
    rw [← integral_const_mul,← integral_const_mul]
    exact setIntegral_mono_on (hf.const_mul b).integrableOn
      (hg.const_mul a).integrableOn mA hA
  have hPart := integral_mono_measure
    (Measure.restrict_le_self (s := A)) (Eventually.of_forall hg₀) hg
  have hMul : b*(q*(∫ x, f x)) ≤ a*(∫ x, g x) :=
    ((mul_le_mul_of_nonneg_left hRet hb.le).trans hInt).trans
      (mul_le_mul_of_nonneg_left hPart ha.le)
  have hLog := log_le_log (mul_pos hb (mul_pos hq hP)) hMul
  rw [log_mul hb.ne' (mul_pos hq hP).ne',log_mul hq.ne' hP.ne',
    log_mul ha.ne' hQ.ne'] at hLog
  linarith

/-- Brownian source mass restricted to a measurable set of initial positions. -/
@[expose] def twoSidedStationarySHERestrictedMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (α y : ℝ) (A : Set ℝ)
    (z : BrownianPathPair × (NoiseTests → ℝ)) : ℝ :=
  ∫ x in A, twoSidedBrownianInitialWeight α x z.1 *
    F.kernel ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩ z.2

/-- At an ordered endpoint pair, retention of the positive source mass with
drift `αpos` and the negative source mass with drift `αneg` sandwiches the
narrow-wedge increment between stationary increments. Each error is
`-log q`, where `q` is the fraction of source mass retained. -/
theorem ae_fullSHE_logSpatialIncrement_sandwich {t x y : ℝ} (ht : 0 < t) (hxy : x ≤ y)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (αneg αpos : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ z ∂(brownianPathPairLaw.prod whiteNoiseLaw),
      let K (u v : ℝ) := F.kernel ⟨((u,0),(v,t)),mem_univ _,mem_univ _,ht⟩ z.2
      let P := fun a v => twoSidedStationarySHEPartition ht F a v z
      let D := log (K 0 y)-log (K 0 x)
      (q*P αpos x ≤ twoSidedStationarySHERestrictedMass ht F αpos x (Ici 0) z →
        D ≤ log (P αpos y)-log (P αpos x)-log q) ∧
      (q*P αneg y ≤ twoSidedStationarySHERestrictedMass ht F αneg y (Iic 0) z →
        log (P αneg y)-log (P αneg x)+log q ≤ D) := by
  filter_upwards [
    Measure.quasiMeasurePreserving_snd.ae (ae_continuousSHEVersion_full_totalPositive₂ F),
    Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full,
    (integrable_twoSidedStationarySHEIntegrand ht F mF αpos x).prod_left_ae,
    (integrable_twoSidedStationarySHEIntegrand ht F mF αpos y).prod_left_ae,
    (integrable_twoSidedStationarySHEIntegrand ht F mF αneg x).prod_left_ae,
    (integrable_twoSidedStationarySHEIntegrand ht F mF αneg y).prod_left_ae,
    ae_twoSidedStationarySHEPartition_pos ht F mF αpos x,
    ae_twoSidedStationarySHEPartition_pos ht F mF αpos y,
    ae_twoSidedStationarySHEPartition_pos ht F mF αneg x,
    ae_twoSidedStationarySHEPartition_pos ht F mF αneg y]
    with z hTP hpos hIxPos hIyPos hIxNeg hIyNeg hxPos hyPos hxNeg hyNeg K P D
  let W (a v u : ℝ) := twoSidedBrownianInitialWeight a u z.1*K u v
  have hW (a v u : ℝ) : 0 ≤ W a v u := mul_nonneg (exp_nonneg _) (hpos _).le
  have hK (u v : ℝ) : 0 < K u v := hpos _
  constructor
  · intro hRet
    refine logPointIncrement_le_logMassIncrement_of_retention
      (hK 0 x) (hK 0 y) (f := W αpos x) (g := W αpos y)
      hIxPos hIyPos (hW αpos y) (Ici 0) measurableSet_Ici ?_ hq hxPos hyPos hRet
    intro u hu
    have h := hTP 0 t ht 0 u x y hu hxy
    change K 0 y * K u x ≤ K 0 x * K u y at h
    calc
      _ = twoSidedBrownianInitialWeight αpos u z.1*(K 0 y*K u x) := by unfold W; ring
      _ ≤ twoSidedBrownianInitialWeight αpos u z.1*(K 0 x*K u y) :=
        mul_le_mul_of_nonneg_left h (exp_nonneg _)
      _ = _ := by unfold W; ring
  · intro hRet
    have h := logPointIncrement_le_logMassIncrement_of_retention
      (hK 0 y) (hK 0 x) (f := W αneg y) (g := W αneg x)
      hIyNeg hIxNeg (hW αneg x) (Iic 0) measurableSet_Iic (fun u hu => by
        have h := hTP 0 t ht u 0 x y hu hxy
        change K u y*K 0 x ≤ K u x*K 0 y at h
        calc
          _ = twoSidedBrownianInitialWeight αneg u z.1*(K u y*K 0 x) := by unfold W; ring
          _ ≤ twoSidedBrownianInitialWeight αneg u z.1*(K u x*K 0 y) :=
            mul_le_mul_of_nonneg_left h (exp_nonneg _)
          _ = _ := by unfold W; ring) hq hyNeg hxNeg hRet
    change log (K 0 x)-log (K 0 y) ≤ log (P αneg x)-log (P αneg y)-log q at h
    dsimp only [D]
    linarith

end HalfSpaceKPZ.Polymer

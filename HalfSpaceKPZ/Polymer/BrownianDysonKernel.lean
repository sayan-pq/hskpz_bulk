module

public import HalfSpaceKPZ.Polymer.GelfandTsetlinHeatIntertwining
import HalfSpaceKPZ.Polymer.BrownianBridgeChamberPositivity
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-! # Markov normalization of the Brownian Dyson transition -/

noncomputable section
public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem vandermonde_det_pos_of_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- The Dyson density extended by zero to unordered arriving rows. -/
@[expose] def brownianDysonDensity {n : ℕ} (T : ℝ≥0) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  if StrictMono y then ENNReal.ofReal (brownianDysonTransitionDensity T x y) else 0

/-- The row-link density extended by zero off the interlacing region. -/
@[expose] def gelfandTsetlinLinkDensity {n : ℕ} (x : Fin (n+1) → ℝ) (z : Fin n → ℝ) : ℝ≥0∞ := by
  classical
  exact if z ∈ gelfandTsetlinInterlacingRow x then ENNReal.ofReal (gelfandTsetlinRowDensity x z) else 0

private theorem measurableSet_strictMono_rows (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
  have he : {y : Fin n → ℝ | StrictMono y} = ⋂ (i : Fin n) (j : Fin n),
      {y | i < j → y i < y j} := by
    ext y
    simp only [StrictMono,mem_ofPred_eq,mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i < j
  · simpa only [hij,true_implies] using
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
  · simp [hij]

private theorem measurable_vandermonde_det (n : ℕ) :
    Measurable (fun y : Fin n → ℝ ↦ (Matrix.vandermonde y).det) := by
  classical
  simp only [Matrix.det_apply',Matrix.vandermonde,Matrix.of_apply]
  refine Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply (σ i)).pow_const _

/-- Joint measurability of the candidate Dyson transition density. -/
theorem measurable_brownianDysonDensity {n : ℕ} (T : ℝ≥0) :
    Measurable (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ brownianDysonDensity T w.1 w.2) := by
  unfold brownianDysonDensity
  refine Measurable.ite ((measurableSet_strictMono_rows n).preimage measurable_snd) ?_ measurable_const
  refine Measurable.ennreal_ofReal ?_
  unfold brownianDysonTransitionDensity brownianDeterminantTransition
  apply Measurable.mul (((measurable_vandermonde_det n).comp measurable_snd).div
    ((measurable_vandermonde_det n).comp measurable_fst))
  classical
  simp only [Matrix.det_apply',Matrix.of_apply]
  refine Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ?_
  refine Finset.measurable_prod _ fun i _ ↦ (continuous_heatKernel T).measurable.comp ?_
  exact ((measurable_pi_apply i).comp measurable_snd).sub
    ((measurable_pi_apply (σ i)).comp measurable_fst)

/-- Joint measurability of the Gelfand–Tsetlin row-link density. -/
theorem measurable_gelfandTsetlinLinkDensity (n : ℕ) :
    Measurable (fun w : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ gelfandTsetlinLinkDensity w.1 w.2) := by
  let S : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {w | w.2 ∈ gelfandTsetlinInterlacingRow w.1}
  have he : S = ⋂ i : Fin n, {w | w.1 i.castSucc < w.2 i ∧ w.2 i < w.1 i.succ} := by
    ext w
    simp only [S,gelfandTsetlinInterlacingRow,mem_ofPred_eq,Set.mem_pi,mem_univ,true_implies,mem_Ioo,mem_iInter]
  have mS : MeasurableSet S := by
    rw [he]
    refine MeasurableSet.iInter fun i ↦ ?_
    have a : Measurable (fun w : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ w.1 i.castSucc) :=
      (measurable_pi_apply i.castSucc).comp measurable_fst
    have b : Measurable (fun w : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ w.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have c : Measurable (fun w : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ w.1 i.succ) :=
      (measurable_pi_apply i.succ).comp measurable_fst
    exact (measurableSet_lt a b).inter (measurableSet_lt b c)
  unfold gelfandTsetlinLinkDensity
  refine Measurable.ite mS ?_ measurable_const
  unfold gelfandTsetlinRowDensity
  exact ((measurable_const.mul ((measurable_vandermonde_det n).comp measurable_snd)).div
    ((measurable_vandermonde_det (n+1)).comp measurable_fst)).ennreal_ofReal

private theorem gelfandTsetlinRowDensity_nonneg {n : ℕ} {x : Fin (n+1) → ℝ} {z : Fin n → ℝ}
    (hx : StrictMono x) (hz : StrictMono z) : 0 ≤ gelfandTsetlinRowDensity x z := by
  unfold gelfandTsetlinRowDensity
  exact div_nonneg (mul_nonneg (by positivity) (vandermonde_det_pos_of_strictMono hz).le)
    (vandermonde_det_pos_of_strictMono hx).le

private theorem integrable_det_heatColumns {n : ℕ} (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j)) :
    Integrable (fun y : Fin n → ℝ ↦ (Matrix.of fun i j ↦ f i j (y j)).det) := by
  classical
  rw [volume_pi]
  simp only [Matrix.det_apply',Matrix.of_apply]
  exact integrable_finsetSum _ fun σ _ ↦ (Integrable.fintype_prod fun i ↦ hf (σ i) i).const_mul _

private theorem integrable_heatKernel_center (T : ℝ≥0) (x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel T (y-x)) := by
  convert integrable_gaussianPDFReal x T using 1
  funext y
  simp only [heatKernel,gaussianPDFReal,sub_zero]

private theorem integrable_brownianDeterminantTransition_right {n : ℕ} (T : ℝ≥0) (x : Fin n → ℝ) :
    Integrable (brownianDeterminantTransition T x) :=
  integrable_det_heatColumns (fun i _ y ↦ heatKernel T (y-x i)) (fun i _ ↦ integrable_heatKernel_center T (x i))

private theorem integrable_brownianDeterminantTransition_left {n : ℕ} (T : ℝ≥0) (z : Fin n → ℝ) :
    Integrable (fun y ↦ brownianDeterminantTransition T y z) := by
  have H (i : Fin n) : Integrable (fun y : ℝ ↦ heatKernel T (z i-y)) := by
    convert integrable_heatKernel_center T (z i) using 1
    funext y
    rw [show z i-y = -(y-z i) by ring,heatKernel_neg]
  have h := integrable_det_heatColumns (fun i _ y ↦ heatKernel T (z i-y)) (fun i _ ↦ H i)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  change (Matrix.of fun i j ↦ heatKernel T (z i-y j)).det =
    (Matrix.of fun i j ↦ heatKernel T (z j-y i)).det
  rw [← Matrix.det_transpose,Matrix.transpose_of]

/-- The candidate Gelfand–Tsetlin row link has mass one. -/
theorem lintegral_gelfandTsetlinLinkDensity {n : ℕ} {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    (∫⁻ z, gelfandTsetlinLinkDensity x z) = 1 := by
  have mS := measurableSet_gelfandTsetlinInterlacingRow x
  have hd : gelfandTsetlinLinkDensity x = (gelfandTsetlinInterlacingRow x).indicator
      (fun z ↦ ENNReal.ofReal (gelfandTsetlinRowDensity x z)) := by
    funext z
    by_cases h : z ∈ gelfandTsetlinInterlacingRow x
    · rw [gelfandTsetlinLinkDensity,ite_eq_left h,indicator_of_mem h]
    · rw [gelfandTsetlinLinkDensity,ite_eq_right h,indicator_of_notMem h]
  rw [hd,lintegral_indicator mS]
  have hi : IntegrableOn (gelfandTsetlinRowDensity x) (gelfandTsetlinInterlacingRow x) := by
    unfold gelfandTsetlinRowDensity
    have hDet : Continuous (fun z : Fin n → ℝ ↦ (Matrix.vandermonde z).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      change Continuous (fun z : Fin n → ℝ ↦ z i^j.val)
      exact (continuous_pow j.val).comp (continuous_apply i)
    have hc : IsCompact (Set.univ.pi (fun i : Fin n ↦ Icc (x i.castSucc) (x i.succ))) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    apply (((hDet.const_mul _).div_const _).continuousOn.integrableOn_compact hc).mono_set
    exact fun y hy i hi ↦ Ioo_subset_Icc_self (hy i hi)
  -- The integration domain is bounded by the adjacent entries of the top row.
  have hn : 0 ≤ᵐ[volume.restrict (gelfandTsetlinInterlacingRow x)] gelfandTsetlinRowDensity x := by
    exact (ae_restrict_iff' mS).2 (ae_of_all _ fun z hz ↦
      gelfandTsetlinRowDensity_nonneg hx (strictMono_of_mem_gelfandTsetlinInterlacingRow hz))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  change ENNReal.ofReal (∫ z in gelfandTsetlinInterlacingRow x,
    (n.factorial:ℝ)*(Matrix.vandermonde z).det/(Matrix.vandermonde x).det) = 1
  rw [integral_gelfandTsetlinInterlacingRow_density hx,ENNReal.ofReal_one]

private theorem brownianDysonTransitionDensity_nonneg {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0 ≤ brownianDysonTransitionDensity T x y := by
  unfold brownianDysonTransitionDensity
  exact mul_nonneg (div_nonneg (vandermonde_det_pos_of_strictMono hy).le
    (vandermonde_det_pos_of_strictMono hx).le) (brownianDeterminantTransition_pos hT x y hx hy).le

private theorem strictMono_upper_of_interlaces {n : ℕ} {x : Fin (n+1) → ℝ} {z : Fin n → ℝ}
    (hz : z ∈ gelfandTsetlinInterlacingRow x) : StrictMono x := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := hz i (mem_univ _)
  exact h.1.trans h.2

/-- The neighboring-rank intertwining holds for the nonnegative densities
with their full support restrictions. -/
theorem lintegral_brownianDysonDensity_rowLink {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {x : Fin (n+1) → ℝ} (hx : StrictMono x) (z : Fin n → ℝ) :
    (∫⁻ y, brownianDysonDensity T x y*gelfandTsetlinLinkDensity y z) =
      ∫⁻ y, gelfandTsetlinLinkDensity x y*brownianDysonDensity T y z := by
  by_cases hz : StrictMono z
  · let C := gelfandTsetlinRowDensity x z
    have hC : 0 ≤ C := gelfandTsetlinRowDensity_nonneg hx hz
    have hX := (vandermonde_det_pos_of_strictMono hx).ne'
    let L := gelfandTsetlinUpperRows z
    let R := gelfandTsetlinInterlacingRow x
    have mL : MeasurableSet L := measurableSet_gelfandTsetlinUpperRows z
    have mR : MeasurableSet R := measurableSet_gelfandTsetlinInterlacingRow x
    have hL : (fun y ↦ brownianDysonDensity T x y*gelfandTsetlinLinkDensity y z) =
        L.indicator (fun y ↦ ENNReal.ofReal (C*brownianDeterminantTransition T x y)) := by
      funext y
      by_cases hy : y ∈ L
      · have hY := mem_gelfandTsetlinUpperRows_iff.mp hy
        have hyMono := strictMono_upper_of_interlaces hY
        have hDy := brownianDysonTransitionDensity_nonneg hT hx hyMono
        rw [indicator_of_mem hy,brownianDysonDensity,ite_eq_left hyMono,
          gelfandTsetlinLinkDensity,ite_eq_left hY,← ENNReal.ofReal_mul hDy]
        congr 1
        have hn := (vandermonde_det_pos_of_strictMono hyMono).ne'
        simp only [C,brownianDysonTransitionDensity,gelfandTsetlinRowDensity]
        field_simp
      · rw [indicator_of_notMem hy,gelfandTsetlinLinkDensity,
          ite_eq_right (fun h ↦ hy (mem_gelfandTsetlinUpperRows_iff.mpr h)),mul_zero]
    have hR : (fun y ↦ gelfandTsetlinLinkDensity x y*brownianDysonDensity T y z) =
        R.indicator (fun y ↦ ENNReal.ofReal (C*brownianDeterminantTransition T y z)) := by
      funext y
      by_cases hy : y ∈ R
      · have hyMono := strictMono_of_mem_gelfandTsetlinInterlacingRow hy
        have hGt := gelfandTsetlinRowDensity_nonneg hx hyMono
        rw [indicator_of_mem hy,brownianDysonDensity,ite_eq_left hz,
          gelfandTsetlinLinkDensity,ite_eq_left hy,← ENNReal.ofReal_mul hGt]
        congr 1
        have hn := (vandermonde_det_pos_of_strictMono hyMono).ne'
        simp only [C,brownianDysonTransitionDensity,gelfandTsetlinRowDensity]
        field_simp
      · rw [indicator_of_notMem hy,gelfandTsetlinLinkDensity,ite_eq_right hy,zero_mul]
    rw [hL,hR,lintegral_indicator mL,lintegral_indicator mR]
    have iL : IntegrableOn (fun y ↦ C*brownianDeterminantTransition T x y) L :=
      ((integrable_brownianDeterminantTransition_right T x).const_mul C).integrableOn
    have iR : IntegrableOn (fun y ↦ C*brownianDeterminantTransition T y z) R :=
      ((integrable_brownianDeterminantTransition_left T z).const_mul C).integrableOn
    have hnL : 0 ≤ᵐ[volume.restrict L] (fun y ↦ C*brownianDeterminantTransition T x y) :=
      (ae_restrict_iff' mL).2 (ae_of_all _ fun y hy ↦
        mul_nonneg hC (brownianDeterminantTransition_pos hT x y hx
          (strictMono_upper_of_interlaces (mem_gelfandTsetlinUpperRows_iff.mp hy))).le)
    have hnR : 0 ≤ᵐ[volume.restrict R] (fun y ↦ C*brownianDeterminantTransition T y z) :=
      (ae_restrict_iff' mR).2 (ae_of_all _ fun y hy ↦
        mul_nonneg hC (brownianDeterminantTransition_pos hT y z
          (strictMono_of_mem_gelfandTsetlinInterlacingRow hy) hz).le)
    rw [← ofReal_integral_eq_lintegral_ofReal iL hnL,← ofReal_integral_eq_lintegral_ofReal iR hnR,
      integral_const_mul,integral_const_mul]
    exact congrArg (fun a ↦ ENNReal.ofReal (C*a)) (integral_brownianDeterminantTransition_interlacing hT hx hz)
  · have hL (y : Fin (n+1) → ℝ) : gelfandTsetlinLinkDensity y z = 0 := by
      rw [gelfandTsetlinLinkDensity,ite_eq_right]
      exact fun h ↦ hz (strictMono_of_mem_gelfandTsetlinInterlacingRow h)
    simp only [hL,mul_zero,lintegral_zero,brownianDysonDensity,ite_eq_right hz]

/-- The Vandermonde Doob transition of Brownian motion has mass one on
every ordered chamber, in every rank. -/
theorem lintegral_brownianDysonDensity {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {x : Fin n → ℝ} (hx : StrictMono x) :
    (∫⁻ y, brownianDysonDensity T x y) = 1 := by
  induction n with
  | zero =>
      have h (y : Fin 0 → ℝ) : StrictMono y := fun i ↦ Fin.elim0 i
      simp only [brownianDysonDensity,ite_eq_left (h _),brownianDysonTransitionDensity,
        Matrix.det_isEmpty,brownianDeterminantTransition,div_one,one_mul,ENNReal.ofReal_one]
      rw [lintegral_const,volume_pi,Measure.pi_univ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  | succ n ih =>
      let L (w : (Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
        brownianDysonDensity T x w.1*gelfandTsetlinLinkDensity w.1 w.2
      let R (w : (Fin n → ℝ) × (Fin n → ℝ)) :=
        gelfandTsetlinLinkDensity x w.1*brownianDysonDensity T w.1 w.2
      have mL : Measurable L := ((measurable_brownianDysonDensity T).comp
        (measurable_const.prodMk measurable_fst)).mul (measurable_gelfandTsetlinLinkDensity n)
      have mR : Measurable R := ((measurable_gelfandTsetlinLinkDensity n).comp
        (measurable_const.prodMk measurable_fst)).mul (measurable_brownianDysonDensity T)
      calc
        _ = ∫⁻ y, ∫⁻ z, L (y,z) := by
          apply lintegral_congr
          intro y
          change brownianDysonDensity T x y = ∫⁻ z, brownianDysonDensity T x y*gelfandTsetlinLinkDensity y z
          by_cases hy : StrictMono y
          · have mD : Measurable (gelfandTsetlinLinkDensity y) :=
              (measurable_gelfandTsetlinLinkDensity n).comp measurable_prodMk_left
            rw [lintegral_const_mul _ mD,lintegral_gelfandTsetlinLinkDensity hy,mul_one]
          · simp only [brownianDysonDensity,ite_eq_right hy,zero_mul,lintegral_zero]
        _ = ∫⁻ z, ∫⁻ y, L (y,z) := by
          rw [← lintegral_prod L mL.aemeasurable,lintegral_prod_symm' L mL]
        _ = ∫⁻ z, ∫⁻ y, R (y,z) :=
          lintegral_congr (lintegral_brownianDysonDensity_rowLink hT hx)
        _ = ∫⁻ y, ∫⁻ z, R (y,z) := by
          rw [← lintegral_prod_symm' R mR,lintegral_prod R mR.aemeasurable]
        _ = ∫⁻ y, gelfandTsetlinLinkDensity x y := by
          apply lintegral_congr
          intro y
          change (∫⁻ z, gelfandTsetlinLinkDensity x y*brownianDysonDensity T y z) = _
          by_cases hy : y ∈ gelfandTsetlinInterlacingRow x
          · have mD : Measurable (brownianDysonDensity T y) :=
              (measurable_brownianDysonDensity T).comp measurable_prodMk_left
            rw [lintegral_const_mul _ mD,ih (strictMono_of_mem_gelfandTsetlinInterlacingRow hy),mul_one]
          · simp only [gelfandTsetlinLinkDensity,ite_eq_right hy,zero_mul,lintegral_zero]
        _ = 1 := lintegral_gelfandTsetlinLinkDensity hx

/-- The Dyson transition kernel. Unordered inputs are assigned a point
mass so that the kernel is defined on the entire configuration space. -/
def brownianDysonKernel {n : ℕ} (T : ℝ≥0) : Kernel (Fin n → ℝ) (Fin n → ℝ) := by
  classical
  exact Kernel.piecewise (measurableSet_strictMono_rows n)
    ((Kernel.const _ volume).withDensity (brownianDysonDensity T)) (Kernel.deterministic id measurable_id)

/-- The Gelfand–Tsetlin row link, with a point mass assigned to inputs
outside the ordered chamber. -/
def gelfandTsetlinRowKernel (n : ℕ) : Kernel (Fin (n+1) → ℝ) (Fin n → ℝ) := by
  classical
  exact Kernel.piecewise (measurableSet_strictMono_rows (n+1))
    ((Kernel.const _ volume).withDensity gelfandTsetlinLinkDensity)
    (Kernel.deterministic (fun _ ↦ 0) measurable_const)

theorem brownianDysonKernel_apply_of_strictMono {n : ℕ} (T : ℝ≥0) {x : Fin n → ℝ}
    (hx : StrictMono x) : brownianDysonKernel T x = volume.withDensity (brownianDysonDensity T x) := by
  classical
  rw [brownianDysonKernel,Kernel.piecewise_apply,ite_eq_left (show x ∈ _ from hx),
    Kernel.withDensity_apply _ (measurable_brownianDysonDensity T),Kernel.const_apply]

theorem gelfandTsetlinRowKernel_apply_of_strictMono {n : ℕ} {x : Fin (n+1) → ℝ}
    (hx : StrictMono x) : gelfandTsetlinRowKernel n x = volume.withDensity (gelfandTsetlinLinkDensity x) := by
  classical
  rw [gelfandTsetlinRowKernel,Kernel.piecewise_apply,ite_eq_left (show x ∈ _ from hx),
    Kernel.withDensity_apply _ (measurable_gelfandTsetlinLinkDensity n),Kernel.const_apply]

theorem isMarkovKernel_brownianDysonKernel {n : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianDysonKernel (n := n) T) := by
  constructor
  intro x
  constructor
  classical
  by_cases hx : StrictMono x
  · rw [brownianDysonKernel_apply_of_strictMono T hx,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,lintegral_brownianDysonDensity hT hx]
  · rw [brownianDysonKernel,Kernel.piecewise_apply,ite_eq_right (show x ∉ _ from hx),Kernel.deterministic_apply]
    exact Measure.dirac_apply_of_mem (mem_univ _)

instance (n : ℕ) : IsMarkovKernel (gelfandTsetlinRowKernel n) := by
  constructor
  intro x
  constructor
  classical
  by_cases hx : StrictMono x
  · rw [gelfandTsetlinRowKernel_apply_of_strictMono hx,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,lintegral_gelfandTsetlinLinkDensity hx]
  · rw [gelfandTsetlinRowKernel,Kernel.piecewise_apply,ite_eq_right (show x ∉ _ from hx),Kernel.deterministic_apply]
    exact Measure.dirac_apply_of_mem (mem_univ _)

end HalfSpaceKPZ.Polymer

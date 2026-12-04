module

public import HalfSpaceKPZ.Probability.OrderedFieldSections
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.Positivity

/-! # The Itô isometry on adapted random fields -/

noncomputable section

public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace HalfSpaceKPZ

/-- The square-integrable space-time field with values in the noise
Hilbert space. -/
abbrev NoiseFieldL2 := Lp (Lp ℝ 2 whiteNoiseLaw) 2 (volume : Measure SpaceTime)

private def orderedFieldSection {n : ℕ} (F : OrderedWienerTests (n+1)) (w : SpaceTime) :
    Lp ℝ 2 whiteNoiseLaw :=
  orderedWienerIntegral n (orderedLastSlice F w)

private theorem stronglyMeasurable_orderedFieldSection {n : ℕ} (F : OrderedWienerTests (n+1)) :
    StronglyMeasurable (orderedFieldSection F) :=
  (orderedWienerIntegral n).continuous.comp_stronglyMeasurable (stronglyMeasurable_orderedLastSlice F)

private theorem memLp_orderedFieldSection {n : ℕ} (F : OrderedWienerTests (n+1)) :
    MemLp (orderedFieldSection F) 2 volume := by
  apply (integrable_norm_rpow_iff (stronglyMeasurable_orderedFieldSection F).aestronglyMeasurable
    (by norm_num) (by norm_num)).mp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, orderedFieldSection, LinearIsometry.norm_map] using
    (integrable_and_integral_norm_sq_orderedLastSlice F).1

private theorem ae_orderedLastSlice_add {n : ℕ} (F G : OrderedWienerTests (n+1)) :
    orderedLastSlice (F+G) =ᵐ[volume] orderedLastSlice F + orderedLastSlice G := by
  filter_upwards [ae_coeFn_orderedLastSlice F (Filter.EventuallyEq.rfl),
    ae_coeFn_orderedLastSlice G (Filter.EventuallyEq.rfl),
    ae_coeFn_orderedLastSlice (F+G) (Lp.coeFn_add F.val G.val)] with w hF hG hFG
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hF,hG,hFG,Lp.coeFn_add (orderedLastSlice F w).val (orderedLastSlice G w).val]
    with z h₁ h₂ h₃ h₄
  change (orderedLastSlice (F+G) w).val z =
    ((orderedLastSlice F w).val + (orderedLastSlice G w).val) z
  rw [h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂]

private theorem ae_orderedLastSlice_smul {n : ℕ} (c : ℝ) (F : OrderedWienerTests (n+1)) :
    orderedLastSlice (c • F) =ᵐ[volume] c • orderedLastSlice F := by
  filter_upwards [ae_coeFn_orderedLastSlice F (Filter.EventuallyEq.rfl),
    ae_coeFn_orderedLastSlice (c • F) (Lp.coeFn_smul c F.val)] with w hF hCF
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hF,hCF,Lp.coeFn_smul c (orderedLastSlice F w).val] with z h₁ h₂ h₃
  change (orderedLastSlice (c • F) w).val z = (c • (orderedLastSlice F w).val) z
  rw [h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁]

/-- Apply the order-n Wiener integral in each section of a coefficient with
n earlier insertions and one final integration point. -/
def orderedFieldTerm (n : ℕ) : OrderedWienerTests (n+1) →ₗᵢ[ℝ] NoiseFieldL2 where
  toFun F := (memLp_orderedFieldSection F).toLp (orderedFieldSection F)
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(memLp_orderedFieldSection (F+G)).coeFn_toLp, (memLp_orderedFieldSection F).coeFn_toLp,
      (memLp_orderedFieldSection G).coeFn_toLp,ae_orderedLastSlice_add F G,
      Lp.coeFn_add ((memLp_orderedFieldSection F).toLp _) ((memLp_orderedFieldSection G).toLp _)]
      with w hFG hF hG hS hAdd
    rw [hFG,hAdd,Pi.add_apply,hF,hG]
    exact (congrArg (orderedWienerIntegral n) hS).trans (map_add (orderedWienerIntegral n) _ _)
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [(memLp_orderedFieldSection (c • F)).coeFn_toLp,(memLp_orderedFieldSection F).coeFn_toLp,
      ae_orderedLastSlice_smul c F, Lp.coeFn_smul c ((memLp_orderedFieldSection F).toLp _)]
      with w hCF hF hS hMul
    rw [RingHom.id_apply,hCF,hMul,Pi.smul_apply,hF]
    exact (congrArg (orderedWienerIntegral n) hS).trans (map_smul (orderedWienerIntegral n) _ _)
  norm_map' F := by
    change ‖(memLp_orderedFieldSection F).toLp (orderedFieldSection F)‖ = ‖F‖
    rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (stronglyMeasurable_orderedFieldSection F).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,orderedFieldSection,LinearIsometry.norm_map]
    rw [(integrable_and_integral_norm_sq_orderedLastSlice F).2, ← one_div, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]

theorem coeFn_orderedFieldTerm {n : ℕ} (F : OrderedWienerTests (n+1)) :
    ⇑(orderedFieldTerm n F) =ᵐ[volume]
      fun w ↦ orderedWienerIntegral n (orderedLastSlice F w) :=
  (memLp_orderedFieldSection F).coeFn_toLp

private theorem orthogonalFamily_orderedFieldTerm :
    OrthogonalFamily ℝ (fun n ↦ OrderedWienerTests (n+1)) orderedFieldTerm := by
  intro i j h F G
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [coeFn_orderedFieldTerm F,coeFn_orderedFieldTerm G] with w hF hG
  rw [hF,hG]
  exact inner_orderedWienerIntegral_eq_zero h _ _

/-- An adapted coefficient sequence determines an actual square-integrable
random field by applying earlier-order Wiener integration on each section. -/
def adaptedChaosField : AdaptedChaosTests →ₗᵢ[ℝ] NoiseFieldL2 :=
  orthogonalFamily_orderedFieldTerm.linearIsometry

theorem adaptedChaosField_apply (F : AdaptedChaosTests) :
    adaptedChaosField F = ∑' n, orderedFieldTerm n (F n) := by
  unfold adaptedChaosField OrthogonalFamily.linearIsometry
  rfl

/-- The closed L² space of adapted random fields represented by their
ordered coefficients. -/
abbrev AdaptedNoiseField := LinearMap.range adaptedChaosField.toLinearMap

/-- The stochastic integral is an isometry on adapted random fields. -/
def orderedFieldItoIntegral : AdaptedNoiseField →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  adaptedChaosItoIntegral.comp adaptedChaosField.equivRange.symm.toLinearIsometry

theorem orderedFieldItoIntegral_adaptedChaosField (F : AdaptedChaosTests) :
    orderedFieldItoIntegral (adaptedChaosField.equivRange F) = adaptedChaosItoIntegral F := by
  change adaptedChaosItoIntegral (adaptedChaosField.equivRange.symm (adaptedChaosField.equivRange F)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- A single earlier-chaos coefficient times a future noise test is an
elementary predictable field. Its stochastic integral is the past random
variable times the linear white-noise increment. -/
theorem orderedFieldItoIntegral_splice_one {n : ℕ} (r : ℝ)
    (F : OrderedWienerTestsWithin n (timesBefore r)) (G : OrderedWienerTestsWithin 1 (timesAfter r)) :
    let c : AdaptedChaosTests := lp.single 2 n (orderedSplice r F G)
    let Y : AdaptedNoiseField := adaptedChaosField.equivRange c
    (⇑Y.val =ᵐ[volume] fun w ↦ G.val (fun _ ↦ w) •
      (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F).val) ∧
    (⇑(orderedFieldItoIntegral Y) =ᵐ[whiteNoiseLaw] fun ω ↦
      (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F).val ω *
        whiteNoiseIntegral (Lp.compMeasurePreserving _ measurePreserving_finOne_const G.val) ω) := by
  classical
  let c : AdaptedChaosTests := lp.single 2 n (orderedSplice r F G)
  let Y : AdaptedNoiseField := adaptedChaosField.equivRange c
  have hsingle (i : ℕ) (hi : i ≠ n) : c i = 0 := lp.single_apply_ne _ _ _ hi
  refine ⟨?_,?_⟩
  · change ⇑(adaptedChaosField c) =ᵐ[volume] _
    rw [adaptedChaosField_apply, tsum_eq_single n (fun i hi ↦ by rw [hsingle i hi,map_zero]),
      show c n = orderedSplice r F G from lp.single_apply_self _ _ _]
    let F' : OrderedWienerTests n := ⟨F.val,supportedL2_mono volume
      (orderedSimplexWithin_subset n (timesBefore r)) F.property⟩
    have hRep := ae_coeFn_orderedLastSlice (orderedSplice r F G) (coeFn_orderedSplice F G)
    filter_upwards [hRep,coeFn_orderedFieldTerm (orderedSplice r F G)] with w hw hY
    rw [hY]
    change orderedWienerIntegral n (orderedLastSlice (orderedSplice r F G) w) =
      G.val (fun _ ↦ w) • orderedWienerIntegral n F'
    rw [← map_smul]
    apply congrArg (orderedWienerIntegral n)
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hw,Lp.coeFn_smul (G.val (fun _ ↦ w)) F'.val] with z hz hs
    change (orderedLastSlice (orderedSplice r F G) w).val z = (G.val (fun _ ↦ w) • F'.val) z
    rw [hz,hs,Pi.smul_apply,smul_eq_mul]
    change F.val _ * G.val _ = G.val (fun _ ↦ w) * F.val z
    have hG : (fun j : Fin 1 ↦ Fin.snoc (α := fun _ ↦ SpaceTime) z w (j.natAdd n)) =
        (fun _ : Fin 1 ↦ w) := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact Fin.snoc_last _ _
    have hF : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ SpaceTime) z w (i.castAdd 1)) = z :=
      funext fun i ↦ Fin.snoc_castSucc _ _ i
    rw [hF,hG,mul_comm]
  · change ⇑(orderedFieldItoIntegral (adaptedChaosField.equivRange c)) =ᵐ[whiteNoiseLaw] _
    rw [orderedFieldItoIntegral_adaptedChaosField, adaptedChaosItoIntegral_apply,
      tsum_eq_single n (fun i hi ↦ by rw [hsingle i hi,map_zero]),
      show c n = orderedSplice r F G from lp.single_apply_self _ _ _]
    exact orderedIto_splice_one r F G

end HalfSpaceKPZ

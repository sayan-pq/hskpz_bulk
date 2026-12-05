module

public import HalfSpaceKPZ.Polymer.BrownianContactReflection
public import HalfSpaceKPZ.Probability.BrownianBridgeDensity
public import HalfSpaceKPZ.Heat.ChainIntegrands
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Chamber-supported Brownian endpoint tests

Antisymmetrizing tests supported inside the ordered chamber separates the
killed Brownian endpoint law from the contribution of colliding paths.
-/

noncomputable section
public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {n : ℕ}

/-- Strictly increasing endpoint vectors. -/
@[expose] def brownianOrderedChamber (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

/-- The alternating sum of a test over permutations of its coordinates. -/
@[expose] def antisymmetrizeEndpointTest (g : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (↑(σ.sign : ℤ) : ℝ)*g (z ∘ σ)

private theorem abs_real_perm_sign (σ : Equiv.Perm (Fin n)) : |(↑(σ.sign : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

private theorem dist_endpoint_permute_le (σ : Equiv.Perm (Fin n)) (z w : Fin n → ℝ) :
    dist (z ∘ σ) (w ∘ σ) ≤ dist z w := by
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  exact (dist_pi_le_iff dist_nonneg).1 (le_refl (dist z w)) (σ i)

theorem lipschitzWith_antisymmetrizeEndpointTest {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ}
    (hg : LipschitzWith L g) :
    LipschitzWith ((Fintype.card (Equiv.Perm (Fin n)):ℝ≥0)*L) (antisymmetrizeEndpointTest g) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq,antisymmetrizeEndpointTest,antisymmetrizeEndpointTest,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [← mul_sub,abs_mul,abs_real_perm_sign,one_mul,NNReal.coe_mul,NNReal.coe_natCast]
  calc
    ∑ σ : Equiv.Perm (Fin n), |g (z ∘ σ) - g (w ∘ σ)| ≤
        ∑ _ : Equiv.Perm (Fin n), (L:ℝ)*dist z w := by
      apply sum_le_sum
      intro σ _
      rw [← Real.dist_eq]
      exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_endpoint_permute_le σ z w) L.coe_nonneg)
    _ = _ := by simp [mul_assoc]

private theorem abs_antisymmetrizeEndpointTest_le {g : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hg : ∀ z, |g z| ≤ B) (z : Fin n → ℝ) :
    |antisymmetrizeEndpointTest g z| ≤ Fintype.card (Equiv.Perm (Fin n))*B := by
  unfold antisymmetrizeEndpointTest
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_real_perm_sign,one_mul]
  simpa using (sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin n)))) ↦ hg (z ∘ σ) :
    ∑ σ : Equiv.Perm (Fin n), |g (z ∘ σ)| ≤ ∑ _ : Equiv.Perm (Fin n), B)

theorem antisymmetrizeEndpointTest_swap (g : (Fin n → ℝ) → ℝ) {l r : Fin n} (h : l ≠ r)
    (z : Fin n → ℝ) :
    antisymmetrizeEndpointTest g (z ∘ Equiv.swap l r) = -antisymmetrizeEndpointTest g z := by
  let τ := Equiv.swap l r
  let e := Equiv.mulLeft τ⁻¹
  rw [antisymmetrizeEndpointTest,antisymmetrizeEndpointTest,← Equiv.sum_comp e,← sum_neg_distrib]
  apply sum_congr rfl
  intro σ _
  have he : (z ∘ τ) ∘ e σ = z ∘ σ := by
    funext i
    change z ((τ*(τ⁻¹*σ)) i) = z (σ i)
    rw [← mul_assoc,mul_inv_cancel,one_mul]
  have hsign : ↑((e σ).sign : ℤ) = -(↑(σ.sign : ℤ) : ℝ) := by
    change (↑((τ⁻¹*σ).sign : ℤ) : ℝ) = _
    rw [Equiv.Perm.sign_mul,map_inv,show Equiv.Perm.sign τ = -1 from Equiv.Perm.sign_swap h]
    simp
  change (↑((e σ).sign : ℤ) : ℝ)*g ((z ∘ τ) ∘ e σ) = _
  rw [he,hsign,neg_mul]

theorem antisymmetrizeEndpointTest_eq_on_chamber {g : (Fin n → ℝ) → ℝ}
    (hg : ∀ z ∉ brownianOrderedChamber n,g z = 0) {z : Fin n → ℝ} (hz : z ∈ brownianOrderedChamber n) :
    antisymmetrizeEndpointTest g z = g z := by
  unfold antisymmetrizeEndpointTest
  rw [sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    suffices h : z ∘ σ ∉ brownianOrderedChamber n by simp [hg _ h]
    intro h
    apply hσ
    apply Equiv.ext
    intro i
    change σ i = i
    apply congrFun (StrictMono.eq_id ?_) i
    intro j k hjk
    apply lt_of_not_ge
    intro hbad
    exact (not_lt_of_ge ((show StrictMono z from hz).monotone hbad)) (h hjk)
  · simp

private abbrev OrderedPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

private def pairIndex (n : ℕ) := (Fintype.equivFin (OrderedPair n)).symm

private def orderedPairLeft (n : ℕ) (a : Fin (Fintype.card (OrderedPair n))) : Fin n := (pairIndex n a).val.1

private def orderedPairRight (n : ℕ) (a : Fin (Fintype.card (OrderedPair n))) : Fin n := (pairIndex n a).val.2

private theorem orderedPair_lt (n : ℕ) (a : Fin (Fintype.card (OrderedPair n))) :
    orderedPairLeft n a < orderedPairRight n a := (pairIndex n a).property

/-- Paths staying within the ordered chamber for their entire duration. -/
@[expose] def brownianChamberSurvival (x : Fin n → ℝ) (T : ℝ≥0) : Set (Fin n → C(ℝ≥0,ℝ)) :=
  {p | ∀ t ≤ T, StrictMono (fun i ↦ x i+p i t)}

private theorem brownianChamberSurvival_eq_compl_collision (x : Fin n → ℝ) (T : ℝ≥0) :
    brownianChamberSurvival x T = (brownianPairCollision x T (orderedPairLeft n) (orderedPairRight n))ᶜ := by
  ext p
  constructor
  · rintro hp ⟨a,t,ht,ha⟩
    exact (not_le_of_gt (sub_pos.mpr (hp t ht (orderedPair_lt n a)))) ha
  · intro h t ht i j hij
    obtain ⟨a,ha⟩ := (pairIndex n).surjective ⟨(i,j),hij⟩
    have hl : orderedPairLeft n a = i := congrArg (fun q : OrderedPair n ↦ q.val.1) ha
    have hr : orderedPairRight n a = j := congrArg (fun q : OrderedPair n ↦ q.val.2) ha
    apply lt_of_not_ge
    intro hji
    apply h
    exact ⟨a,t,ht,by rw [hl,hr]; exact sub_nonpos.mpr hji⟩

theorem measurableSet_brownianChamberSurvival (x : Fin n → ℝ) {T : ℝ≥0} (hT : 0 < T) :
    MeasurableSet (brownianChamberSurvival x T) := by
  rw [brownianChamberSurvival_eq_compl_collision]
  exact (measurableSet_brownianPairCollision x hT _ _).compl

/-- Killing is accounted for by antisymmetrizing any bounded Lipschitz test
that vanishes outside the ordered endpoint chamber. -/
theorem integral_brownianChamberSurvival_eq_antisymmetrizeEndpointTest
    (x : Fin n → ℝ) (hx : StrictMono x) {T : ℝ≥0} (hT : 0 < T)
    {g : (Fin n → ℝ) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L g) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z, |g z| ≤ B) (hzero : ∀ z ∉ brownianOrderedChamber n,g z = 0) :
    (∫ p in brownianChamberSurvival x T, g (fun i ↦ x i+p i T)
      ∂(Measure.pi fun _ : Fin n ↦ brownianPathLaw)) =
      ∫ p, antisymmetrizeEndpointTest g (fun i ↦ x i+p i T)
        ∂(Measure.pi fun _ : Fin n ↦ brownianPathLaw) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let l := orderedPairLeft n
  let r := orderedPairRight n
  let A := brownianPairCollision x T l r
  let W (p : Fin n → C(ℝ≥0,ℝ)) := antisymmetrizeEndpointTest g (fun i ↦ x i+p i T)
  have mA : MeasurableSet A := measurableSet_brownianPairCollision x hT l r
  have hL' := lipschitzWith_antisymmetrizeEndpointTest hL
  have mW : Measurable W := hL'.continuous.measurable.comp (Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _)
  have iW : Integrable W μ :=
    (integrable_const (Fintype.card (Equiv.Perm (Fin n))*B : ℝ)).mono' mW.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact abs_antisymmetrizeEndpointTest_le hg _)
  have hA : ∫ p in A,W p ∂μ = 0 := integral_brownianPairCollision_antisymmetric x hT l r
    (fun a ↦ hx (orderedPair_lt n a)) hL' (by positivity :
      0 ≤ (Fintype.card (Equiv.Perm (Fin n)):ℝ)*B) (abs_antisymmetrizeEndpointTest_le hg)
    (fun a ↦ antisymmetrizeEndpointTest_swap g (orderedPair_lt n a).ne)
  have hEq (p : Fin n → C(ℝ≥0,ℝ)) (hp : p ∈ brownianChamberSurvival x T) :
      W p = g (fun i ↦ x i+p i T) := antisymmetrizeEndpointTest_eq_on_chamber hzero (hp T le_rfl)
  rw [← setIntegral_congr_fun (measurableSet_brownianChamberSurvival x hT) hEq,
    brownianChamberSurvival_eq_compl_collision]
  change (∫ p in Aᶜ,W p ∂μ) = ∫ p,W p ∂μ
  rw [← integral_add_compl mA iW,hA,zero_add]


/-- Determinant of full-line heat transition densities on labelled endpoint vectors. -/
@[expose] def brownianDeterminantTransition (T : ℝ≥0) (x y : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j ↦ heatKernel T (y j-x i))).det

@[expose] def independentHeatDensity (T : ℝ≥0) (x y : Fin n → ℝ) : ℝ :=
  ∏ i, heatKernel T (y i-x i)

private theorem independentHeatDensity_nonneg (T : ℝ≥0) (x y : Fin n → ℝ) :
    0 ≤ independentHeatDensity T x y :=
  prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _

private theorem measurable_independentHeatDensity (T : ℝ≥0) (x : Fin n → ℝ) :
    Measurable (independentHeatDensity T x) := by
  unfold independentHeatDensity heatKernel
  fun_prop

private theorem integrable_heatDensity_translate (T : ℝ≥0) (x : ℝ) :
    Integrable (fun y ↦ heatKernel T (y-x)) := (integrable_heatKernel T).comp_sub_right x

private theorem integrable_independentHeatDensity (T : ℝ≥0) (x : Fin n → ℝ) :
    Integrable (independentHeatDensity T x) := by
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n ↦ volume from volume_pi]
  unfold independentHeatDensity
  exact Integrable.fintype_prod_dep
    (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) (f := fun i y ↦ heatKernel T (y-x i))
    (fun i ↦ integrable_heatDensity_translate T (x i))

private theorem integrable_bounded_mul_heatDensity (T : ℝ≥0) (x : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) (mg : Measurable g) {B : ℝ} (hg : ∀ z, |g z| ≤ B) :
    Integrable (fun z ↦ independentHeatDensity T x z*g z) := by
  simp_rw [mul_comm (independentHeatDensity T x _)]
  refine (integrable_independentHeatDensity T x).bdd_mul (c := B) mg.aestronglyMeasurable ?_
  exact Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hg z

private theorem integral_perm_heatDensity (T : ℝ≥0) (x : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∫ z, independentHeatDensity T x z*g (z ∘ σ)) =
      ∫ z, independentHeatDensity T x (z ∘ (σ⁻¹ : Equiv.Perm (Fin n)))*g z := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
  have hp : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ σ
  have he := hp.integral_comp' (fun z ↦ independentHeatDensity T x z * g (z ∘ σ))
  have heval (z : Fin n → ℝ) : e z = z ∘ (σ⁻¹ : Equiv.Perm (Fin n)) := by
    funext i
    simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply,Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) σ z (σ.symm i))
  rw [← he]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  change independentHeatDensity T x (e z)*g (e z ∘ σ) = _
  rw [heval]
  have hcomp : (z ∘ (σ⁻¹ : Equiv.Perm (Fin n))) ∘ σ = z := by
    funext i
    simp [Equiv.Perm.inv_def]
  rw [hcomp]

/-- The antisymmetrized Gaussian endpoint integral is the determinant heat
transition paired with the original bounded test. -/
theorem integral_heatDensity_antisymmetrize_eq_det (T : ℝ≥0) (x : Fin n → ℝ)
    {g : (Fin n → ℝ) → ℝ} (mg : Measurable g) {B : ℝ} (hg : ∀ z, |g z| ≤ B) :
    (∫ z, independentHeatDensity T x z * antisymmetrizeEndpointTest g z) =
      ∫ z, brownianDeterminantTransition T x z*g z := by
  let ε (σ : Equiv.Perm (Fin n)) : ℝ := ↑(σ.sign : ℤ)
  let A (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) := ε σ*(independentHeatDensity T x z*g (z ∘ σ))
  let C (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) := ε σ*(independentHeatDensity T x (z ∘ (σ⁻¹ : Equiv.Perm (Fin n)))*g z)
  have mσ (σ : Equiv.Perm (Fin n)) : Measurable (fun z : Fin n → ℝ ↦ z ∘ σ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have iA (σ : Equiv.Perm (Fin n)) : Integrable (A σ) :=
    (integrable_bounded_mul_heatDensity T x (fun z ↦ g (z ∘ σ)) (mg.comp (mσ σ))
      (fun z ↦ hg _)).const_mul _
  have iC (σ : Equiv.Perm (Fin n)) : Integrable (C σ) := by
    let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
    have hp : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ σ
    have he : C σ = A σ ∘ e := by
      funext z
      have heval : e z = z ∘ (σ⁻¹ : Equiv.Perm (Fin n)) := by
        funext i
        simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply,Function.comp_apply] using
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) σ z (σ.symm i))
      simp [C,A,heval,Function.comp_def]
    rw [he]
    exact hp.integrable_comp_of_integrable (iA σ)
  have hA (z : Fin n → ℝ) : independentHeatDensity T x z*antisymmetrizeEndpointTest g z = ∑ σ,A σ z := by
    unfold antisymmetrizeEndpointTest
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm ..
  have hC (z : Fin n → ℝ) : brownianDeterminantTransition T x z*g z = ∑ σ,C σ z := by
    rw [brownianDeterminantTransition,Matrix.det_apply',sum_mul]
    apply sum_congr rfl
    intro σ _
    simp only [C,ε,independentHeatDensity,
      Matrix.of_apply,Function.comp_apply]
    have hprod := Equiv.prod_comp σ.symm (fun i ↦ heatKernel T (z i-x (σ i)))
    simp only [Equiv.apply_symm_apply] at hprod
    simp only [Equiv.Perm.inv_def]
    rw [← hprod]
    ring
  simp_rw [hA,hC,integral_finsetSum _ (fun σ _ ↦ iA σ),integral_finsetSum _ (fun σ _ ↦ iC σ)]
  apply sum_congr rfl
  intro σ _
  simp only [A,C,integral_const_mul,integral_perm_heatDensity T x g]


private theorem measurable_brownianEndpoint (T : ℝ≥0) (x : Fin n → ℝ) :
    Measurable (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i ↦ x i+p i T) :=
  Measurable.of_eval fun i ↦ ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _

/-- The full independent Brownian endpoint vector has the product heat density. -/
theorem map_brownianEndpoint_eq_withDensity {T : ℝ≥0} (hT : 0 < T) (x : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i ↦ x i+p i T) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (independentHeatDensity T x y)) := by
  let E (i : Fin n) (p : C(ℝ≥0,ℝ)) := x i+p T
  have mE (i : Fin n) : Measurable (E i) := (ContinuousMap.measurable_eval T).const_add _
  have hE (i : Fin n) : brownianPathLaw.map (E i) = gaussianReal (x i) T := by
    change brownianPathLaw.map ((fun y : ℝ ↦ x i+y) ∘ (fun p : C(ℝ≥0,ℝ) ↦ p T)) = _
    rw [← Measure.map_map (by fun_prop) (ContinuousMap.measurable_eval T),
      (isBrownianReal_eval_brownianPathLaw.hasLaw_eval T).map_eq,gaussianReal_map_const_add,zero_add]
  change (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map (fun p i ↦ E i (p i)) = _
  have (i : Fin n) : IsProbabilityMeasure (brownianPathLaw.map (E i)) := hE i ▸ inferInstanceAs
    (IsProbabilityMeasure (gaussianReal (x i) T))
  rw [Measure.pi_map_pi (fun i ↦ (mE i).aemeasurable)]
  have hpdf (i : Fin n) : gaussianPDF (x i) T = fun y ↦ ENNReal.ofReal (heatKernel T (y-x i)) := by
    funext y
    simp [gaussianPDF,gaussianPDFReal,heatKernel_apply]
  simp_rw [hE,gaussianReal_of_var_ne_zero _ hT.ne',hpdf]
  exact volume_withDensity_pi_real (fun i y ↦ heatKernel T (y-x i))
    (fun i ↦ integrable_heatDensity_translate T (x i)) (fun _ _ ↦ heatKernel_nonneg _ _)

/-- The killed Brownian endpoint transition has the Karlin–McGregor
 determinant when tested against bounded Lipschitz tests supported in the chamber. -/
theorem integral_brownianChamberSurvival_eq_determinant
    (x : Fin n → ℝ) (hx : StrictMono x) {T : ℝ≥0} (hT : 0 < T)
    {g : (Fin n → ℝ) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L g) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z, |g z| ≤ B) (hzero : ∀ z ∉ brownianOrderedChamber n,g z = 0) :
    (∫ p in brownianChamberSurvival x T, g (fun i ↦ x i+p i T)
      ∂(Measure.pi fun _ : Fin n ↦ brownianPathLaw)) =
      ∫ z, brownianDeterminantTransition T x z*g z := by
  rw [integral_brownianChamberSurvival_eq_antisymmetrizeEndpointTest x hx hT hL hB hg hzero]
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let E (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) := x i+p i T
  have mE : Measurable E := measurable_brownianEndpoint T x
  have mg := (lipschitzWith_antisymmetrizeEndpointTest hL).continuous.measurable
  have h := integral_map (μ := μ) mE.aemeasurable mg.aestronglyMeasurable
  change _ = ∫ z,brownianDeterminantTransition T x z*g z
  rw [← h,map_brownianEndpoint_eq_withDensity hT x]
  have hD : Measurable (fun z ↦ (independentHeatDensity T x z).toNNReal) :=
    (measurable_independentHeatDensity T x).real_toNNReal
  change (∫ z,antisymmetrizeEndpointTest g z ∂volume.withDensity
    (fun z ↦ ((independentHeatDensity T x z).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hD]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (independentHeatDensity_nonneg T x _),smul_eq_mul]
  exact integral_heatDensity_antisymmetrize_eq_det T x hL.continuous.measurable hg

end HalfSpaceKPZ.Polymer

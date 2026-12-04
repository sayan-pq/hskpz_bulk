module

public import HalfSpaceKPZ.Probability.SlabWiener
public import HalfSpaceKPZ.Probability.RectangleDensity
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Density of product tests on a finite-volume slab box -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace HalfSpaceKPZ

variable {J : Type*} [Fintype J] {S : J → Set (ℝ × ℝ)}

private noncomputable def slabIndicator (j : J) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hfinite : (volume : Measure (ℝ × ℝ)) R ≠ ∞) (hsub : R ⊆ S j) : SupportedTests (S j) :=
  ⟨indicatorConstLp 2 hR hfinite (1 : ℝ),
    indicatorConstLp_coeFn_notMem.mono fun _ h z ↦ h fun hj ↦ z (hsub hj)⟩

private theorem volume_pi_ne_top_of_forall_ne_top {R : J → Set (ℝ × ℝ)}
    (hR : ∀ j, (volume : Measure (ℝ × ℝ)) (R j) ≠ ∞) :
    (volume : Measure (J → ℝ × ℝ)) (univ.pi R) ≠ ∞ := by
  rw [volume_pi_pi]
  exact ENNReal.prod_ne_top fun j _ ↦ hR j

private theorem prod_indicator_one_eq (R : J → Set (ℝ × ℝ)) (z : J → ℝ × ℝ) :
    (∏ j, (R j).indicator (fun _ ↦ (1 : ℝ)) (z j)) = (univ.pi R).indicator (fun _ ↦ 1) z := by
  classical
  by_cases hz : z ∈ univ.pi R
  · rw [indicator_of_mem hz]
    exact Finset.prod_eq_one fun j _ ↦ indicator_of_mem (hz j (mem_univ j)) _
  · rw [indicator_of_notMem hz]
    simp only [Set.mem_pi, mem_univ, forall_const, not_forall] at hz
    obtain ⟨j, hj⟩ := hz
    exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)

private theorem slabTensor_slabIndicator {R : J → Set (ℝ × ℝ)}
    (hR : ∀ j, MeasurableSet (R j)) (hfinite : ∀ j, (volume : Measure (ℝ × ℝ)) (R j) ≠ ∞)
    (hsub : ∀ j, R j ⊆ S j) :
    slabTensor (fun j ↦ slabIndicator j (hR j) (hfinite j) (hsub j)) =
      indicatorConstLp 2 (MeasurableSet.univ_pi hR) (volume_pi_ne_top_of_forall_ne_top hfinite) (1 : ℝ) := by
  let f (j : J) := slabIndicator j (hR j) (hfinite j) (hsub j)
  have ha (j : J) : (fun z : J → ℝ × ℝ ↦ (f j).val (z j)) =ᵐ[volume]
      (fun z ↦ (R j).indicator (fun _ ↦ 1) (z j)) := by
    have h := (Measure.quasiMeasurePreserving_eval (fun _ : J ↦ (volume : Measure (ℝ × ℝ))) j).ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := hR j) (hμs := hfinite j) (c := (1 : ℝ)))
    exact h
  have ha' := ae_all_iff.mpr ha
  apply Lp.ext
  filter_upwards [coeFn_slabTensor f, indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ_pi hR)
    (hμs := volume_pi_ne_top_of_forall_ne_top hfinite) (c := (1 : ℝ)), ha'] with z hz hz' hza
  rw [hz, hz', ← prod_indicator_one_eq]
  exact Finset.prod_congr rfl fun j _ ↦ hza j

/-- If a square-integrable function is orthogonal to the products on finite-volume
slabs, it vanishes almost everywhere on their box. -/
theorem ae_eq_zero_restrict_box_of_mem_orthogonal_slabTensorSpan
    (hS : ∀ j, MeasurableSet (S j)) (hfinite : ∀ j, (volume : Measure (ℝ × ℝ)) (S j) ≠ ∞)
    {F : Lp ℝ 2 (volume : Measure (J → ℝ × ℝ))} (hF : F ∈ (slabTensorSpan S)ᗮ) :
    ⇑F =ᵐ[(volume : Measure (J → ℝ × ℝ)).restrict (univ.pi S)] 0 := by
  have hμ : IsFiniteMeasure ((volume : Measure (J → ℝ × ℝ)).restrict (univ.pi S)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_pi_ne_top_of_forall_ne_top hfinite).lt_top⟩
  apply ae_eq_zero_restrict_pi_of_forall_setIntegral_pi_eq_zero hS
    (((Lp.memLp F).restrict (univ.pi S)).integrable (by norm_num))
  intro R hR hsub
  have hRfinite (j : J) : (volume : Measure (ℝ × ℝ)) (R j) ≠ ∞ :=
    ne_top_of_le_ne_top (hfinite j) (measure_mono (hsub j))
  let I := indicatorConstLp 2 (MeasurableSet.univ_pi hR) (volume_pi_ne_top_of_forall_ne_top hRfinite) (1 : ℝ)
  have hI : I ∈ slabTensorSpan S := by
    let f (j : J) := slabIndicator j (hR j) (hRfinite j) (hsub j)
    have heq : slabTensor f = I := slabTensor_slabIndicator hR hRfinite hsub
    rw [← heq, slabTensorSpan]
    exact ⟨Finsupp.single f 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
  have horth := (slabTensorSpan S).inner_right_of_mem_orthogonal hI hF
  rw [L2.inner_def] at horth
  rw [← horth, ← integral_indicator (MeasurableSet.univ_pi hR)]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ_pi hR)
    (hμs := volume_pi_ne_top_of_forall_ne_top hRfinite) (c := (1 : ℝ))] with z hz
  change (univ.pi R).indicator (⇑F) z = ⟪I z, F z⟫_ℝ
  rw [show I z = _ from hz, Real.inner_apply]
  by_cases h : z ∈ univ.pi R <;> simp [h]

section Support

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private noncomputable def l2Restrict (A : Set X) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict A) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
    simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := A)))

/-- The closed subspace of `L²` consisting of functions supported on `A`. -/
noncomputable def supportedL2 (A : Set X) : Submodule ℝ (Lp ℝ 2 μ) := (l2Restrict μ Aᶜ).ker

theorem isClosed_supportedL2 (A : Set X) : IsClosed (supportedL2 μ A : Set (Lp ℝ 2 μ)) :=
  (l2Restrict μ Aᶜ).isClosed_ker

theorem mem_supportedL2_iff {A : Set X} {F : Lp ℝ 2 μ} :
    F ∈ supportedL2 μ A ↔ ⇑F =ᵐ[μ.restrict Aᶜ] 0 := by
  have h : ⇑(l2Restrict μ Aᶜ F) =ᵐ[μ.restrict Aᶜ] ⇑F :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ F
  change l2Restrict μ Aᶜ F = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨fun hF ↦ h.symm.trans hF, fun hF ↦ h.trans hF⟩

theorem supportedL2_mono {A B : Set X} (hAB : A ⊆ B) : supportedL2 μ A ≤ supportedL2 μ B := by
  intro F hF
  exact (mem_supportedL2_iff μ).mpr (((mem_supportedL2_iff μ).mp hF).filter_mono
    (ae_mono (Measure.restrict_mono (compl_subset_compl.mpr hAB) le_rfl)))

/-- Orthogonality tests identify the closure of a subspace when its members have
fixed support and orthogonal tests vanish on that support. -/
theorem closure_eq_supportedL2_of_orthogonal {A : Set X} {V : Submodule ℝ (Lp ℝ 2 μ)}
    (hV : V ≤ supportedL2 μ A) (horth : ∀ F ∈ Vᗮ, ⇑F =ᵐ[μ.restrict A] 0) :
    V.topologicalClosure = supportedL2 μ A := by
  let K := V.topologicalClosure
  have hK : K ≤ supportedL2 μ A :=
    V.topologicalClosure_minimal hV (l2Restrict μ Aᶜ).isClosed_ker
  refine le_antisymm hK fun F hF ↦ ?_
  let G := K.starProjection F
  have hG : G ∈ K := (K.orthogonalProjectionOnto F).property
  have hrem : F - G ∈ Kᗮ := K.sub_starProjection_mem_orthogonal F
  have hh : F - G ∈ Vᗮ := Submodule.orthogonal_le V.le_topologicalClosure hrem
  have hin := horth (F - G) hh
  have hout := (mem_supportedL2_iff μ).mp ((supportedL2 μ A).sub_mem hF (hK hG))
  have hzero : F - G = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr (ae_of_ae_restrict_of_ae_restrict_compl A hin hout)
  exact (sub_eq_zero.mp hzero).symm ▸ hG

end Support

theorem slabTensor_mem_supportedL2 (hS : ∀ j, MeasurableSet (S j)) (f : ∀ j, SupportedTests (S j)) :
    slabTensor f ∈ supportedL2 volume (univ.pi S) := by
  apply (mem_supportedL2_iff volume).mpr
  classical
  have ha (j : J) : ∀ᵐ z : J → ℝ × ℝ ∂volume, z j ∉ S j → (f j).val (z j) = 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : J ↦ (volume : Measure (ℝ × ℝ))) j).ae (f j).property
  have hEq : ∀ᵐ z : J → ℝ × ℝ ∂volume, z ∉ univ.pi S → slabTensor f z = 0 := by
    filter_upwards [coeFn_slabTensor f, ae_all_iff.mpr ha] with z hz hza hn
    simp only [Set.mem_pi, mem_univ, forall_const, not_forall] at hn
    obtain ⟨j, hj⟩ := hn
    rw [hz, Finset.prod_eq_zero (Finset.mem_univ j) (hza j hj)]
  exact (ae_restrict_iff' (MeasurableSet.univ_pi hS).compl).mpr hEq

/-- On a box of finite-volume slabs, products of slab tests are dense in the entire
supported `L²` subspace. -/
theorem slabTensorSpan_topologicalClosure (hS : ∀ j, MeasurableSet (S j))
    (hfinite : ∀ j, (volume : Measure (ℝ × ℝ)) (S j) ≠ ∞) :
    (slabTensorSpan S).topologicalClosure = supportedL2 volume (univ.pi S) := by
  apply closure_eq_supportedL2_of_orthogonal volume
  · rw [slabTensorSpan, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact slabTensor_mem_supportedL2 hS f
  · exact fun _ ↦ ae_eq_zero_restrict_box_of_mem_orthogonal_slabTensorSpan hS hfinite

end HalfSpaceKPZ

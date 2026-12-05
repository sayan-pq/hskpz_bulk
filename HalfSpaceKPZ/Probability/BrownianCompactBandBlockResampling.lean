module

public import HalfSpaceKPZ.Probability.BrownianBandBlockResampling
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Nested bridge resampling on compact path windows -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- Read the closed resampling interval of a path family. -/
@[expose] def brownianBridgeWindowRestrict {ι : Type*} (T : ℝ≥0)
    (p : ι → C(ℝ≥0,ℝ)) : ι → C(Iic T,ℝ) := fun i ↦ (p i).restrict (Iic T)

/-- Extend each compact path constantly after the end of its window. -/
@[expose] def brownianBridgeWindowExtend {ι : Type*} (T : ℝ≥0)
    (p : ι → C(Iic T,ℝ)) : ι → C(ℝ≥0,ℝ) :=
  fun i ↦ (p i).comp ⟨fun t ↦ ⟨min t T, min_le_right _ _⟩,(continuous_id.min continuous_const).subtype_mk _⟩

theorem measurable_brownianBridgeWindowRestrict {ι : Type*} (T : ℝ≥0) :
    Measurable (brownianBridgeWindowRestrict (ι := ι) T) :=
  Measurable.of_eval fun i ↦ ((ContinuousMap.continuous_precomp
    ⟨Subtype.val,continuous_subtypeVal⟩).measurable).comp (measurable_pi_apply i)

theorem measurable_brownianBridgeWindowExtend {ι : Type*} (T : ℝ≥0) :
    Measurable (brownianBridgeWindowExtend (ι := ι) T) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)

theorem brownianBridgeWindowExtend_restrict_eqOn {ι : Type*} (T : ℝ≥0)
    (p : ι → C(ℝ≥0,ℝ)) (i : ι) :
    EqOn (p i) (brownianBridgeWindowExtend T (brownianBridgeWindowRestrict T p) i) (Iic T) := by
  intro t ht
  change p i t = p i (min t T)
  rw [min_eq_left (show t ≤ T from ht)]

private theorem brownianBridgeBandBlockKernel_eq_extend_restrict {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (r : BrownianBridgeBandParameters n l₀ u₀)
    (w : (Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    brownianBridgeBandBlockKernel e σ hT (r,w) =
      brownianBridgeBandBlockKernel e σ hT (r,brownianBridgeWindowExtend T (brownianBridgeWindowRestrict T w)) := by
  simp only [brownianBridgeBandBlockKernel_apply]
  apply brownianAvoidingBridgeFamilyKernel_eq_of_walls_eqOn
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [brownianBridgeBandBlockParameters] using
        brownianBridgeWindowExtend_restrict_eqOn T w (.inr i)
    · simp [EqOn]
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [brownianBridgeBandBlockParameters] using
        brownianBridgeWindowExtend_restrict_eqOn T w (.inl i)
    · simp [EqOn]

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]

private theorem map_compProd_snd (μ : Measure A) [SFinite μ]
    (K : Kernel A Y) [IsMarkovKernel K] (g : Y → Z) (mg : Measurable g) :
    (μ ⊗ₘ K).map (Prod.map id g) = μ ⊗ₘ K.map g := by
  ext S mS
  rw [Measure.map_apply (measurable_id.prodMap mg) mS, Measure.compProd_apply ((measurable_id.prodMap mg) mS),
    Measure.compProd_apply mS]
  apply lintegral_congr fun x ↦ ?_
  rw [Kernel.map_apply' _ mg _ (measurable_prodMk_left mS)]
  rfl

/-- From a conditional bridge band law on the compact window, sample a
consecutive subblock conditioned on the original data and the other compact paths. -/
theorem brownianAvoidingBridgeFamilyKernel_nested_block_resampling_compact {X : Type*}
    [MeasurableSpace X] (ν : Measure X) [SFinite ν] {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (he : StrictMono (fun i : Fin m ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin m), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin m), e (.inr j) < e (.inl (.inr i)))
    (r : X → BrownianBridgeBandParameters n l₀ u₀) (mr : Measurable r)
    (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hpos : ∀ᵐ x ∂ν, brownianBridgeFamilyReferenceKernel σ hT (r x)
      (brownianBridgeBandEvent T (r x).2.2.1 (r x).2.2.2) ≠ 0) :
    let parent := ((brownianAvoidingBridgeFamilyKernel σ hT).comap r mr).map (brownianBridgeWindowRestrict T)
    let child := ((brownianBridgeBandBlockKernel e σ hT).comap
      (Prod.map r (brownianBridgeWindowExtend T)) (mr.prodMap (measurable_brownianBridgeWindowExtend T))).map
        (brownianBridgeWindowRestrict T)
    let ρ := (ν ⊗ₘ parent).map (fun p ↦ ((p.1,fun i ↦ p.2 (e (.inl i))),fun i ↦ p.2 (e (.inr i))))
    ρ = ρ.fst ⊗ₘ child := by
  let parent := (brownianAvoidingBridgeFamilyKernel σ hT).comap r mr
  let child := (brownianBridgeBandBlockKernel e σ hT).comap (Prod.map r id) (mr.prodMap measurable_id)
  let F : X × BrownianBridgeFamily n → (X × ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ))) × BrownianBridgeFamily m :=
    fun p ↦ ((p.1,fun i ↦ p.2 (e (.inl i))),fun i ↦ p.2 (e (.inr i)))
  let Fc : X × (Fin n → C(Iic T,ℝ)) → (X × ((Fin u ⊕ Fin l) → C(Iic T,ℝ))) × (Fin m → C(Iic T,ℝ)) :=
    fun p ↦ ((p.1,fun i ↦ p.2 (e (.inl i))),fun i ↦ p.2 (e (.inr i)))
  let P : X × ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) → X × ((Fin u ⊕ Fin l) → C(Iic T,ℝ)) :=
    Prod.map id (brownianBridgeWindowRestrict T)
  let Q : BrownianBridgeFamily m → Fin m → C(Iic T,ℝ) := brownianBridgeWindowRestrict T
  have mP : Measurable P := measurable_id.prodMap (measurable_brownianBridgeWindowRestrict T)
  have mQ : Measurable Q := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := (measurable_fst.prodMk (Measurable.of_eval fun _ ↦
    (measurable_pi_apply _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  have mFc : Measurable Fc := (measurable_fst.prodMk (Measurable.of_eval fun _ ↦
    (measurable_pi_apply _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  let ρ := (ν ⊗ₘ parent).map F
  let K := ((brownianBridgeBandBlockKernel e σ hT).comap
    (Prod.map r (brownianBridgeWindowExtend T)) (mr.prodMap (measurable_brownianBridgeWindowExtend T))).map Q
  have hK : ∀ x, child.map Q x = K (P x) := by
    intro x
    rw [Kernel.map_apply _ mQ, Kernel.map_apply _ mQ]
    simp only [child,Kernel.comap_apply]
    exact congrArg (Measure.map Q) (brownianBridgeBandBlockKernel_eq_extend_restrict e (r x.1) x.2 σ hT)
  have hρ : ρ = ρ.fst ⊗ₘ child :=
    brownianAvoidingBridgeFamilyKernel_nested_block_resampling ν e he hu hl r mr σ hT hpos
  have hPush : ρ.map (Prod.map P Q) = (ρ.fst.map P) ⊗ₘ K := by
    conv_lhs => rw [hρ]
    ext S mS
    rw [Measure.map_apply (mP.prodMap mQ) mS,Measure.compProd_apply ((mP.prodMap mQ) mS),
      Measure.compProd_apply mS,lintegral_map (Kernel.measurable_kernel_prodMk_left mS) mP]
    apply lintegral_congr fun x ↦ ?_
    rw [← hK,Kernel.map_apply' _ mQ _ (measurable_prodMk_left mS)]
    rfl
  have hParent : (ν ⊗ₘ parent.map (brownianBridgeWindowRestrict T)).map Fc = ρ.map (Prod.map P Q) := by
    unfold ρ
    rw [← map_compProd_snd _ _ _ (measurable_brownianBridgeWindowRestrict T),
      Measure.map_map mFc (measurable_id.prodMap (measurable_brownianBridgeWindowRestrict T)),
      Measure.map_map (mP.prodMap mQ) mF]
    rfl
  change (ν ⊗ₘ parent.map (brownianBridgeWindowRestrict T)).map Fc =
    ((ν ⊗ₘ parent.map (brownianBridgeWindowRestrict T)).map Fc).fst ⊗ₘ K
  rw [hParent,hPush]
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ mQ
  rw [Measure.fst_compProd]

end HalfSpaceKPZ

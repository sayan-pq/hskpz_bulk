module

public import HalfSpaceKPZ.Polymer.AirySheetLastPassage
public import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Reconstruction of Airy-sheet height offsets from row averages -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace HalfSpaceKPZ.Polymer

/-- Spatial averages of a parabolic sheet row after restoring its
quadratic centering. -/
@[expose] noncomputable def airySheetRowAverage (A : C(ℝ × ℝ,ℝ)) (x : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, (A (x,x+j)+(j:ℝ)^2))/(n:ℝ)

/-- An almost-sure deterministic mean for the stationary top line, expressed
in parabolic coordinates using integer spatial samples. -/
@[expose] def ParabolicAiryTopRowMean (ν : Measure (ℕ → C(ℝ,ℝ))) (a : ℝ) : Prop :=
  ∀ᵐ f ∂ν, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (f 0 j+(j:ℝ)^2))/(n:ℝ)) atTop (𝓝 a)

theorem airySheet_row_increments_eq_of_same_ensemble_at_pos
    {f : ℕ → C(ℝ,ℝ)} {A B : C(ℝ × ℝ,ℝ)}
    (hA : IsAirySheetLastPassagePair f A) (hB : IsAirySheetLastPassagePair f B)
    {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    A (x,z)-A (x,y) = B (x,z)-B (x,y) := by
  let a (u : ℝ) := A (u,z)-A (u,y)
  let b (u : ℝ) := B (u,z)-B (u,y)
  have ha : Continuous a := (A.continuous.comp (continuous_id.prodMk continuous_const)).sub
    (A.continuous.comp (continuous_id.prodMk continuous_const))
  have hb : Continuous b := (B.continuous.comp (continuous_id.prodMk continuous_const)).sub
    (B.continuous.comp (continuous_id.prodMk continuous_const))
  let S := Iic (0:ℝ) ∪ {u : ℝ | a u = b u}
  have hS : IsClosed S := isClosed_Iic.union (isClosed_eq ha hb)
  have h : x ∈ S := Rat.denseRange_cast.induction_on x hS (fun q ↦ by
    by_cases hq : 0 < q
    · exact Or.inr (airySheet_row_increments_eq_of_same_ensemble hA hB hq y z)
    · exact Or.inl (show (q:ℝ) ≤ 0 from by exact_mod_cast le_of_not_gt hq))
  exact (show x ≤ 0 ∨ a x = b x from h).resolve_left hx.not_ge

/-- Glue two joint laws sharing their first marginal, using the product of
their conditional laws. -/
theorem exists_coupling_of_common_first_margin
    {E V : Type*} [MeasurableSpace E] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (P Q : ProbabilityMeasure (E × V))
    (hMargin : P.toMeasure.map Prod.fst = Q.toMeasure.map Prod.fst) :
    ∃ ρ : ProbabilityMeasure (E × V × V),
      ρ.toMeasure.map (fun p ↦ (p.1,p.2.1)) = P.toMeasure ∧
      ρ.toMeasure.map (fun p ↦ (p.1,p.2.2)) = Q.toMeasure := by
  let K := condDistrib Prod.snd Prod.fst P.toMeasure
  let L := condDistrib Prod.snd Prod.fst Q.toMeasure
  let ν := P.toMeasure.map Prod.fst
  let ρ : Measure (E × V × V) := ν.compProd (K ×ₖ L)
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable |>.mpr P.prop
  have hK : ν.compProd K = P.toMeasure := by
    dsimp only [ν,K]
    rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable,
      show (fun p : E × V ↦ (p.1,p.2)) = id from funext fun _ ↦ rfl,Measure.map_id]
  have hL : ν.compProd L = Q.toMeasure := by
    dsimp only [ν,L]
    rw [hMargin,compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable,
      show (fun p : E × V ↦ (p.1,p.2)) = id from funext fun _ ↦ rfl,Measure.map_id]
  let _ : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  refine ⟨ρ.toProbabilityMeasure,?_,?_⟩
  · change ρ.map (fun p ↦ (p.1,p.2.1)) = P.toMeasure
    change ρ.map (Prod.map id Prod.fst) = _
    dsimp only [ρ]
    rw [← Measure.compProd_map measurable_fst,← Kernel.fst_eq,Kernel.fst_prod,hK]
  · change ρ.map (fun p ↦ (p.1,p.2.2)) = Q.toMeasure
    change ρ.map (Prod.map id Prod.snd) = _
    dsimp only [ρ]
    rw [← Measure.compProd_map measurable_snd,← Kernel.snd_eq,Kernel.snd_prod,hL]

/-- Glue two sheet couplings with the same ranked marginal. -/
theorem exists_sheetCoupling_of_common_ranked_margin
    (P Q : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)))
    (hMargin : P.toMeasure.map Prod.fst = Q.toMeasure.map Prod.fst) :
    ∃ ρ : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)),
      ρ.toMeasure.map (fun p ↦ (p.1,p.2.1)) = P.toMeasure ∧
      ρ.toMeasure.map (fun p ↦ (p.1,p.2.2)) = Q.toMeasure :=
  exists_coupling_of_common_first_margin P Q hMargin

/-- Glue the two geometric couplings along their common parabolic ensemble. -/
theorem exists_airySheet_coupling_of_common_ensemble
    {ν : Measure (ℕ → C(ℝ,ℝ))} {σ τ : Measure C(ℝ × ℝ,ℝ)}
    (hσ : IsParabolicAirySheetLawRelativeTo ν σ) (hτ : IsParabolicAirySheetLawRelativeTo ν τ) :
    ∃ ρ : Measure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)),
      ρ.map (fun p ↦ p.2.1) = σ ∧ ρ.map (fun p ↦ p.2.2) = τ ∧
      ∀ᵐ p ∂ρ, IsAirySheetLastPassagePair p.1 p.2.1 ∧ IsAirySheetLastPassagePair p.1 p.2.2 := by
  obtain ⟨_,P,hPf,hPs,hPA⟩ := hσ
  obtain ⟨_,Q,hQf,hQs,hQA⟩ := hτ
  obtain ⟨ρ,hρf,hρg⟩ := exists_sheetCoupling_of_common_ranked_margin P Q (hPf.trans hQf.symm)
  let E := ℕ → C(ℝ,ℝ)
  let V := C(ℝ × ℝ,ℝ)
  let f (p : E × V × V) := (p.1,p.2.1)
  let g (p : E × V × V) := (p.1,p.2.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hg : Measurable g := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine ⟨ρ.toMeasure,?_,?_,?_⟩
  · change ρ.toMeasure.map (Prod.snd ∘ f) = σ
    rw [←Measure.map_map measurable_snd hf,hρf,hPs]
  · change ρ.toMeasure.map (Prod.snd ∘ g) = τ
    rw [←Measure.map_map measurable_snd hg,hρg,hQs]
  · have h₁ := (show MeasurePreserving f ρ.toMeasure P.toMeasure from ⟨hf,hρf⟩).quasiMeasurePreserving
    have h₂ := (show MeasurePreserving g ρ.toMeasure Q.toMeasure from ⟨hg,hρg⟩).quasiMeasurePreserving
    exact (h₁.ae hPA).and (h₂.ae hQA)

/-- Two diagonally stationary sheet laws agree if a common coupling
identifies the values at every positive row, almost surely for each fixed point. -/
theorem parabolicAirySheetLaw_eq_of_coupled_positive_rows
    {σ τ : ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    (hσ : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hτ : ∀ a : ℝ, τ.toMeasure.map (airySheetDiagonalShift a) = τ.toMeasure)
    (ρ : Measure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)))
    (hρσ : ρ.map (fun p ↦ p.2.1) = σ.toMeasure)
    (hρτ : ρ.map (fun p ↦ p.2.2) = τ.toMeasure)
    (hRows : ∀ x : ℝ, 0 < x → ∀ y : ℝ, ∀ᵐ p ∂ρ, p.2.1 (x,y) = p.2.2 (x,y)) : σ = τ := by
  let f (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)) := p.2.1
  let g (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)) := p.2.2
  have hf : Measurable f := measurable_fst.comp measurable_snd
  have hg : Measurable g := measurable_snd.comp measurable_snd
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_map_finset_eval_eq
  intro s
  have he (i : s) : ∀ᶠ n : ℕ in atTop, -(i.val.1) < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n,hn⟩ := (eventually_all.mpr he).exists
  let q (i : s) : ℝ × ℝ := ((n:ℝ)+i.val.1,(n:ℝ)+i.val.2)
  have hp (i : s) : 0 < (q i).1 := by dsimp [q]; linarith [hn i]
  let V (A : C(ℝ × ℝ,ℝ)) (i : s) := A (q i)
  have mV : Measurable V := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (q i)
  have hE (i : s) : ∀ᵐ p ∂ρ, f p (q i) = g p (q i) := hRows (q i).1 (hp i) (q i).2
  have hEq : ρ.map (V ∘ f) = ρ.map (V ∘ g) := by
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr hE] with p hp
    exact funext hp
  have hσeq : σ.toMeasure.map V = τ.toMeasure.map V := by
    rw [←Measure.map_map mV hf,←Measure.map_map mV hg,hρσ,hρτ] at hEq
    exact hEq
  let W (A : C(ℝ × ℝ,ℝ)) (i : s) := A i.val
  have mW : Measurable W := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval i.val
  have mS := (continuous_airySheetDiagonalShift (n:ℝ)).measurable
  have hVW : W ∘ airySheetDiagonalShift (n:ℝ) = V := rfl
  change σ.toMeasure.map W = τ.toMeasure.map W
  calc
    σ.toMeasure.map W = σ.toMeasure.map V := by rw [← hVW,←Measure.map_map mW mS,hσ (n:ℝ)]
    _ = τ.toMeasure.map V := hσeq
    _ = τ.toMeasure.map W := by rw [← hVW,←Measure.map_map mW mS,hτ (n:ℝ)]

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaBlockLaw
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exact free-bridge normalization and prefix disintegration -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem volume_withDensity_pi_freeGamma {θ : ℝ} (hθ : 0 < θ) (m : ℕ) (initial : Bool) :
    freeGammaIncrementProduct θ initial m = volume.withDensity (fun x =>
      ∏ i : Fin m, centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation initial i.val) (x i)) := by
  classical
  let D (i : Fin m) := centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation initial i.val)
  let f (i : Fin m) (x : ℝ) := (D i x).toReal
  let (i : Fin m) := centeredFreeLogGammaStep_isProbabilityMeasure hθ (freeLogGammaOrientation initial i.val)
  have hD (i : Fin m) : Measurable (D i) := measurable_centeredFreeLogGammaStepDensity _ _
  have htop (i : Fin m) (x : ℝ) : D i x ≠ ∞ := (centeredFreeLogGammaStepDensity_lt_top _ _ _).ne
  have he (i : Fin m) : (volume : Measure ℝ).withDensity (D i) =
      centeredFreeLogGammaStep θ (freeLogGammaOrientation initial i.val) :=
    (centeredFreeLogGammaStep_eq_withDensity hθ _).symm
  have hf (i : Fin m) : Integrable (f i) volume := by
    apply integrable_toReal_of_lintegral_ne_top (hD i).aemeasurable
    have hh := withDensity_apply (μ := (volume : Measure ℝ)) (D i) MeasurableSet.univ
    rw [Measure.restrict_univ,he,measure_univ] at hh
    rw [←hh]
    exact ENNReal.one_ne_top
  have hR (i : Fin m) (x : ℝ) : ENNReal.ofReal (f i x) = D i x := ENNReal.ofReal_toReal (htop i x)
  have hRf (i : Fin m) : (fun x => ENNReal.ofReal (f i x)) = D i := funext (hR i)
  have h₀ (i : Fin m) (x : ℝ) : 0 ≤ f i x := ENNReal.toReal_nonneg
  unfold freeGammaIncrementProduct
  apply Measure.pi_eq
  intro S hS
  change (volume.withDensity (fun x : Fin m → ℝ => ∏ i,D i (x i))) (Set.univ.pi S) = _
  simp_rw [←he]
  have hProd : (fun x : Fin m → ℝ => ∏ i,D i (x i)) = fun x => ENNReal.ofReal (∏ i,f i (x i)) := by
    funext x
    simp_rw [←hR]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => h₀ i (x i))).symm
  rw [hProd]
  simp_rw [←hRf]
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable Set.univ) fun i _ => hS i),
    volume_pi, Measure.restrict_pi_pi, ←ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod_dep fun i => (hf i).integrableOn)
      (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => h₀ i (x i)),integral_fintype_prod_eq_prod]
  simp_rw [withDensity_apply _ (hS _)]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ =>
      ofReal_integral_eq_lintegral_ofReal (hf i).integrableOn (Eventually.of_forall (h₀ i))
  · exact fun i _ => integral_nonneg (h₀ i)

/-- The pinned density relative to the independent free increments. -/
theorem pinnedFreeGammaIncrementLaw_eq_withDensity_product {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (initial : Bool) (d : ℝ) (Z : ℝ≥0∞) :
    pinnedFreeGammaIncrementLaw θ m initial d Z =
      (freeGammaIncrementProduct θ initial m).withDensity (fun x =>
        centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation initial m) (d-∑ i,x i)/Z) := by
  let D (i : Fin m) := centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation initial i.val)
  let p (x : Fin m → ℝ) := ∏ i,D i (x i)
  let q (x : Fin m → ℝ) := centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation initial m) (d-∑ i,x i)/Z
  have hp : Measurable p := Finset.measurable_fun_prod _ (fun i _ =>
    (measurable_centeredFreeLogGammaStepDensity _ _).comp (measurable_pi_apply i))
  have hq : Measurable q := (measurable_centeredFreeLogGammaStepDensity _ _ |>.comp
    (measurable_const.sub (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)))).div_const _
  rw [volume_withDensity_pi_freeGamma hθ,←withDensity_mul _ hp hq]
  unfold pinnedFreeGammaIncrementLaw
  congr 1
  funext x
  change p x*centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation initial m) (d-∑ i,x i)/Z = p x*q x
  simp only [q,div_eq_mul_inv,mul_assoc]

/-- The density at the prescribed total displacement normalizes the pinned law. -/
theorem pinnedFreeGammaIncrementLaw_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 0 < m) (initial : Bool) (d : ℝ) :
    IsProbabilityMeasure (pinnedFreeGammaIncrementLaw θ m initial d
      (ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+1)/2) ((m+1)%2!=0) initial d))) := by
  have hz : 0 < freeLogGammaBlockDensity θ ((m+1)/2) ((m+1)%2!=0) initial d := by
    unfold freeLogGammaBlockDensity
    split
    · exact freeLogGammaOddBlockDensity_pos hθ _ _ _
    · exact freeLogGammaPairsDensity_pos hθ _ _
  constructor
  rw [pinnedFreeGammaIncrementLaw_eq_withDensity_product hθ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  have hf : Measurable fun x : Fin m → ℝ => centeredFreeLogGammaStepDensity θ
      (freeLogGammaOrientation initial m) (d-∑ i,x i) :=
    (measurable_centeredFreeLogGammaStepDensity _ _).comp (measurable_const.sub
      (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)))
  rw [lintegral_mul_const _ hf,lintegral_centeredFreeLogGammaStepDensity_eq_block hθ initial m hm,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top]

/-- Separate the first `m` and the last `n` coordinates. -/
@[expose] def freeGammaSplit (m n : ℕ) : (Fin (m+n) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))

private theorem piCongrConstant_apply {A B : Type*} (e : A ≃ B) (x : A → ℝ) (i : B) :
    MeasurableEquiv.piCongrLeft (fun _ : B => ℝ) e x i = x (e.symm i) := by
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [MeasurableEquiv.piCongrLeft_apply_apply,Equiv.symm_apply_apply]

theorem freeGammaSplit_apply {m n : ℕ} (x : Fin (m+n) → ℝ) :
    freeGammaSplit m n x = (fun i => x (Fin.castAdd n i),fun j => x (Fin.natAdd m j)) := by
  ext <;> simp [freeGammaSplit,piCongrConstant_apply,MeasurableEquiv.sumPiEquivProdPi]

private theorem freeLogGammaOrientation_add (initial : Bool) (m n : ℕ) :
    freeLogGammaOrientation (freeLogGammaOrientation initial m) n = freeLogGammaOrientation initial (m+n) := by
  unfold freeLogGammaOrientation
  by_cases hm : m%2=0 <;> by_cases hn : n%2=0
  · simp [hm,hn,show (m+n)%2=0 by omega]
  · simp [hm,hn,show (m+n)%2≠0 by omega]
  · simp [hm,hn,show (m+n)%2≠0 by omega]
  · simp [hm,hn,show (m+n)%2=0 by omega]

private theorem measurePreserving_freeGammaSplit {θ : ℝ} (hθ : 0 < θ) (initial : Bool) (m n : ℕ) :
    MeasurePreserving (freeGammaSplit m n) (freeGammaIncrementProduct θ initial (m+n))
      ((freeGammaIncrementProduct θ initial m).prod
        (freeGammaIncrementProduct θ (freeLogGammaOrientation initial m) n)) := by
  let U (i : Fin (m+n)) := centeredFreeLogGammaStep θ (freeLogGammaOrientation initial i.val)
  let V (j : Fin m ⊕ Fin n) := U (finSumFinEquiv j)
  let (i : Fin (m+n)) : IsProbabilityMeasure (U i) := centeredFreeLogGammaStep_isProbabilityMeasure hθ _
  let (j : Fin m ⊕ Fin n) : IsProbabilityMeasure (V j) :=
    inferInstanceAs (IsProbabilityMeasure (U (finSumFinEquiv j)))
  have he := (measurePreserving_sumPiEquivProdPi V).comp
    (measurePreserving_piCongrLeft V finSumFinEquiv.symm)
  have hDom : (Measure.pi fun j => V (finSumFinEquiv.symm j)) = freeGammaIncrementProduct θ initial (m+n) := by
    unfold V
    simp only [Equiv.apply_symm_apply]
    rfl
  have hL : (Measure.pi fun (i : Fin m) => V (Sum.inl i)) = freeGammaIncrementProduct θ initial m := rfl
  have hR : (Measure.pi fun (j : Fin n) => V (Sum.inr j)) =
      freeGammaIncrementProduct θ (freeLogGammaOrientation initial m) n := by
    unfold V U freeGammaIncrementProduct
    congr 1
    funext j
    exact congrArg (centeredFreeLogGammaStep θ) (freeLogGammaOrientation_add initial m j.val).symm
  rw [hDom,hL,hR] at he
  exact he

private theorem map_withDensity_equiv_freeGamma {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} (e : A ≃ᵐ B) (he : MeasurePreserving e μ ν) (f : A → ℝ≥0∞) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS,withDensity_apply _ (hS.preimage e.measurable),
    withDensity_apply _ hS,←lintegral_indicator (hS.preimage e.measurable),←lintegral_indicator hS,
    ←(he.symm e).lintegral_comp_emb e.symm.measurableEmbedding ((e ⁻¹' S).indicator f)]
  exact lintegral_congr fun z => by
    by_cases hz : z ∈ S <;> simp [hz,Set.indicator]

/-- The exact pinned prefix law. The unconditioned prefix is weighted by the
remaining block density, evaluated at the displacement to the pinned endpoint. -/
theorem map_prefix_pinnedFreeGammaIncrementLaw {θ : ℝ} (hθ : 0 < θ) (m n : ℕ) (hn : 0 < n)
    (initial : Bool) (d : ℝ) (Z : ℝ≥0∞) :
    (pinnedFreeGammaIncrementLaw θ (m+n) initial d Z).map (fun x i => x (Fin.castAdd n i)) =
      (freeGammaIncrementProduct θ initial m).withDensity (fun x => ENNReal.ofReal
        (freeLogGammaBlockDensity θ ((n+1)/2) ((n+1)%2!=0) (freeLogGammaOrientation initial m) (d-∑ i,x i))/Z) := by
  let e := freeGammaSplit m n
  let b := freeLogGammaOrientation initial m
  let μ := freeGammaIncrementProduct θ initial m
  let ν := freeGammaIncrementProduct θ b n
  let _ : IsProbabilityMeasure μ := freeGammaIncrementProduct_isProbabilityMeasure hθ initial m
  let _ : IsProbabilityMeasure ν := freeGammaIncrementProduct_isProbabilityMeasure hθ b n
  let p (x : Fin m → ℝ) := ∑ i,x i
  let q (y : Fin n → ℝ) := ∑ i,y i
  let D := centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation b n)
  have hSum (x : Fin (m+n) → ℝ) : (∑ i,x i) = p (e x).1+q (e x).2 := by
    rw [show e x = _ from freeGammaSplit_apply x]
    exact Fin.sum_univ_add _
  have hForm : (fun x : Fin (m+n) → ℝ => centeredFreeLogGammaStepDensity θ
      (freeLogGammaOrientation initial (m+n)) (d-∑ i,x i)/Z) ∘ e.symm =
      fun z : (Fin m → ℝ) × (Fin n → ℝ) => D (d-p z.1-q z.2)/Z := by
    funext z
    simp only [Function.comp_apply,hSum,MeasurableEquiv.apply_symm_apply,←freeLogGammaOrientation_add]
    change D (d-(p z.1+q z.2))/Z = D (d-p z.1-q z.2)/Z
    rw [sub_add_eq_sub_sub]
  have he : MeasurePreserving e (freeGammaIncrementProduct θ initial (m+n)) (μ.prod ν) :=
    measurePreserving_freeGammaSplit hθ initial m n
  have hp : Measurable p := Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)
  have hq : Measurable q := Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)
  have hD : Measurable D := measurable_centeredFreeLogGammaStepDensity _ _
  have heval : (fun x i => x (Fin.castAdd n i)) = Prod.fst ∘ e := by
    funext x
    exact (congrArg Prod.fst (freeGammaSplit_apply x)).symm
  rw [heval,←Measure.map_map measurable_fst e.measurable,pinnedFreeGammaIncrementLaw_eq_withDensity_product hθ,
    map_withDensity_equiv_freeGamma e he,hForm,fst_pinnedIncrementLaw μ ν p q D d Z hp hq hD]
  congr 1
  funext x
  exact congrArg (fun a : ℝ≥0∞ => a/Z) (lintegral_centeredFreeLogGammaStepDensity_eq_block hθ b n hn (d-p x))

end HalfSpaceKPZ.Polymer

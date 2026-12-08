import AggarwalHuang.HermiteConfigurationSymmetry
import AggarwalHuang.HermiteMarginalFactorial

/-!
# Marginals of the labelled Dyson law

The determinant of retained coordinates is the marginal density,
with the factorial normalization for the omitted labels.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

noncomputable section

local notation "γ" => gaussianReal 0 1

private theorem measurePreserving_uncurry_pi {α β X : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry α β X).symm
      (Measure.pi (fun _ : α => Measure.pi fun _ : β => μ))
      (Measure.pi fun _ : α × β => μ) := by
  let e := (MeasurableEquiv.curry α β X).symm
  refine ⟨e.measurable,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' (univ.pi s) = univ.pi (fun i : α => univ.pi fun j : β => s (i,j)) := by
    ext x
    simp only [mem_preimage,Set.mem_univ_pi]
    exact ⟨fun h i j => h (i,j),fun h p => h p.1 p.2⟩
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

private theorem siteCount_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (s : κ → ℝ) (u : ℝ) :
    siteCount (s ∘ e) u = siteCount s u := by
  simp only [siteCount_eq_sum,Function.comp_apply]
  exact Equiv.sum_comp e (fun i => if s i = u then 1 else 0)

private theorem full_siteCount {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (i : Fin (m+1)) :
    siteCount (fun p : Fin (m+1) × Fin n => t p.1) (t i) = n := by
  rw [siteCount_eq_sum,Fintype.sum_prod_type]
  simp [ht.injective.eq_iff]

theorem labelled_siteCount {ι : Type*} [Fintype ι]
    {m n q : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (e : (ι ⊕ Fin q) ≃ Fin (m+1) × Fin n) (i : Fin (m+1)) :
    siteCount (fun j => t (e (Sum.inl j)).1) (t i) +
      siteCount (fun j => t (e (Sum.inr j)).1) (t i) = n := by
  rw [← siteCount_sum]
  have hE : Sum.elim (fun j => t (e (Sum.inl j)).1) (fun j => t (e (Sum.inr j)).1) =
      (fun p => t p.1) ∘ e := by
    funext j
    cases j <;> rfl
  rw [hE,siteCount_comp_equiv,full_siteCount ht]

private theorem map_fst_withDensity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite ν] {f : X × Y → ℝ≥0∞}
    (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, f (x,y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs,← lintegral_indicator (measurable_fst hs),
    ← lintegral_indicator hs]
  rw [lintegral_prod _ (hf.indicator (measurable_fst hs)).aemeasurable]
  apply lintegral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx,show ∀ y : Y, (x,y) ∈ Prod.fst ⁻¹' s from fun _ => hx]
  · simp [Set.indicator_of_notMem hx,show ∀ y : Y, (x,y) ∉ Prod.fst ⁻¹' s from fun _ => hx]

/-- Keep an arbitrary subset of labels of the symmetrically labelled
Dyson configuration. The actual marginal is the smaller Hermite
determinant, normalized by the corresponding falling factorials. -/
theorem map_labelledHermiteConfigurationMeasure_retain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n q : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (e : (ι ⊕ Fin q) ≃ (Fin (m+1) × Fin n)) :
    let τ := fun i : ι => (e (Sum.inl i)).1
    let η := fun j : Fin q => (e (Sum.inr j)).1
    let c := ((n.factorial:ℝ≥0∞)^(m+1))⁻¹
    let b := ENNReal.ofReal (∏ i : Fin (m+1), ((siteCount (t ∘ η) (t i)).factorial:ℝ))
    (labelledHermiteConfigurationMeasure n t).map (fun z i => z (τ i) (e (Sum.inl i)).2) =
      (Measure.pi fun _ : ι => γ).withDensity
        (fun x => c*b*ENNReal.ofReal (hermiteSiteDet n (t ∘ τ) x)) := by
  dsimp only
  let τ : ι → Fin (m+1) := fun i => (e (Sum.inl i)).1
  let η : Fin q → Fin (m+1) := fun j => (e (Sum.inr j)).1
  let c := ((n.factorial:ℝ≥0∞)^(m+1))⁻¹
  let bR := ∏ i : Fin (m+1), ((siteCount (t ∘ η) (t i)).factorial:ℝ)
  let γι := Measure.pi fun _ : ι => γ
  let γq := Measure.pi fun _ : Fin q => γ
  let Γ := Measure.pi fun _ : Fin (m+1) => Measure.pi fun _ : Fin n => γ
  let E := (MeasurableEquiv.curry (Fin (m+1)) (Fin n) ℝ).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1) × Fin n => ℝ) e).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)))
  have hE : MeasurePreserving E Γ (γι.prod γq) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ Fin q => γ)).comp
      ((measurePreserving_piCongrLeft (fun _ : Fin (m+1) × Fin n => γ) e).symm.comp
        (measurePreserving_uncurry_pi γ))
  let σ : ι ⊕ Fin q → ℝ := t ∘ Sum.elim τ η
  let D (p : (ι → ℝ) × (Fin q → ℝ)) := hermiteSiteDet n σ (Sum.elim p.1 p.2)
  have hN (i : Fin (m+1)) : siteCount (t ∘ τ) (t i) + siteCount (t ∘ η) (t i) = n :=
    labelled_siteCount ht e i
  have hClock : σ = (fun i => t i.1) ∘ e := by
    funext i
    cases i <;> rfl
  have hD (z : Fin (m+1) → Fin n → ℝ) :
      (multiSliceHermiteMatrix t z).det = D (E z) := by
    unfold D
    rw [hClock]
    have he : Sum.elim (E z).1 (E z).2 = (fun (i : Fin (m+1) × Fin n) => z i.1 i.2) ∘ e := by
      funext i
      cases i <;> rfl
    rw [he,hermiteSiteDet_reindex e]
    rfl
  have hMD : Measurable (fun p => c*ENNReal.ofReal (D p)) := by
    apply measurable_const.mul
    apply ENNReal.measurable_ofReal.comp
    apply measurable_hermiteSiteDet
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  change (labelledHermiteConfigurationMeasure n t).map (Prod.fst ∘ E) = _
  rw [← Measure.map_map measurable_fst E.measurable]
  have hMap : (labelledHermiteConfigurationMeasure n t).map E =
      (γι.prod γq).withDensity (fun p => c*ENNReal.ofReal (D p)) := by
    unfold labelledHermiteConfigurationMeasure
    simp_rw [hD]
    change (Γ.withDensity ((fun p => c*ENNReal.ofReal (D p)) ∘ E)).map E = _
    ext s hs
    rw [Measure.map_apply E.measurable hs,withDensity_apply _ (E.measurable hs),
      withDensity_apply _ hs,← hE.map_eq,Measure.restrict_map E.measurable hs,
      lintegral_map hMD E.measurable]
    rfl
  rw [hMap,map_fst_withDensity_prod γι γq hMD]
  congr 1
  funext x
  have hSlice : Measurable (fun y : Fin q → ℝ => ENNReal.ofReal (D (x,y))) := by
    apply ENNReal.measurable_ofReal.comp
    apply measurable_hermiteSiteDet
    intro i
    cases i with
    | inl i => exact measurable_const
    | inr i => exact measurable_pi_apply i
  rw [lintegral_const_mul _ hSlice]
  have h := hermiteSiteDet_full_marginal_factorial ht τ η hN x
  have hP (y : Fin q → ℝ) : 0 ≤ D (x,y) := by
    apply hermiteSiteDet_nonneg_of_full ht
    intro i
    have hC : t ∘ Sum.elim τ η = Sum.elim (t ∘ τ) (t ∘ η) := by
      funext j
      cases j <;> rfl
    rw [hC,siteCount_sum,hN]
  change _ * (∫⁻ y, ENNReal.ofReal (D (x,y)) ∂γq) = _
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ hP),h.2,
    ENNReal.ofReal_mul (show 0 ≤ bR from Finset.prod_nonneg fun _ _ => by positivity),← mul_assoc]

end

end AggarwalHuang

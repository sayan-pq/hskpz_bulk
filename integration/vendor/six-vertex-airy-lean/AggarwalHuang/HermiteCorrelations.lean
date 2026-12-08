import AggarwalHuang.HermiteSelectionCount

/-!
# Actual finite-dimensional determinantal correlations

Selecting distinct labels in the finite Dyson process gives the
extended Hermite correlation determinant. The number of valid
selections cancels the falling factorial in the labelled marginal.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

local notation "γ" => gaussianReal 0 1

def hermiteSelectionSum {ι : Type*} [Fintype ι] {m n : ℕ}
    (τ : ι → Fin m) (f : (ι → ℝ) → ℝ≥0∞) (z : Fin m → Fin n → ℝ) : ℝ≥0∞ :=
  ∑ p : HermiteSelections n τ, f (fun i => z (p.val i).1 (p.val i).2)

theorem measurable_hermiteSelectionSum {ι : Type*} [Fintype ι] {m n : ℕ}
    (τ : ι → Fin m) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (hermiteSelectionSum (n := n) τ f) :=
  Finset.measurable_fun_sum _ fun p _ => hf.comp (Measurable.of_eval fun i =>
    (measurable_pi_apply (p.val i).2).comp (measurable_pi_apply (p.val i).1))

private theorem hermiteSelectionSum_sort {ι : Type*} [Fintype ι] {m n : ℕ}
    (τ : ι → Fin m) (f : (ι → ℝ) → ℝ≥0∞) (z : Fin m → Fin n → ℝ) :
    hermiteSelectionSum τ f (sortDysonConfiguration z) = hermiteSelectionSum τ f z := by
  let e := hermiteSelections_permuteRanks (τ := τ) (fun i => Tuple.sort (z i))
  unfold hermiteSelectionSum
  calc
    _ = ∑ p : HermiteSelections n τ, f (fun i => z ((e p).val i).1 ((e p).val i).2) := by
      apply Finset.sum_congr rfl
      intro p _
      apply congrArg f
      funext i
      simp only [sortDysonConfiguration,orderedVector_apply_sort,Function.comp_apply]
      rfl
    _ = _ := Equiv.sum_comp e (fun p => f (fun i => z (p.val i).1 (p.val i).2))

private theorem map_labelledHermiteConfiguration_of_selection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (τ : ι → Fin (m+1)) (p : HermiteSelections n τ) :
    let C := (n.factorial:ℝ≥0∞)^(m+1)
    let b := ∏ j : Fin (m+1), (n-siteCount (t ∘ τ) (t j)).factorial
    (labelledHermiteConfigurationMeasure n t).map (fun z i => z (p.val i).1 (p.val i).2) =
      (Measure.pi fun _ : ι => γ).withDensity (fun x =>
        C⁻¹*(b:ℝ≥0∞)*ENNReal.ofReal (hermiteSiteDet n (t ∘ τ) x)) := by
  dsimp only
  obtain ⟨q,e,he⟩ := exists_labelledEquiv_of_embedding p.val
  have hτ : (fun i : ι => (e (Sum.inl i)).1) = τ :=
    funext fun i => (congrArg Prod.fst (he i)).trans (p.property i)
  let η := fun j : Fin q => (e (Sum.inr j)).1
  have hC (j : Fin (m+1)) :
      siteCount (t ∘ η) (t j) = n-siteCount (t ∘ τ) (t j) := by
    have h := labelled_siteCount ht e j
    change siteCount (t ∘ (fun i : ι => (e (Sum.inl i)).1)) (t j) +
      siteCount (t ∘ η) (t j) = n at h
    rw [hτ] at h
    omega
  have hD := map_labelledHermiteConfigurationMeasure_retain ht e
  dsimp only at hD
  rw [hτ] at hD
  have hL : (fun z : Fin (m+1) → Fin n → ℝ => fun i =>
      z (e (Sum.inl i)).1 (e (Sum.inl i)).2) =
      fun z i => z (p.val i).1 (p.val i).2 := by
    funext z i
    rw [he i]
  rw [hL] at hD
  have hB :
      ENNReal.ofReal (∏ j : Fin (m+1), ((siteCount (t ∘ η) (t j)).factorial:ℝ)) =
        (↑(∏ j : Fin (m+1), (n-siteCount (t ∘ τ) (t j)).factorial):ℝ≥0∞) := by
    simp_rw [hC]
    rw [← Nat.cast_prod,ENNReal.ofReal_natCast]
  change _ = (Measure.pi fun _ : ι => γ).withDensity
    (fun x => ((n.factorial:ℝ≥0∞)^(m+1))⁻¹ *
      ENNReal.ofReal (∏ j : Fin (m+1), ((siteCount (t ∘ η) (t j)).factorial:ℝ)) *
      ENNReal.ofReal (hermiteSiteDet n (t ∘ τ) x)) at hD
  simpa only [hB] using hD

/-- The factorial moment at specified observation times of the
stationary Dyson bridge is integration against the corresponding
extended Hermite correlation determinant. -/
theorem lintegral_hermiteSelectionSum_eq_correlation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (τ : ι → Fin (m+1)) (hCount : ∀ j, siteCount (t ∘ τ) (t j) ≤ n)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, hermiteSelectionSum (n := n) τ f (observeStationaryDysonBridgeList t p)
      ∂hermitianBridgeFamilyMeasure n) =
      ∫⁻ x, ENNReal.ofReal (hermiteSiteDet n (t ∘ τ) x)*f x
        ∂Measure.pi fun _ : ι => γ := by
  let μ := labelledHermiteConfigurationMeasure n t
  let C := (n.factorial:ℝ≥0∞)^(m+1)
  let b := ∏ j : Fin (m+1), (n-siteCount (t ∘ τ) (t j)).factorial
  let δ (x : ι → ℝ) := ENNReal.ofReal (hermiteSiteDet n (t ∘ τ) x)
  let J := ∫⁻ x, δ x*f x ∂Measure.pi fun _ : ι => γ
  have hδ : Measurable δ := ENNReal.measurable_ofReal.comp
    (measurable_hermiteSiteDet n _ measurable_pi_apply)
  have hM := measurable_hermiteSelectionSum (n := n) τ hf
  rw [← lintegral_map hM (continuous_observeStationaryDysonBridgeList t).measurable,
    ← map_labelledHermiteConfigurationMeasure_sort ht,
    lintegral_map hM (continuous_sortDysonConfiguration _ _).measurable]
  simp_rw [hermiteSelectionSum_sort]
  have hInt (p : HermiteSelections n τ) :
      (∫⁻ z, f (fun i => z (p.val i).1 (p.val i).2) ∂μ) = C⁻¹*(b:ℝ≥0∞)*J := by
    have hE : Measurable (fun z : Fin (m+1) → Fin n → ℝ =>
        fun i => z (p.val i).1 (p.val i).2) :=
      Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
    rw [← lintegral_map hf hE,map_labelledHermiteConfiguration_of_selection ht τ p]
    change (∫⁻ x, f x ∂(Measure.pi fun _ : ι => γ).withDensity
      (fun x => C⁻¹*(b:ℝ≥0∞)*δ x)) = _
    have hD : Measurable (fun x => C⁻¹ * (b:ℝ≥0∞) * δ x) := measurable_const.mul hδ
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hf]
    change (∫⁻ x, (C⁻¹*(b:ℝ≥0∞)*δ x)*f x ∂Measure.pi fun _ : ι => γ) = _
    rw [show (fun x : ι → ℝ => (C⁻¹*(b:ℝ≥0∞)*δ x)*f x) =
      (fun x => (C⁻¹*(b:ℝ≥0∞))*(δ x*f x)) by funext x; rw [mul_assoc]]
    have hF : Measurable (fun x => δ x * f x) := hδ.mul hf
    exact lintegral_const_mul _ hF
  unfold hermiteSelectionSum
  have hS (p : HermiteSelections n τ) : Measurable (fun z : Fin (m+1) → Fin n → ℝ =>
      f (fun i => z (p.val i).1 (p.val i).2)) :=
    hf.comp (Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply _))
  rw [lintegral_finsetSum _ (fun p _ => hS p)]
  change (∑ p : HermiteSelections n τ, ∫⁻ z, f (fun i => z (p.val i).1 (p.val i).2) ∂μ) = J
  simp_rw [hInt,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard := card_hermiteSelections (n := n) τ
  simp_rw [card_fiber_eq_siteCount ht τ] at hCard
  have hB : Fintype.card (HermiteSelections n τ) * b = n.factorial^(m+1) := by
    rw [hCard]
    unfold b
    rw [← Finset.prod_mul_distrib]
    simp_rw [mul_comm (n.descFactorial _),Nat.factorial_mul_descFactorial (hCount _)]
    simp
  have hR : (Fintype.card (HermiteSelections n τ):ℝ≥0∞)*(b:ℝ≥0∞) = C := by
    unfold C
    exact_mod_cast hB
  have hc₀ : C ≠ 0 := by unfold C; positivity
  have hcT : C ≠ ∞ := ENNReal.pow_ne_top (by simp)
  change (Fintype.card (HermiteSelections n τ):ℝ≥0∞) * (C⁻¹*(b:ℝ≥0∞)*J) = J
  calc
    _ = (C⁻¹*((Fintype.card (HermiteSelections n τ):ℝ≥0∞)*(b:ℝ≥0∞)))*J := by ac_rfl
    _ = _ := by rw [hR,ENNReal.inv_mul_cancel hc₀ hcT,one_mul]

end

end AggarwalHuang

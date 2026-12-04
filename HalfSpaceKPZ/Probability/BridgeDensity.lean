module

public import HalfSpaceKPZ.Probability.SHEChainComposition

/-! # Deterministic bridge densities at ordered insertion times -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

variable {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)

/-- The position density of a heat-kernel bridge at strictly ordered times,
before normalizing by its total endpoint mass. -/
@[expose] def bridgePositionDensity (p : ℝ → ℝ → ℝ → ℝ) {n : ℕ}
    (a b : SpaceTime) (τ : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  kernelChain p n a b (fun i ↦ (x i, τ i))

include H in
theorem integral_heatChain_two_factors (hp : HasHeatSemigroup p)
    (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun w ↦ p s x w * p t w y) ∧
      (∫ w, p s x w * p t w y) = p (s+t) x y := by
  refine ⟨?_, hp s t x y hs ht⟩
  have hnorm (w : ℝ) :
      ‖p s x w * p t w y‖ ≤ ((H s).constant * (H t).constant) *
        (heatKernel s.toNNReal (w-x) * heatKernel t.toNNReal (y-w)) := by
    have h₁ := (H s).le_mul_full s x w hs le_rfl
    have h₂ := (H t).le_mul_full t w y ht le_rfl
    have hx := (H s).nonneg s x w hs
    have hy := (H t).nonneg t w y ht
    rw [Real.norm_of_nonneg (mul_nonneg hx hy)]
    exact (mul_le_mul h₁ h₂ hy (mul_nonneg (H s).constant_nonneg (heatKernel_nonneg _ _))).trans_eq
      (mul_mul_mul_comm (H s).constant _ (H t).constant _)
  have hm₁ : Measurable (fun w ↦ p s x w) := (H s).measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hm₂ : Measurable (fun w ↦ p t w y) := (H t).measurable.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact ((integrable_heatKernel_between (Real.toNNReal_pos.mpr hs).ne'
    (Real.toNNReal_pos.mpr ht).ne' x y).const_mul ((H s).constant * (H t).constant)).mono'
      (hm₁.mul hm₂).aestronglyMeasurable (ae_of_all _ hnorm)

/-- Integrating all intermediate positions gives the deterministic heat
kernel from the initial endpoint to the terminal endpoint. -/
theorem integrable_bridgePositionDensity_of_semigroup {n : ℕ} (hp : HasHeatSemigroup p)
    (hpm : Measurable (fun x : ℝ × ℝ × ℝ ↦ p x.1 x.2.1 x.2.2))
    (hpn : ∀ d x y, 0 < d → 0 ≤ p d x y)
    (hpi : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (a b : SpaceTime) (hab : a.2 < b.2) (τ : Fin n → ℝ)
    (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2) :
    Integrable (bridgePositionDensity p a b τ) ∧
      (∫ z, bridgePositionDensity p a b τ z) = p (b.2 - a.2) a.1 b.1 := by
  induction n generalizing a b with
  | zero =>
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
      ⟨Measure.pi_empty_univ (fun _ : Fin 0 ↦ volume)⟩
    simp only [bridgePositionDensity, kernelChain]
    exact ⟨integrable_const _, by simp [integral_const, measureReal_def]⟩
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm e
    let u := τ 0
    let G (v : ℝ × (Fin n → ℝ)) :=
      p (u - a.2) a.1 v.1 * bridgePositionDensity p (v.1,u) b (τ ∘ Fin.succ) v.2
    have hG : bridgePositionDensity p a b τ ∘ e.symm = G := by
      funext w
      change bridgePositionDensity p a b τ (e.symm w) = G w
      rw [show e.symm w = Fin.cons w.1 w.2 by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]]
      unfold bridgePositionDensity G
      simp only [kernelChain, Fin.cons_zero, ite_eq_left (hbetween 0)]
      rfl
    have hGm : Measurable G := by
      rw [← hG]
      exact ((measurable_kernelChain hpm (n+1)).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (Measurable.of_eval fun i ↦ (measurable_pi_apply i).prodMk measurable_const)))).comp e.symm.measurable
    have hbt (i : Fin n) : (τ ∘ Fin.succ) i ∈ Ioo u b.2 :=
      ⟨hτ (Fin.succ_pos i), (hbetween i.succ).2⟩
    have hm (v : ℝ) := ih (v,u) b (hbetween 0).2 (τ ∘ Fin.succ)
      (hτ.comp (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)) hbt
    have hI (v : ℝ) : Integrable (fun w ↦ G (v,w)) :=
      (hm v).1.const_mul (p (u - a.2) a.1 v)
    have hinner (v : ℝ) : (∫ w, G (v,w)) = p (u - a.2) a.1 v * p (b.2 - u) v b.1 := by
      rw [show (fun w ↦ G (v,w)) = fun w ↦
        p (u - a.2) a.1 v * bridgePositionDensity p (v,u) b (τ ∘ Fin.succ) w from rfl,
        integral_const_mul, (hm v).2]
    have hpos (v : ℝ × (Fin n → ℝ)) : 0 ≤ G v :=
      mul_nonneg (hpn _ _ _ (sub_pos.mpr (hbetween 0).1))
        (kernelChain_nonneg hpn (hbetween 0).2 _)
    have hs := sub_pos.mpr (hbetween 0).1
    have ht := sub_pos.mpr (hbetween 0).2
    have hInt : Integrable G (volume.prod volume) := by
      apply (integrable_prod_iff hGm.aestronglyMeasurable).2
      refine ⟨ae_of_all _ hI, ?_⟩
      simp_rw [Real.norm_of_nonneg (hpos _), hinner]
      exact hpi (u-a.2) (b.2-u) a.1 b.1 hs ht
    refine ⟨(he.integrable_comp_emb e.symm.measurableEmbedding).mp (hG ▸ hInt), ?_⟩
    rw [← he.integral_comp']
    change integral volume (bridgePositionDensity p a b τ ∘ e.symm) = _
    rw [hG]
    change (∫ v, G v ∂((volume : Measure ℝ).prod volume)) = _
    rw [integral_prod G hInt]
    simp_rw [hinner]
    rw [hp _ _ _ _ hs ht, sub_add_sub_cancel' _ _ _]

include H in
/-- The Gaussian comparison gives the integrability needed for the
finite-dimensional bridge density of a heat semigroup. -/
theorem integrable_bridgePositionDensity {n : ℕ} (hp : HasHeatSemigroup p)
    (a b : SpaceTime) (hab : a.2 < b.2) (τ : Fin n → ℝ)
    (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2) :
    Integrable (bridgePositionDensity p a b τ) ∧
      (∫ z, bridgePositionDensity p a b τ z) = p (b.2 - a.2) a.1 b.1 :=
  integrable_bridgePositionDensity_of_semigroup hp (H 0).measurable (H 0).nonneg
    (fun s t x y hs ht ↦ (integral_heatChain_two_factors H hp s t x y hs ht).1)
    a b hab τ hτ hbetween

/-- The normalized finite-dimensional bridge measure at the given insertion
times. The terminal deterministic heat kernel is the normalization. -/
@[expose] def bridgeSkeletonLaw {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (bridgePositionDensity p a b τ z / p (b.2 - a.2) a.1 b.1))

include H in
/-- The normalized bridge measure is a probability measure whenever the
deterministic endpoint mass is strictly positive. -/
theorem isProbabilityMeasure_bridgeSkeletonLaw {n : ℕ} (hp : HasHeatSemigroup p)
    (a b : SpaceTime) (hab : a.2 < b.2) (τ : Fin n → ℝ)
    (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2)
    (hpos : 0 < p (b.2 - a.2) a.1 b.1) :
    IsProbabilityMeasure (bridgeSkeletonLaw (p := p) a b τ) := by
  have h := integrable_bridgePositionDensity H hp a b hab τ hτ hbetween
  have hb (x : Fin n → ℝ) : 0 ≤ bridgePositionDensity p a b τ x :=
    kernelChain_nonneg (H 0).nonneg hab _
  refine ⟨?_⟩
  rw [bridgeSkeletonLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.1.div_const _)
      (ae_of_all _ fun x ↦ div_nonneg (hb x) hpos.le), integral_div, h.2, div_self hpos.ne',
    ENNReal.ofReal_one]

end HalfSpaceKPZ

module

public import HalfSpaceKPZ.Polymer.OConnellYorHigherChaosKernel
import HalfSpaceKPZ.Polymer.OConnellYorSpaceTimeProduct

/-! # Spatial mass of the ordered O'Connell--Yor and SHE coefficients -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem integrable_integral_oyRescaledPathIndicator_space {N : ℕ} (hN : 0 < N)
    (base k : ℕ) {t q : ℝ} (hq : q ∈ Ioo 0 t) {u : Fin k → ℝ}
    (hu : u ∈ oyJumpSimplex k 0 t) (hNo : ∀ l, oyPathTimes 0 t u l ≠ q) :
    Integrable (fun z : ℝ ↦ oyRescaledPathIndicator N (oyDiffusiveTemperature N) base k 0 t u (z,q)) ∧
      (∫ z : ℝ, oyRescaledPathIndicator N (oyDiffusiveTemperature N) base k 0 t u (z,q)) = 1 := by
  classical
  let β := oyDiffusiveTemperature N
  let S := oyDiffusiveSpatialCell N (base+(k-oyLeftJumpCount u q)) q
  have hM : MeasurableSet S := measurableSet_oyDiffusiveSpatialCell N _ q hN
  have hV : volume S = ENNReal.ofReal (√(N:ℝ))⁻¹ := volume_oyDiffusiveSpatialCell N _ q hN
  have hE (z : ℝ) : oyRescaledPathIndicator N β base k 0 t u (z,q) =
      √(N:ℝ)*S.indicator 1 z := by
    rw [oyRescaledPathIndicator,oyWickPathIndicator_eq_of_cut β base k (hq.1.trans hq.2)
      hu (oyDiffusivePoint N (z,q)) hq hNo]
    by_cases hz : z ∈ S
    · rw [ite_eq_left (show ⌊(oyDiffusivePoint N (z,q)).1⌋ =
          ((base+(k-oyLeftJumpCount u (oyDiffusivePoint N (z,q)).2):ℕ):ℤ) from hz),
        indicator_of_mem hz,Pi.one_apply,mul_one]
      change β * β = √(N:ℝ)
      rw [← pow_two]
      exact sq_oyDiffusiveTemperature N
    · rw [ite_eq_right (show ⌊(oyDiffusivePoint N (z,q)).1⌋ ≠
          ((base+(k-oyLeftJumpCount u (oyDiffusivePoint N (z,q)).2):ℕ):ℤ) from hz),
        indicator_of_notMem hz,mul_zero,mul_zero]
  change Integrable (fun z : ℝ ↦ oyRescaledPathIndicator N β base k 0 t u (z,q)) ∧
    (∫ z : ℝ, oyRescaledPathIndicator N β base k 0 t u (z,q)) = 1
  simp_rw [hE]
  refine ⟨((integrableOn_const (C := (1:ℝ)) (μ := volume) (s := S)
    (by rw [hV]; exact ENNReal.ofReal_ne_top)).integrable_indicator hM).const_mul _,?_⟩
  rw [integral_const_mul,integral_indicator_one hM,measureReal_def,hV,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_inv_cancel₀]
  exact (Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)).ne'

set_option maxHeartbeats 800000 in
/-- The rescaled path occupation coefficient has unit mass over the spatial
coordinates at every interior strictly ordered vector of observation times. -/
theorem integrable_integral_oyRescaledOrderMeanIndicator_space {N m : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) {q : Fin m → ℝ} (hq : q ∈ oyJumpSimplex m 0 t) :
    Integrable (fun z : Fin m → ℝ ↦ oyRescaledOrderMeanIndicator N m t x y (fun j ↦ (z j,q j))) ∧
      (∫ z : Fin m → ℝ, oyRescaledOrderMeanIndicator N m t x y (fun j ↦ (z j,q j))) = 1 := by
  let β := oyDiffusiveTemperature N
  let b := (oyDiffusiveRank N y t).toNat
  let k := oyDiffusiveCount N 0 x t y
  let μ := oyJumpLaw k 0 t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k ht
  let I (u : Fin k → ℝ) (j : Fin m) (z : ℝ) := oyRescaledPathIndicator N β b k 0 t u (z,q j)
  let F (p : (Fin k → ℝ) × (Fin m → ℝ)) := ∏ j, I p.1 j (p.2 j)
  have hF : Measurable F := by
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    change Measurable ((Function.uncurry (oyRescaledPathIndicator N β b k 0 t)) ∘
      (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ (p.1,(p.2 j,q j))))
    exact (measurable_oyRescaledPathIndicator N β b k 0 t).comp
      (measurable_fst.prodMk (((measurable_pi_apply j).comp measurable_snd).prodMk measurable_const))
  have hNon (p : (Fin k → ℝ) × (Fin m → ℝ)) : 0 ≤ F p := by
    refine prod_nonneg fun j _ ↦ ?_
    unfold I oyRescaledPathIndicator oyWickPathIndicator
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hS : ∀ᵐ u ∂μ, u ∈ oyJumpSimplex k 0 t :=
    Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k 0 t).measurableSet) _
  have hNo : ∀ᵐ u ∂μ, ∀ j l, oyPathTimes 0 t u l ≠ q j :=
    ae_all_iff.mpr (fun j ↦ ae_oyPathTimes_ne_of_interior k (hq.2 j).1 (hq.2 j).2)
  have hSections : ∀ᵐ u ∂μ, Integrable (fun z ↦ F (u,z)) ∧ (∫ z, F (u,z)) = 1 := by
    filter_upwards [hS,hNo] with u hu hn
    have hStrip (j : Fin m) := integrable_integral_oyRescaledPathIndicator_space hN b k (hq.2 j) hu (hn j)
    refine ⟨Integrable.fin_nat_prod (fun j ↦ (hStrip j).1),?_⟩
    change (∫ z : Fin m → ℝ, ∏ j, I u j (z j)) = 1
    rw [integral_fin_nat_prod_volume_eq_prod]
    exact prod_eq_one fun j _ ↦ (hStrip j).2
  have hInt : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨hSections.mono fun _ h ↦ h.1, (integrable_const (1:ℝ)).congr ?_⟩
    filter_upwards [hSections] with u hu
    simp_rw [Real.norm_of_nonneg (hNon _)]
    exact hu.2.symm
  have hE (z : Fin m → ℝ) : oyRescaledOrderMeanIndicator N m t x y (fun j ↦ (z j,q j)) =
      ∫ u, F (u,z) ∂μ := by
    unfold oyRescaledOrderMeanIndicator
    simp only [indicator_of_mem (show (fun j ↦ (z j,q j)) ∈ orderedSimplex m from hq.1)]
    rfl
  simp_rw [hE]
  refine ⟨hInt.integral_prod_right,?_⟩
  rw [← integral_prod_symm F hInt,integral_prod F hInt]
  exact (integral_congr_ae (hSections.mono fun _ h ↦ h.2)).trans (by simp)

private theorem measurable_fullChainKernel_joint : Measurable (fun u : ℝ × ℝ × ℝ ↦
    fullChainKernel u.1 u.2.1 u.2.2) := (fullSHEKernelBound 1).measurable

/-- Integrating out each spatial insertion in the full-space chain recovers
one endpoint-to-endpoint heat kernel. -/
theorem integrable_integral_kernelChain_space {m : ℕ} {s t : ℝ} (hst : s < t) (x y : ℝ)
    {q : Fin m → ℝ} (hq : q ∈ oyJumpSimplex m s t) :
    Integrable (fun z : Fin m → ℝ ↦ kernelChain fullChainKernel m (x,s) (y,t) (fun j ↦ (z j,q j))) ∧
      (∫ z : Fin m → ℝ, kernelChain fullChainKernel m (x,s) (y,t) (fun j ↦ (z j,q j))) =
        heatKernel (t-s).toNNReal (y-x) := by
  induction m generalizing s x with
  | zero =>
    simp [kernelChain,fullChainKernel,measureReal_def]
    rw [show (volume : Measure (Fin 0 → ℝ)) univ = 1 from Measure.pi_empty_univ _,
      ENNReal.toReal_one,one_mul]
  | succ m ih =>
    let F (z : Fin (m+1) → ℝ) := kernelChain fullChainKernel (m+1) (x,s) (y,t) (fun j ↦ (z j,q j))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) 0
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
    let q' : Fin m → ℝ := q ∘ Fin.succ
    have hq' : q' ∈ oyJumpSimplex m (q 0) t :=
      ⟨fun _ _ hij ↦ hq.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun j ↦ ⟨hq.1 (Fin.succ_pos j),(hq.2 j.succ).2⟩⟩
    let L (a : ℝ) := heatKernel (q 0-s).toNNReal (a-x)
    let R (a : ℝ) (w : Fin m → ℝ) :=
      kernelChain fullChainKernel m (a,q 0) (y,t) (fun j ↦ (w j,q' j))
    let H (p : ℝ × (Fin m → ℝ)) := L p.1 * R p.1 p.2
    have hH : H = F ∘ e.symm := by
      funext p
      simp [F,H,L,R,q',e,MeasurableEquiv.piFinSuccAbove_symm_apply,kernelChain,fullChainKernel,hq.2 0]
      exact Or.inl (congrArg (kernelChain fullChainKernel m (p.1,q 0) (y,t))
        (funext fun j ↦ by simp))
    have hRm : Measurable (Function.uncurry R) := by
      exact (measurable_kernelChain measurable_fullChainKernel_joint m).comp
        ((measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk
          (Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp measurable_snd).prodMk measurable_const)))
    have hLm : Measurable L := measurable_heatKernel.comp (measurable_const.prodMk (measurable_id.sub_const x))
    have hHm : Measurable H := (hLm.comp measurable_fst).mul hRm
    have hNon (p : ℝ × (Fin m → ℝ)) : 0 ≤ H p :=
      mul_nonneg (heatKernel_nonneg ..)
        (kernelChain_nonneg (fullSHEKernelBound (t-q 0)).nonneg (hq.2 0).2 _)
    have hMass (a : ℝ) : (∫ w, H (a,w)) = L a * heatKernel (t-q 0).toNNReal (y-a) := by
      change (∫ w, L a * R a w) = _
      rw [integral_const_mul,(ih (hq.2 0).2 a hq').2]
    have hLeft := (Real.toNNReal_pos.mpr (sub_pos.mpr (hq.2 0).1)).ne'
    have hRight := (Real.toNNReal_pos.mpr (sub_pos.mpr (hq.2 0).2)).ne'
    have hI : Integrable H := by
      refine (integrable_prod_iff hHm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun a ↦
        (ih (hq.2 0).2 a hq').1.const_mul (L a),?_⟩
      simp_rw [Real.norm_of_nonneg (hNon _),hMass]
      exact integrable_heatKernel_between hLeft hRight x y
    have hQ : (q 0-s).toNNReal + (t-q 0).toNNReal = (t-s).toNNReal := by
      rw [← Real.toNNReal_add (sub_nonneg.mpr (hq.2 0).1.le) (sub_nonneg.mpr (hq.2 0).2.le)]
      congr 1
      ring
    change Integrable F ∧ _
    refine ⟨((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).mp (hH ▸ hI),?_⟩
    change (∫ z, F z) = _
    rw [← (he.symm e).integral_comp' F]
    change (∫ p, (F ∘ e.symm) p) = _
    rw [← hH]
    change (∫ p, H p ∂(volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) = _
    rw [integral_prod H hI]
    simp_rw [hMass]
    exact (integral_heatKernel_between hLeft hRight x y).trans (by rw [hQ])

/-- The normalized full-space SHE coefficient has unit spatial mass. -/
theorem integrable_integral_oyNormalizedSHEOrderKernel_space {m : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : ℝ) {q : Fin m → ℝ} (hq : q ∈ oyJumpSimplex m 0 t) :
    Integrable (fun z : Fin m → ℝ ↦ oyNormalizedSHEOrderKernel m t x y (fun j ↦ (z j,q j))) ∧
      (∫ z : Fin m → ℝ, oyNormalizedSHEOrderKernel m t x y (fun j ↦ (z j,q j))) = 1 := by
  have h := integrable_integral_kernelChain_space ht x y hq
  unfold oyNormalizedSHEOrderKernel
  refine ⟨h.1.div_const _,?_⟩
  rw [integral_div,h.2,sub_zero,div_self (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _).ne']

end HalfSpaceKPZ.Polymer

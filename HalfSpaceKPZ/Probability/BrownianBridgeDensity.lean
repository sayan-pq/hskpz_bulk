module

public import HalfSpaceKPZ.Probability.BridgeBarrier
public import HalfSpaceKPZ.Probability.BridgePathLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Gaussian transition densities for Brownian cylinder laws -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace HalfSpaceKPZ

/-- The unit triangular matrix taking positions to successive differences from zero. -/
@[expose] def firstDifferenceMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (if i = j then 1 else 0) - (if j.val + 1 = i.val then 1 else 0)

private theorem det_firstDifferenceMatrix (n : ℕ) : (firstDifferenceMatrix n).det = 1 := by
  have hl : (firstDifferenceMatrix n).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hneq : i ≠ j := hij'.ne
    have hnot : j.val + 1 ≠ i.val := by omega
    simp [firstDifferenceMatrix, hneq, hnot]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [firstDifferenceMatrix]

theorem firstDifferenceMatrix_mulVec_eval {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    (firstDifferenceMatrix n).mulVec z i =
      z i - if hi : i.val = 0 then 0 else z ⟨i.val - 1, by omega⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, firstDifferenceMatrix, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul]
  have hd : (∑ j : Fin n, if i = j then z j else 0) = z i := by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [hd]
  congr 1
  split_ifs with hi
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  · let j₀ : Fin n := ⟨i.val - 1, by omega⟩
    have h (j : Fin n) : j.val + 1 = i.val ↔ j = j₀ :=
      ⟨fun h ↦ Fin.ext (by dsimp [j₀]; omega), fun h ↦ by subst j; dsimp [j₀]; omega⟩
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

theorem firstDifferenceMatrix_measurePreserving (n : ℕ) :
    MeasurePreserving (firstDifferenceMatrix n).mulVecLin volume volume := by
  have hd := det_firstDifferenceMatrix n
  refine ⟨(firstDifferenceMatrix n).mulVecLin.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num), hd]
  simp

theorem volume_withDensity_pi_real {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) (h₀ : ∀ i x, 0 ≤ f i x) :
    (Measure.pi fun i ↦ (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f i x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  classical
  have hfin (i : ι) : IsFiniteMeasure ((volume : Measure ℝ).withDensity
      (fun x ↦ ENNReal.ofReal (f i x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf i) (ae_of_all _ (h₀ i))]
    exact ENNReal.ofReal_lt_top
  let _ (i : ι) := hfin i
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.pi (Set.to_countable univ) fun i _ ↦ hS i),
    volume_pi, Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod_dep fun i ↦ (hf i).integrableOn)
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ h₀ i (x i)),
    integral_fintype_prod_eq_prod]
  simp_rw [withDensity_apply _ (hS _)]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ ↦
      ofReal_integral_eq_lintegral_ofReal (hf i).integrableOn (ae_of_all _ (h₀ i))
  · exact fun i _ ↦ integral_nonneg (h₀ i)

/-- The ordered Brownian positions after time zero have the product of
their consecutive deterministic Gaussian transition densities. -/
theorem map_brownianPathLaw_positions {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) :
    let Δ (i : Fin n) := τ i.succ - τ i.castSucc
    brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ fun i : Fin n ↦ p (τ i.succ)) =
      volume.withDensity (fun z : Fin n → ℝ ↦ ENNReal.ofReal
        (∏ i : Fin n, heatKernel (Δ i) ((firstDifferenceMatrix n).mulVec z i))) := by
  let Δ (i : Fin n) := τ i.succ - τ i.castSucc
  have hΔ (i : Fin n) : Δ i ≠ 0 := (tsub_pos_of_lt (hτ Fin.castSucc_lt_succ)).ne'
  let B := fun t (p : C(ℝ≥0, ℝ)) ↦ p t
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  let X (i : Fin n) (p : C(ℝ≥0, ℝ)) := B (τ i.succ) p - B (τ i.castSucc) p
  have hXm (i : Fin n) : Measurable (X i) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hI : iIndepFun X brownianPathLaw := hB.hasIndepIncrements n τ hτ.monotone
  have hX (i : Fin n) : brownianPathLaw.map (X i) = gaussianReal 0 (Δ i) := by
    have h := (hB.hasLaw_sub (τ i.succ) (τ i.castSucc)).map_eq
    have hdist : nnDist ((τ i.succ : ℝ≥0) : ℝ) (τ i.castSucc : ℝ) = Δ i := by
      apply NNReal.eq
      have hi : τ i.castSucc ≤ τ i.succ := (hτ Fin.castSucc_lt_succ).le
      have hi' : (τ i.castSucc : ℝ) ≤ (τ i.succ : ℝ) := hi
      rw [coe_nnDist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi'), NNReal.coe_sub hi]
    exact h.trans (congrArg (gaussianReal 0) hdist)
  have hPi : brownianPathLaw.map (fun p i ↦ X i p) =
      volume.withDensity (fun y : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, heatKernel (Δ i) (y i))) := by
    rw [hI.map_fun_eq_pi_map (fun i ↦ (hXm i).aemeasurable)]
    simp_rw [hX, gaussianReal_of_var_ne_zero _ (hΔ _)]
    exact volume_withDensity_pi_real (fun i ↦ heatKernel (Δ i))
      (fun i ↦ integrable_heatKernel _) (fun i ↦ heatKernel_nonneg _)
  let F := (firstDifferenceMatrix n).mulVecLin
  let V (p : C(ℝ≥0, ℝ)) (i : Fin n) := B (τ i.succ) p
  have hV : Measurable V := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _
  have hFM := firstDifferenceMatrix_measurePreserving n
  have hFe : MeasurableEmbedding F := hFM.measurable.measurableEmbedding
    (Matrix.mulVec_injective_of_det_ne_zero (by rw [det_firstDifferenceMatrix]; norm_num))
  let G (y : Fin n → ℝ) := ENNReal.ofReal (∏ i, heatKernel (Δ i) (y i))
  have hG : Measurable G := by
    unfold G heatKernel
    fun_prop
  apply hFe.map_injective
  rw [Measure.map_map hFM.measurable hV]
  calc
    brownianPathLaw.map (F ∘ V) = brownianPathLaw.map (fun p i ↦ X i p) := by
      apply Measure.map_congr
      filter_upwards [hB.eval_zero_ae_eq_zero] with p h₀
      funext i
      change (firstDifferenceMatrix n).mulVec (V p) i = X i p
      rw [firstDifferenceMatrix_mulVec_eval]
      by_cases h : i.val = 0
      · have h' : i.castSucc = 0 := Fin.ext h
        simp [V, X, B, h, h', hτ₀, show p 0 = 0 from h₀]
      · have h' : (⟨i.val - 1, by omega⟩ : Fin n).succ = i.castSucc := Fin.ext (by simp; omega)
        simp [V, X, B, h, h']
    _ = volume.withDensity G := hPi
    _ = (volume.withDensity (G ∘ F)).map F := by
      symm
      apply Measure.ext
      intro S hS
      rw [Measure.map_apply hFM.measurable hS, withDensity_apply _ (hS.preimage hFM.measurable),
        withDensity_apply _ hS, ← lintegral_indicator (hS.preimage hFM.measurable),
        ← lintegral_indicator hS, ← hFM.lintegral_comp_emb hFe (S.indicator G)]
      exact lintegral_congr fun z ↦ Set.indicator_comp_right F

/-- Adding the same affine function of time to each location changes the
heat-chain density by its endpoint parabolic factor. -/
theorem kernelChain_full_affine (n : ℕ) (x v : ℝ) (a b : SpaceTime) (hab : a.2 < b.2)
    (z : Fin n → SpaceTime) :
    let L (q : SpaceTime) : SpaceTime := (q.1 + x + v * q.2,q.2)
    kernelChain fullChainKernel n (L a) (L b) (L ∘ z) =
      Real.exp (-v * (b.1-a.1) - v^2*(b.2-a.2)/2) * kernelChain fullChainKernel n a b z := by
  let L (q : SpaceTime) : SpaceTime := (q.1 + x + v * q.2,q.2)
  have h₁ (a b : SpaceTime) (hab : a.2 < b.2) :
      fullChainKernel ((L b).2-(L a).2) (L a).1 (L b).1 =
        Real.exp (-v * (b.1-a.1) - v^2*(b.2-a.2)/2) *
          fullChainKernel (b.2-a.2) a.1 b.1 := by
    unfold fullChainKernel
    convert heatKernel_add_drift (Real.toNNReal_pos.mpr (sub_pos.mpr hab)).ne'
      (b.1-a.1) v using 2
    · rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]
      dsimp [L]
      ring
    · rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]
  change kernelChain fullChainKernel n (L a) (L b) (L ∘ z) = _
  induction n generalizing a with
  | zero =>
    exact h₁ a b hab
  | succ n ih =>
    rw [kernelChain, kernelChain]
    by_cases hz : (z 0).2 ∈ Ioo a.2 b.2
    · have hL : ((L ∘ z) 0).2 ∈ Ioo (L a).2 (L b).2 := hz
      rw [ite_eq_left hL, ite_eq_left hz]
      change fullChainKernel ((L (z 0)).2-(L a).2) (L a).1 (L (z 0)).1 *
        kernelChain fullChainKernel n (L (z 0)) (L b) (L ∘ (z ∘ Fin.succ)) = _
      rw [h₁ a (z 0) hz.1, ih (z 0) hz.2 (z ∘ Fin.succ)]
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring
    · have hL : ((L ∘ z) 0).2 ∉ Ioo (L a).2 (L b).2 := hz
      rw [ite_eq_right hL, ite_eq_right hz, mul_zero]

theorem kernelChain_full_eq_product {n : ℕ} (a b : SpaceTime) (hab : a.2 < b.2)
    (z : Fin n → SpaceTime) (hz : StrictMono (fun i ↦ (z i).2))
    (hbetween : ∀ i, (z i).2 ∈ Ioo a.2 b.2) :
    let v : Fin (n+2) → SpaceTime := Fin.cons a (Fin.snoc z b)
    kernelChain fullChainKernel n a b z =
      ∏ i : Fin (n+1), fullChainKernel ((v i.succ).2-(v i.castSucc).2) (v i.castSucc).1 (v i.succ).1 := by
  induction n generalizing a with
  | zero =>
    simp [kernelChain, Fin.snoc_zero]
  | succ n ih =>
    let v : Fin (n+3) → SpaceTime := Fin.cons a (Fin.snoc z b)
    change kernelChain fullChainKernel (n+1) a b z =
      ∏ i : Fin (n+2), fullChainKernel ((v i.succ).2-(v i.castSucc).2) (v i.castSucc).1 (v i.succ).1
    have htail : Fin.snoc z b = Fin.cons (α := fun _ ↦ SpaceTime) (z 0) (Fin.snoc (z ∘ Fin.succ) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons, show Fin.cons (z 0) (z ∘ Fin.succ) = z from Fin.cons_self_tail z]
    rw [kernelChain, ite_eq_left (hbetween 0), Fin.prod_univ_succ]
    simp only [v, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, htail, Fin.castSucc_succ]
    exact congrArg (fullChainKernel ((z 0).2-a.2) a.1 (z 0).1 * ·)
      (ih (z 0) (hbetween 0).2 (z ∘ Fin.succ) (hz.comp Fin.strictMono_succ)
        (fun i ↦ ⟨hz (Fin.succ_pos i), (hbetween i.succ).2⟩))

private theorem strictMono_brownianTimeList {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo 0 T) :
    StrictMono (Fin.cons (α := fun _ ↦ ℝ≥0) 0 (Fin.snoc τ T)) := by
  rw [Fin.strictMono_cons]
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using hT
    · simpa only [Fin.snoc_castSucc] using (hbetween j).1
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      have hil : i.val < n := by
        have hj : i.val < (Fin.last n).val := hij
        simpa only [Fin.val_last] using hj
      let i' := i.castLT hil
      have hi : i'.castSucc = i := Fin.castSucc_castLT _ hil
      rw [← hi, Fin.snoc_castSucc, Fin.snoc_last]
      exact (hbetween i').2
    | cast j =>
      have hj : i.val < j.val := hij
      have hil : i.val < n := hj.trans j.isLt
      let i' := i.castLT hil
      have hi : i'.castSucc = i := Fin.castSucc_castLT _ hil
      rw [← hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hτ (show i'.val < j.val from hj)

/-- The Brownian endpoint and the earlier positions jointly have the
unnormalized heat-chain density in endpoint-first coordinates. -/
theorem map_brownianPath_end_and_positions {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo 0 T) :
    brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ (p T,fun i ↦ p (τ i))) =
      (volume.prod volume).withDensity (fun q : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal
        (bridgePositionDensity fullChainKernel (0,0) (q.1,T) (fun i ↦ τ i) q.2)) := by
  let σ : Fin (n+2) → ℝ≥0 := Fin.cons (α := fun _ ↦ ℝ≥0) 0 (Fin.snoc τ T)
  have hσ := strictMono_brownianTimeList T hT τ hτ hbetween
  have hB := map_brownianPathLaw_positions σ hσ (Fin.cons_zero _ _)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) (Fin.last n)
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) (Fin.last n)
  have hEval : (fun p : C(ℝ≥0, ℝ) ↦ (p T,fun i ↦ p (τ i))) =
      E ∘ (fun (p : C(ℝ≥0, ℝ)) i ↦ p (σ i.succ)) := by
    funext p
    exact Prod.ext (by simp [E,σ,MeasurableEquiv.piFinSuccAbove_apply])
      (by funext i; simp [E,σ,MeasurableEquiv.piFinSuccAbove_apply, Fin.init])
  have hChain (q : ℝ × (Fin n → ℝ)) :
      (∏ i : Fin (n+1), heatKernel (σ i.succ - σ i.castSucc)
        ((firstDifferenceMatrix (n+1)).mulVec (E.symm q) i)) =
      bridgePositionDensity fullChainKernel (0,0) (q.1,T) (fun i ↦ τ i) q.2 := by
    have hPos : E.symm q = Fin.snoc q.2 q.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply]
    let z (i : Fin n) : SpaceTime := (q.2 i,τ i)
    let v : Fin (n+2) → SpaceTime :=
      Fin.cons (α := fun _ ↦ SpaceTime) (0,0) (Fin.snoc z (q.1,T))
    have hT' : (0 : ℝ) < (T : ℝ) := hT
    have hbetween' (i : Fin n) : (z i).2 ∈ Ioo (0 : ℝ) T := hbetween i
    have hz : StrictMono (fun i ↦ (z i).2) := fun i j h ↦ hτ h
    rw [bridgePositionDensity, kernelChain_full_eq_product (0,0) (q.1,T) hT' z hz hbetween']
    change _ = ∏ i : Fin (n+1),
      fullChainKernel ((v i.succ).2-(v i.castSucc).2) (v i.castSucc).1 (v i.succ).1
    have ht (i : Fin (n+2)) : (v i).2 = (σ i : ℝ) := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [v, σ]
      · refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [v, σ]
        · simp [v, σ,z]
    have hx (i : Fin (n+1)) : (v i.succ).1 = (Fin.snoc (α := fun _ ↦ ℝ) q.2 q.1) i := by
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [v]
      · simp [v,z]
    apply Finset.prod_congr rfl
    intro i _
    rw [fullChainKernel, ht, ht, ← NNReal.coe_sub (hσ Fin.castSucc_lt_succ).le, Real.toNNReal_coe,
      hPos, firstDifferenceMatrix_mulVec_eval, hx]
    congr 2
    by_cases h0 : i.val = 0
    · have hi : i.castSucc = 0 := Fin.ext h0
      simp [h0, hi, v]
    · have hi : (⟨i.val-1, by omega⟩ : Fin (n+1)).succ = i.castSucc := by
        apply Fin.ext
        simp
        omega
      simp only [dite_eq_right h0, ← hx, hi]
  rw [hEval, ← Measure.map_map E.measurable
    (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _), hB]
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply E.measurable hS, withDensity_apply _ (hS.preimage E.measurable), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage E.measurable), ← lintegral_indicator hS]
  rw [← hE.symm E |>.lintegral_comp_emb E.symm.measurableEmbedding]
  apply lintegral_congr
  intro q
  by_cases hq : q ∈ S
  · rw [indicator_of_mem hq, indicator_of_mem (show E.symm q ∈ E ⁻¹' S by simpa)]
    exact congrArg ENNReal.ofReal (hChain q)
  · rw [indicator_of_notMem hq, indicator_of_notMem (show E.symm q ∉ E ⁻¹' S by simpa)]

private def vectorCentering {n : ℕ} (v : Fin n → ℝ) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) where
  toFun q := (q.1, fun i ↦ q.2 i - v i * q.1)
  invFun q := (q.1, fun i ↦ q.2 i + v i * q.1)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (funext fun _ ↦ add_sub_cancel_right _ _)
  measurable_toFun :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).sub (measurable_fst.const_mul (v i)))
  measurable_invFun :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).add (measurable_fst.const_mul (v i)))

private theorem measurePreserving_vectorCentering {n : ℕ} (v : Fin n → ℝ) :
    MeasurePreserving (vectorCentering v) (volume.prod volume) (volume.prod volume) := by
  change MeasurePreserving (fun q : ℝ × (Fin n → ℝ) ↦ (q.1, fun i ↦ q.2 i - v i * q.1))
    (volume.prod volume) (volume.prod volume)
  apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun y (z : Fin n → ℝ) i ↦ z i - v i * y)
  · exact (vectorCentering v).measurable.snd
  · exact ae_of_all _ fun c ↦ by
      have h : (fun (z : Fin n → ℝ) i ↦ z i - v i * c) =
          (fun z ↦ z + (fun i ↦ -(v i * c))) :=
        funext fun z ↦ funext fun i ↦ sub_eq_add_neg _ _
      rw [h]
      exact (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (fun i ↦ -(v i * c))).map_eq

private theorem map_withDensity_measurePreserving_equiv {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    (E : A ≃ᵐ B) (hE : MeasurePreserving E μ ν) (f : A → ℝ≥0∞) :
    (μ.withDensity f).map E = ν.withDensity (f ∘ E.symm) := by
  ext S hS
  rw [Measure.map_apply E.measurable hS, withDensity_apply _ (hS.preimage E.measurable),
    withDensity_apply _ hS, ← lintegral_indicator (hS.preimage E.measurable),
    ← lintegral_indicator hS, ← (hE.symm E).lintegral_comp_emb E.symm.measurableEmbedding
      ((E ⁻¹' S).indicator f)]
  exact lintegral_congr fun z ↦ by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem (show E.symm z ∈ E ⁻¹' S by simpa)]
      rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem (show E.symm z ∉ E ⁻¹' S by simpa)]

private theorem bridgePositionDensity_affine {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (τ : Fin n → ℝ≥0) (z : Fin n → ℝ) :
    bridgePositionDensity fullChainKernel (x,0) (y,T) (fun i ↦ τ i)
      (fun i ↦ z i + (x + ((τ i : ℝ)/(T : ℝ)) * (y-x))) =
      (heatKernel T (y-x) / heatKernel T 0) *
        bridgePositionDensity fullChainKernel (0,0) (0,T) (fun i ↦ τ i) z := by
  have hT' : (0 : ℝ) < (T : ℝ) := hT
  let v := (y-x)/(T : ℝ)
  have hxy : x + v*(T : ℝ) = y := by dsimp [v]; field_simp; ring
  have hτ (i : Fin n) : z i + (x + ((τ i : ℝ)/(T : ℝ)) * (y-x)) =
      z i + x + v * (τ i : ℝ) := by dsimp [v]; ring
  have hg : heatKernel T (y-x) = Real.exp (-v^2*(T : ℝ)/2) * heatKernel T 0 := by
    have hp := heatKernel_add_drift hT.ne' 0 v
    have hv : v * (T : ℝ) = y-x := by dsimp [v]; field_simp
    simpa only [zero_add, hv, mul_zero, zero_sub, neg_div, neg_mul] using hp
  simp_rw [hτ, bridgePositionDensity]
  rw [hg, mul_div_cancel_right₀ _ (heatKernel_pos hT.ne' 0).ne']
  have h := kernelChain_full_affine n x v (0,0) (0,T) hT' (fun i ↦ (z i,τ i))
  change kernelChain fullChainKernel n (0+x+v*0,0) (0+x+v*(T : ℝ),T)
    (fun i ↦ (z i + x + v*(τ i : ℝ),τ i)) =
      Real.exp (-v*(0-0)-v^2*((T : ℝ)-0)/2) * _ at h
  simpa only [zero_add, mul_zero, add_zero, hxy, sub_zero, neg_zero, zero_sub, neg_div, neg_mul] using h

/-- The positions of the centered Brownian bridge have normalized heat-chain density. -/
theorem map_brownianCenteredBridge_positions {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo 0 T) :
    brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ fun i ↦ brownianBridgePath T 0 0 p (τ i)) =
      bridgeSkeletonLaw (p := fullChainKernel) (0,0) (0,T) (fun i ↦ τ i) := by
  let V (p : C(ℝ≥0, ℝ)) := (p T,fun i ↦ p (τ i))
  have hV : Measurable V := (ContinuousMap.measurable_eval T).prodMk
    (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (τ i))
  let E := vectorCentering (fun i : Fin n ↦ (τ i : ℝ)/(T : ℝ))
  have hE := measurePreserving_vectorCentering (fun i : Fin n ↦ (τ i : ℝ)/(T : ℝ))
  let D := bridgeSkeletonLaw (p := fullChainKernel) (0,0) (0,T) (fun i ↦ τ i)
  have hT' : (0 : ℝ) < (T : ℝ) := hT
  let _ : IsProbabilityMeasure D :=
    isProbabilityMeasure_bridgeSkeletonLaw fullSHEKernelBound hasHeatSemigroup_fullChainKernel
      (0,0) (0,T) hT' (fun i ↦ (τ i : ℝ)) (fun i j h ↦ hτ h) (fun i ↦ hbetween i)
      (by simpa [fullChainKernel] using heatKernel_pos hT.ne' 0)
  have hh : Measurable (fun y : ℝ ↦ ENNReal.ofReal (heatKernel T y)) := by
    unfold heatKernel
    fun_prop
  have hD : Measurable (fun z : Fin n → ℝ ↦ ENNReal.ofReal
      (bridgePositionDensity fullChainKernel (0,0) (0,T) (fun i ↦ τ i) z / heatKernel T 0)) :=
    (((measurable_kernelChain (fullSHEKernelBound 0).measurable n).comp
      (measurable_const.prodMk (measurable_const.prodMk (Measurable.of_eval fun i ↦
        (measurable_pi_apply i).prodMk measurable_const)))).div_const _).ennreal_ofReal
  have hEq : brownianPathLaw.map (E ∘ V) = (gaussianReal 0 T).prod D := by
    rw [← Measure.map_map E.measurable hV, show brownianPathLaw.map V = _ from
      map_brownianPath_end_and_positions T hT τ hτ hbetween,
      map_withDensity_measurePreserving_equiv E hE]
    have hg : gaussianReal 0 T = (volume : Measure ℝ).withDensity
        (fun y ↦ ENNReal.ofReal (heatKernel T y)) := by
      rw [gaussianReal_of_var_ne_zero 0 hT.ne']
      rfl
    have hd : D = (volume : Measure (Fin n → ℝ)).withDensity (fun z ↦ ENNReal.ofReal
        (bridgePositionDensity fullChainKernel (0,0) (0,T) (fun i ↦ τ i) z / heatKernel T 0)) := by
      simp [D, bridgeSkeletonLaw, fullChainKernel]
    rw [hg, hd]
    rw [prod_withDensity hh hD]
    congr 1
    funext q
    have h := bridgePositionDensity_affine T hT 0 q.1 τ q.2
    simp only [zero_add, sub_zero] at h
    change ENNReal.ofReal (bridgePositionDensity fullChainKernel (0,0) (q.1,T)
      (fun i ↦ τ i) (fun i ↦ q.2 i + (τ i : ℝ) / (T : ℝ) * q.1)) = _
    rw [h, show (heatKernel T q.1 / heatKernel T 0) *
        bridgePositionDensity fullChainKernel (0,0) (0,T) (fun i ↦ τ i) q.2 =
      heatKernel T q.1 * (bridgePositionDensity fullChainKernel (0,0) (0,T)
        (fun i ↦ τ i) q.2 / heatKernel T 0) by ring,
      ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
  have hm : Measurable (E ∘ V) := E.measurable.comp hV
  have hP : (fun p : C(ℝ≥0, ℝ) ↦ fun i ↦ brownianBridgePath T 0 0 p (τ i)) =
      Prod.snd ∘ E ∘ V := by
    funext p i
    simp [brownianBridgePath, bridge, centeredBridge, E, V, vectorCentering]
  rw [hP, ← Measure.map_map measurable_snd hm, hEq, Measure.map_snd_prod]
  simp [D]

/-- The finite-dimensional distributions of the usual Brownian bridge from
`x` to `y` are exactly the normalized products of heat kernels. -/
theorem map_brownianBridge_positions {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo 0 T) :
    brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ fun i ↦ brownianBridgePath T x y p (τ i)) =
      bridgeSkeletonLaw (p := fullChainKernel) (x,0) (y,T) (fun i ↦ τ i) := by
  let d (i : Fin n) := x + (τ i : ℝ)/(T : ℝ)*(y-x)
  let E := MeasurableEquiv.addRight d
  have hE := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) d
  let Z (p : C(ℝ≥0, ℝ)) (i : Fin n) := brownianBridgePath T 0 0 p (τ i)
  have hZ : Measurable Z := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (τ i)).comp (measurable_brownianBridgePath _ _ _)
  have hEq : (fun p : C(ℝ≥0, ℝ) ↦ fun i ↦ brownianBridgePath T x y p (τ i)) =
      E ∘ Z := by
    funext p i
    change centeredBridge T (fun r (q : C(ℝ≥0, ℝ)) ↦ q r) (τ i) p + d i =
      brownianBridgePath T 0 0 p (τ i) + d i
    simp [brownianBridgePath, bridge]
  rw [hEq, ← Measure.map_map E.measurable hZ,
    show brownianPathLaw.map Z = _ from map_brownianCenteredBridge_positions T hT τ hτ hbetween]
  simp only [bridgeSkeletonLaw]
  rw [map_withDensity_measurePreserving_equiv E hE]
  congr 1
  funext z
  have hT0 := (heatKernel_pos hT.ne' 0).ne'
  have hTxy := (heatKernel_pos hT.ne' (y-x)).ne'
  have hD := bridgePositionDensity_affine T hT x y τ (E.symm z)
  have heq : (fun i ↦ E.symm z i + d i) = z := E.apply_symm_apply z
  rw [show (fun i ↦ E.symm z i + (x + ((τ i : ℝ)/(T : ℝ)) * (y-x))) =
      z from heq] at hD
  change ENNReal.ofReal (bridgePositionDensity fullChainKernel (0,0) (0,T) (fun i ↦ τ i)
      (E.symm z) / fullChainKernel ((T : ℝ)-0) 0 0) = _
  rw [show fullChainKernel ((T : ℝ)-0) 0 0 = heatKernel T 0 by simp [fullChainKernel],
    show fullChainKernel ((T : ℝ)-0) x y = heatKernel T (y-x) by simp [fullChainKernel], hD]
  congr 1
  field_simp

end HalfSpaceKPZ

module

public import HalfSpaceKPZ.Polymer.BrownianBridgeLatticeDensity
public import HalfSpaceKPZ.Probability.IntegralFourFunctions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Continuous association on a strictly ordered Brownian bridge grid -/

noncomputable section
public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem volume_preserving_uncurry_real {I J : Type*} [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ).symm volume volume := by
  let e := (MeasurableEquiv.curry I J ℝ).symm
  refine ⟨e.measurable,?_⟩
  rw [volume_pi (α := fun _ : I × J ↦ ℝ)]
  symm
  apply Measure.pi_eq
  intro S mS
  rw [Measure.map_apply e.measurable (.univ_pi mS)]
  have h : e ⁻¹' univ.pi S = univ.pi (fun i ↦ univ.pi (fun j ↦ S (i,j))) := by
    ext u
    simp only [mem_preimage,mem_univ_pi]
    exact ⟨fun h i j ↦ h (i,j),fun h a ↦ h a.1 a.2⟩
  rw [h,volume_pi_pi]
  simp_rw [volume_pi_pi]
  exact (Fintype.prod_prod_type fun p : I × J ↦ (volume : Measure ℝ) (S p)).symm

private theorem exists_gridMatrixVolumeEquiv (m n : ℕ) :
    ∃ e : (Fin (Fintype.card (Fin m × Fin n)) → ℝ) ≃ᵐ (Fin m → Fin n → ℝ),
      MeasurePreserving e volume volume ∧ Monotone e ∧
      (∀ u v, e (u ⊓ v) = e u ⊓ e v) ∧ (∀ u v, e (u ⊔ v) = e u ⊔ e v) := by
  let I := Fin m × Fin n
  let j := (Fintype.equivFin I).symm
  let e₀ := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) j
  let e₁ := MeasurableEquiv.curry (Fin m) (Fin n) ℝ
  let e := e₀.trans e₁
  have hMP : MeasurePreserving e volume volume :=
    (volume_preserving_uncurry_real.symm e₁.symm).comp (volume_measurePreserving_piCongrLeft _ j)
  have hE (a : Fin (Fintype.card I) → ℝ) (i : Fin m) (k : Fin n) : e a i k = a (j.symm (i,k)) := by
    change e₀ a (i,k) = _
    simpa only [Equiv.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ ℝ) j a (j.symm (i,k))
  have hMon : Monotone e := by
    intro a b hab i k
    rw [hE,hE]
    exact hab _
  have hInf (a b : Fin (Fintype.card I) → ℝ) : e (a ⊓ b) = e a ⊓ e b := by
    funext i k
    simp only [hE,Pi.inf_apply]
  have hSup (a b : Fin (Fintype.card I) → ℝ) : e (a ⊔ b) = e a ⊔ e b := by
    funext i k
    simp only [hE,Pi.sup_apply]
  exact ⟨e,hMP,hMon,hInf,hSup⟩

private theorem integral_fkg_volume_matrix {m n : ℕ} (w f g : (Fin m → Fin n → ℝ) → ℝ) {B : ℝ}
    (mw : Measurable w) (iw : Integrable w) (hw : ∀ z, w z ∈ Icc 0 B)
    (H : ∀ u v, w u*w v ≤ w (u ⊓ v)*w (u ⊔ v))
    (mf : Measurable f) (mg : Measurable g) (hf : Monotone f) (hg : Monotone g)
    (bf : ∀ z, f z ∈ Icc 0 1) (bg : ∀ z, g z ∈ Icc 0 1) :
    (∫ z,w z*f z)*(∫ z,w z*g z) ≤ (∫ z,w z)*(∫ z,w z*(f z*g z)) := by
  obtain ⟨e,hMP,hMon,hInf,hSup⟩ := exists_gridMatrixVolumeEquiv m n
  have h := integral_fkg_volume_fin (w ∘ e) (f ∘ e) (g ∘ e) (mw.comp e.measurable)
    (hMP.integrable_comp_of_integrable iw) (fun a ↦ hw (e a))
    (fun a b ↦ by simpa only [Function.comp_apply,hInf,hSup] using H (e a) (e b))
    (mf.comp e.measurable) (mg.comp e.measurable) (hf.comp hMon) (hg.comp hMon)
    (fun a ↦ bf (e a)) (fun a ↦ bg (e a))
  simpa only [Function.comp_apply,hMP.integral_comp' (fun z ↦ w z*f z),hMP.integral_comp' (fun z ↦ w z*g z),
    hMP.integral_comp' w,hMP.integral_comp' (fun z ↦ w z*(f z*g z))] using h

private theorem integral_mixed_fkg_volume_matrix {m n : ℕ}
    (w₀ w₁ f : (Fin m → Fin n → ℝ) → ℝ) {B : ℝ}
    (mw₀ : Measurable w₀) (mw₁ : Measurable w₁) (iw₀ : Integrable w₀) (iw₁ : Integrable w₁)
    (bw₀ : ∀ z, w₀ z ∈ Icc 0 B) (bw₁ : ∀ z, w₁ z ∈ Icc 0 B)
    (H : ∀ u v, w₀ u*w₁ v ≤ w₀ (u ⊓ v)*w₁ (u ⊔ v))
    (mf : Measurable f) (hf : Monotone f) (bf : ∀ z, f z ∈ Icc 0 1) :
    (∫ z,w₀ z*f z)*(∫ z,w₁ z) ≤ (∫ z,w₀ z)*(∫ z,w₁ z*f z) := by
  obtain ⟨e,hMP,hMon,hInf,hSup⟩ := exists_gridMatrixVolumeEquiv m n
  let W : Fin 4 → (Fin m → Fin n → ℝ) → ℝ :=
    ![fun z ↦ w₀ z*f z,w₁,w₀,fun z ↦ w₁ z*f z]
  have bm (w : (Fin m → Fin n → ℝ) → ℝ) (bw : ∀ z, w z ∈ Icc 0 B) (z : Fin m → Fin n → ℝ) :
      w z*f z ∈ Icc 0 B := ⟨mul_nonneg (bw z).1 (bf z).1,
        (mul_le_of_le_one_right (bw z).1 (bf z).2).trans (bw z).2⟩
  have im (w : (Fin m → Fin n → ℝ) → ℝ) (mw : Measurable w) (iw : Integrable w)
      (bw : ∀ z, w z ∈ Icc 0 B) : Integrable (fun z ↦ w z*f z) :=
    iw.mono' (mw.mul mf).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      change ‖w z*f z‖ ≤ w z
      rw [Real.norm_of_nonneg (bm w bw z).1]
      exact mul_le_of_le_one_right (bw z).1 (bf z).2)
  have mW (j : Fin 4) : Measurable (W j) := by
    fin_cases j
    · exact mw₀.mul mf
    · exact mw₁
    · exact mw₀
    · exact mw₁.mul mf
  have iW (j : Fin 4) : Integrable (W j) := by
    fin_cases j
    · exact im w₀ mw₀ iw₀ bw₀
    · exact iw₁
    · exact iw₀
    · exact im w₁ mw₁ iw₁ bw₁
  have bW (j : Fin 4) (z : Fin m → Fin n → ℝ) : W j z ∈ Icc 0 B := by
    fin_cases j
    · exact bm w₀ bw₀ z
    · exact bw₁ z
    · exact bw₀ z
    · exact bm w₁ bw₁ z
  have hW (u v : Fin m → Fin n → ℝ) : W 0 u*W 1 v ≤ W 2 (u ⊓ v)*W 3 (u ⊔ v) := by
    change (w₀ u*f u)*w₁ v ≤ w₀ (u ⊓ v)*(w₁ (u ⊔ v)*f (u ⊔ v))
    rw [mul_right_comm (w₀ u),← mul_assoc]
    exact mul_le_mul (H u v) (hf le_sup_left) (bf u).1 (mul_nonneg (bw₀ _).1 (bw₁ _).1)
  have h := integral_four_functions_volume_fin (fun j ↦ W j ∘ e) B
    (fun j ↦ (mW j).comp e.measurable) (fun j ↦ hMP.integrable_comp_of_integrable (iW j))
    (fun j z ↦ bW j (e z))
    (fun u v ↦ by simpa only [Function.comp_apply,hInf,hSup] using hW (e u) (e v))
  simp only [Function.comp_apply,hMP.integral_comp' (W 0),hMP.integral_comp' (W 1),
    hMP.integral_comp' (W 2),hMP.integral_comp' (W 3)] at h
  exact h

private theorem continuous_augmentBridgeGrid_eval {n : ℕ} (x y : ℝ) (j : Fin (n+2)) :
    Continuous (fun z : Fin n → ℝ ↦ augmentBridgeGrid x y z j) := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact continuous_const
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using
        (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ y))
    · simpa only [augmentBridgeGrid_interior] using (continuous_apply k : Continuous (fun z : Fin n → ℝ ↦ z k))

/-- The exact Gaussian product density is continuous in all grid positions. -/
theorem continuous_bridgeGridProductDensity {m n : ℕ} (T : ℝ≥0) (τ : Fin n → ℝ≥0)
    (x y : Fin m → ℝ) : Continuous (bridgeGridProductDensity T τ x y) := by
  unfold bridgeGridProductDensity independentHeatDensity
  have hEval (i : Fin m) (j : Fin (n+2)) :
      Continuous (fun z : Fin m → Fin n → ℝ ↦ augmentBridgeGrid (x i) (y i) (z i) j) :=
    (continuous_augmentBridgeGrid_eval _ _ _).comp (continuous_apply i)
  apply Continuous.div_const
  refine continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
  exact (continuous_heatKernel _).comp ((hEval i j.succ).sub (hEval i j.castSucc))

/-- The normalized product density is bounded uniformly in the grid positions. -/
theorem exists_bridgeGridProductDensity_bound {m n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin m → ℝ) :
    ∃ B ≥ 0, ∀ z, bridgeGridProductDensity T τ x y z ≤ B := by
  let t := augmentBridgeGrid 0 T τ
  let c (j : Fin (n+1)) := (Real.sqrt (2*Real.pi*((t j.succ-t j.castSucc : ℝ≥0):ℝ)))⁻¹
  have hc (j : Fin (n+1)) : 0 ≤ c j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let B := (∏ j : Fin (n+1), ∏ _i : Fin m, c j) / independentHeatDensity T x y
  have hDen : 0 ≤ independentHeatDensity T x y := Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  refine ⟨B,div_nonneg (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun _ _ ↦ hc j) hDen,?_⟩
  intro z
  apply div_le_div_of_nonneg_right _ hDen
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _) (fun j _ ↦ ?_)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ heatKernel_nonneg _ _) (fun _ _ ↦ ?_)
  have ht := strictMono_augmentBridgeGrid hT τ hτ hBetween (j.castSucc_lt_succ)
  exact heatKernel_le_inv_sqrt_of_time_ge (by exact_mod_cast tsub_pos_iff_lt.mpr ht) le_rfl _

/-- Measurability of the strict decreasing grid chamber. -/
theorem measurableSet_brownianBridgeDescendingGrid (m n : ℕ) : MeasurableSet (brownianBridgeDescendingGrid m n) := by
  have h : brownianBridgeDescendingGrid m n = ⋂ j : Fin n, ⋂ a : Fin m, ⋂ b : Fin m,
      {z | a < b → z b j < z a j} := by ext z; simp only [brownianBridgeDescendingGrid,mem_iInter,mem_ofPred_eq]; rfl
  rw [h]
  refine .iInter fun j ↦ .iInter fun a ↦ .iInter fun b ↦ ?_
  by_cases hab : a < b
  · simp only [hab,true_implies]
    exact measurableSet_lt ((measurable_pi_apply j).comp (measurable_pi_apply b))
      ((measurable_pi_apply j).comp (measurable_pi_apply a))
  · simp only [hab,false_implies,ofPred_true,MeasurableSet.univ]

private theorem bridgeGrid_restrictedWeight_data {m n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin m → ℝ)
    (S : Set (Fin m → Fin n → ℝ)) (mS : MeasurableSet S) :
    let P (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
      brownianBridgePath T (x i) (y i) (p i) (τ j)
    let μ := (Measure.pi fun _ : Fin m ↦ brownianPathLaw).map P
    let ρ := μ.restrict S
    let w := S.indicator (bridgeGridProductDensity T τ x y)
    Measurable w ∧ Integrable w ∧ (∃ B ≥ 0, ∀ z, w z ∈ Icc 0 B) ∧
      (∀ f : (Fin m → Fin n → ℝ) → ℝ, (∫ z,f z ∂ρ) = ∫ z,w z*f z) := by
  intro P μ ρ w
  let w₀ := bridgeGridProductDensity T τ x y
  have hMeas₀ : Measurable w₀ := (continuous_bridgeGridProductDensity T τ x y).measurable
  have mw : Measurable w := hMeas₀.indicator mS
  have hDensity₀ : μ = volume.withDensity (fun z ↦ ENNReal.ofReal (w₀ z)) :=
    map_brownianBridgeFamily_interiorGrid_eq_withDensity hT τ hτ hBetween x y
  have hDensity : ρ = volume.withDensity (fun z ↦ ENNReal.ofReal (w z)) := by
    have he : (fun z ↦ ENNReal.ofReal (w z)) = S.indicator (fun z ↦ ENNReal.ofReal (w₀ z)) := by
      funext z
      by_cases hz : z ∈ S <;> simp [w,w₀,hz]
    rw [he,withDensity_indicator mS,← restrict_withDensity mS,← hDensity₀]
  have mP : Measurable P := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply i))
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  let _ : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (μ.restrict S))
  have hw₀ (z : Fin m → Fin n → ℝ) : 0 ≤ w₀ z := bridgeGridProductDensity_nonneg T τ x y z
  have hw (z : Fin m → Fin n → ℝ) : 0 ≤ w z := indicator_nonneg (fun z _ ↦ hw₀ z) z
  have iw : Integrable w := by
    refine ⟨mw.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hw),← Measure.restrict_univ (μ := volume),
      ← withDensity_apply _ MeasurableSet.univ,← hDensity]
    exact measure_lt_top _ _
  obtain ⟨B,hB,hBound⟩ := exists_bridgeGridProductDensity_bound hT τ hτ hBetween x y
  have bW (z : Fin m → Fin n → ℝ) : w z ∈ Icc 0 B := by
    refine ⟨hw z,?_⟩
    by_cases hz : z ∈ S
    · rw [show w z = w₀ z from indicator_of_mem hz _]
      exact hBound z
    · rw [show w z = 0 from indicator_of_notMem hz _]
      exact hB
  have hInt (a : (Fin m → Fin n → ℝ) → ℝ) : (∫ z,a z ∂ρ) = ∫ z,w z*a z := by
    rw [hDensity,integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw _),smul_eq_mul]
  exact ⟨mw,iw,⟨B,hB,bW⟩,hInt⟩

/-- Positive association on the exact Gaussian bridge grid restricted to a
measurable sublattice, with the survival mass retained as a factor. -/
theorem integral_fkg_brownianBridgeGrid_on_sublattice {m n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin m → ℝ)
    (S : Set (Fin m → Fin n → ℝ)) (mS : MeasurableSet S)
    (hInf : ∀ u ∈ S, ∀ v ∈ S, u ⊓ v ∈ S)
    (hSup : ∀ u ∈ S, ∀ v ∈ S, u ⊔ v ∈ S)
    (f g : (Fin m → Fin n → ℝ) → ℝ) (mf : Measurable f) (mg : Measurable g)
    (hf : Monotone f) (hg : Monotone g) (bf : ∀ z, f z ∈ Icc 0 1) (bg : ∀ z, g z ∈ Icc 0 1) :
    let P (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
      brownianBridgePath T (x i) (y i) (p i) (τ j)
    let μ := (Measure.pi fun _ : Fin m ↦ brownianPathLaw).map P
    let ρ := μ.restrict S
    (∫ z,f z ∂ρ)*(∫ z,g z ∂ρ) ≤ ρ.real univ*(∫ z,f z*g z ∂ρ) := by
  dsimp only
  let P (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
    brownianBridgePath T (x i) (y i) (p i) (τ j)
  let μ := (Measure.pi fun _ : Fin m ↦ brownianPathLaw).map P
  let ρ := μ.restrict S
  change (∫ z,f z ∂ρ)*(∫ z,g z ∂ρ) ≤ _
  let w := S.indicator (bridgeGridProductDensity T τ x y)
  obtain ⟨mw,iw,⟨B,_,bW⟩,hInt⟩ := bridgeGrid_restrictedWeight_data hT τ hτ hBetween x y S mS
  have hw (z : Fin m → Fin n → ℝ) : 0 ≤ w z := (bW z).1
  have hLattice (u v : Fin m → Fin n → ℝ) : w u*w v ≤ w (u ⊓ v)*w (u ⊔ v) := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simpa only [w,indicator_of_mem hu,indicator_of_mem hv,
        indicator_of_mem (hInf u hu v hv),indicator_of_mem (hSup u hu v hv)] using
        bridgeGridProductDensity_mul_le_inf_sup T τ x y u v
    · simpa only [show w v = 0 from indicator_of_notMem hv _,mul_zero] using
        mul_nonneg (hw (u ⊓ v)) (hw (u ⊔ v))
    · simpa only [show w u = 0 from indicator_of_notMem hu _,zero_mul] using
        mul_nonneg (hw (u ⊓ v)) (hw (u ⊔ v))
    · simpa only [show w u = 0 from indicator_of_notMem hu _,zero_mul] using
        mul_nonneg (hw (u ⊓ v)) (hw (u ⊔ v))
  have h := integral_fkg_volume_matrix w f g mw iw bW hLattice mf mg hf hg bf bg
  have hMass : ρ.real univ = ∫ z,w z := by
    simpa only [integral_const,smul_eq_mul,mul_one] using hInt (fun _ ↦ 1)
  rw [hInt f,hInt g,hInt (fun z ↦ f z*g z),hMass]
  exact h

private theorem integral_restrict_bridgeGrid_eq_weighted_sample {m n : ℕ} {T : ℝ≥0}
    (τ : Fin n → ℝ≥0) (x y : Fin m → ℝ) (S : Set (Fin m → Fin n → ℝ)) (mS : MeasurableSet S)
    (a : (Fin m → Fin n → ℝ) → ℝ) (ma : Measurable a) :
    let P (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
      brownianBridgePath T (x i) (y i) (p i) (τ j)
    let μ := Measure.pi fun _ : Fin m ↦ brownianPathLaw
    let W := (P ⁻¹' S).indicator (fun _ ↦ (1:ℝ))
    (∫ z in S,a z ∂μ.map P) = ∫ p,W p*a (P p) ∂μ := by
  intro P μ W
  have mP : Measurable P := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply i))
  rw [← integral_indicator mS,integral_map mP.aemeasurable (ma.indicator mS).aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun p ↦ ?_
  change S.indicator a (P p) = (P ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) p * a (P p)
  by_cases hp : P p ∈ S
  · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ P ⁻¹' S from hp),one_mul]
  · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ P ⁻¹' S from hp),zero_mul]

/-- The exact sublattice grid correlation inequality on common
independent Brownian samples before conditioning. -/
theorem integral_fkg_brownianBridgeGrid_on_sublattice_samples {m n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin m → ℝ)
    (A : Set (Fin m → Fin n → ℝ)) (mA : MeasurableSet A)
    (hInf : ∀ u ∈ A, ∀ v ∈ A, u ⊓ v ∈ A)
    (hSup : ∀ u ∈ A, ∀ v ∈ A, u ⊔ v ∈ A)
    (f g : (Fin m → Fin n → ℝ) → ℝ) (mf : Measurable f) (mg : Measurable g)
    (hf : Monotone f) (hg : Monotone g) (bf : ∀ z, f z ∈ Icc 0 1) (bg : ∀ z, g z ∈ Icc 0 1) :
    let P (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
      brownianBridgePath T (x i) (y i) (p i) (τ j)
    let μ := Measure.pi fun _ : Fin m ↦ brownianPathLaw
    let W := (P ⁻¹' A).indicator (fun _ ↦ (1:ℝ))
    (∫ p,W p*f (P p) ∂μ)*(∫ p,W p*g (P p) ∂μ) ≤
      (∫ p,W p ∂μ)*(∫ p,W p*(f (P p)*g (P p)) ∂μ) := by
  intro P μ W
  let ρ := (μ.map P).restrict A
  have h := integral_fkg_brownianBridgeGrid_on_sublattice hT τ hτ hBetween x y A mA hInf hSup f g mf mg hf hg bf bg
  change (∫ z,f z ∂ρ)*(∫ z,g z ∂ρ) ≤ ρ.real univ*(∫ z,f z*g z ∂ρ) at h
  have hMap := integral_restrict_bridgeGrid_eq_weighted_sample (T := T) τ x y A mA
  have hMass : ρ.real univ = ∫ p,W p ∂μ := by
    have h := hMap (fun _ ↦ 1) measurable_const
    simpa only [integral_const,smul_eq_mul,mul_one] using h
  rw [← hMap f mf,← hMap g mg,← hMap (fun z ↦ f z*g z) (mf.mul mg),← hMass]
  exact h

/-- The exact grid correlation inequality on the common independent
Brownian samples, before conditioning on the grid chamber. -/
theorem integral_fkg_brownianBridgeDescendingGrid_on_samples {m n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin m → ℝ)
    (f g : (Fin m → Fin n → ℝ) → ℝ) (mf : Measurable f) (mg : Measurable g)
    (hf : Monotone f) (hg : Monotone g) (bf : ∀ z, f z ∈ Icc 0 1) (bg : ∀ z, g z ∈ Icc 0 1) :
    let P (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
      brownianBridgePath T (x i) (y i) (p i) (τ j)
    let μ := Measure.pi fun _ : Fin m ↦ brownianPathLaw
    let W := (P ⁻¹' brownianBridgeDescendingGrid m n).indicator (fun _ ↦ (1:ℝ))
    (∫ p,W p*f (P p) ∂μ)*(∫ p,W p*g (P p) ∂μ) ≤
      (∫ p,W p ∂μ)*(∫ p,W p*(f (P p)*g (P p)) ∂μ) :=
  integral_fkg_brownianBridgeGrid_on_sublattice_samples hT τ hτ hBetween x y
    (brownianBridgeDescendingGrid m n) (measurableSet_brownianBridgeDescendingGrid m n)
    (fun _ hu _ hv ↦ brownianBridgeDescendingGrid_inf hu hv)
    (fun _ hu _ hv ↦ brownianBridgeDescendingGrid_sup hu hv) f g mf mg hf hg bf bg


/-- A mixed lattice inequality for two Gaussian grid densities gives an
order comparison on common independent Brownian samples restricted to a
measurable sublattice. -/
theorem integral_mixed_fkg_brownianBridgeGrid_on_sublattice_samples {m n : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (τ : Fin n → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y x' y' : Fin m → ℝ)
    (hD : ∀ u v, bridgeGridProductDensity T τ x y u*bridgeGridProductDensity T τ x' y' v ≤
      bridgeGridProductDensity T τ x y (u ⊓ v)*bridgeGridProductDensity T τ x' y' (u ⊔ v))
    (S : Set (Fin m → Fin n → ℝ)) (mS : MeasurableSet S)
    (hInf : ∀ u ∈ S, ∀ v ∈ S, u ⊓ v ∈ S) (hSup : ∀ u ∈ S, ∀ v ∈ S, u ⊔ v ∈ S)
    (f : (Fin m → Fin n → ℝ) → ℝ) (mf : Measurable f) (hf : Monotone f) (bf : ∀ z, f z ∈ Icc 0 1) :
    let P (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
      brownianBridgePath T (x i) (y i) (p i) (τ j)
    let Q (p : Fin m → C(ℝ≥0,ℝ)) (i : Fin m) (j : Fin n) :=
      brownianBridgePath T (x' i) (y' i) (p i) (τ j)
    let μ := Measure.pi fun _ : Fin m ↦ brownianPathLaw
    let W := (P ⁻¹' S).indicator (fun _ ↦ (1:ℝ))
    let V := (Q ⁻¹' S).indicator (fun _ ↦ (1:ℝ))
    (∫ p,W p*f (P p) ∂μ)*(∫ p,V p ∂μ) ≤
      (∫ p,W p ∂μ)*(∫ p,V p*f (Q p) ∂μ) := by
  intro P Q μ W V
  let w := S.indicator (bridgeGridProductDensity T τ x y)
  let v := S.indicator (bridgeGridProductDensity T τ x' y')
  obtain ⟨mw,iw,⟨B,_,bw⟩,hIw⟩ := bridgeGrid_restrictedWeight_data hT τ hτ hBetween x y S mS
  obtain ⟨mv,iv,⟨C,_,bv⟩,hIv⟩ := bridgeGrid_restrictedWeight_data hT τ hτ hBetween x' y' S mS
  have hLat (u z : Fin m → Fin n → ℝ) : w u*v z ≤ w (u ⊓ z)*v (u ⊔ z) := by
    by_cases hu : u ∈ S <;> by_cases hz : z ∈ S
    · simpa only [w,v,indicator_of_mem hu,indicator_of_mem hz,indicator_of_mem (hInf u hu z hz),
        indicator_of_mem (hSup u hu z hz)] using hD u z
    · rw [show v z = 0 from indicator_of_notMem hz _,mul_zero]
      exact mul_nonneg (bw _).1 (bv _).1
    · rw [show w u = 0 from indicator_of_notMem hu _,zero_mul]
      exact mul_nonneg (bw _).1 (bv _).1
    · rw [show w u = 0 from indicator_of_notMem hu _,zero_mul]
      exact mul_nonneg (bw _).1 (bv _).1
  have h := integral_mixed_fkg_volume_matrix w v f mw mv iw iv
    (B := max B C) (fun z ↦ ⟨(bw z).1,(bw z).2.trans (le_max_left _ _)⟩)
    (fun z ↦ ⟨(bv z).1,(bv z).2.trans (le_max_right _ _)⟩) hLat mf hf bf
  have hMap (z z' : Fin m → ℝ) := integral_restrict_bridgeGrid_eq_weighted_sample (T := T) τ z z' S mS
  have hMap₀ := hMap x y f mf
  have hMap₁ := hMap x' y' f mf
  have hMass₀ := hMap x y (fun _ ↦ (1:ℝ)) measurable_const
  have hMass₁ := hMap x' y' (fun _ ↦ (1:ℝ)) measurable_const
  dsimp only at hMap₀ hMap₁ hMass₀ hMass₁
  rw [hIw] at hMap₀ hMass₀
  rw [hIv] at hMap₁ hMass₁
  simp only [mul_one] at hMass₀ hMass₁
  rwa [hMap₀,hMap₁,hMass₀,hMass₁] at h

end HalfSpaceKPZ.Polymer

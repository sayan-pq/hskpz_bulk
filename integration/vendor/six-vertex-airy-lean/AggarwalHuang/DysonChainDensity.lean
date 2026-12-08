import AHMeasureCompat
import AggarwalHuang.DysonStationaryMarkov
import AggarwalHuang.HermiteMultiSliceDensity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The multitime Dyson OU density

Consecutive stationary transitions give a probability density relative
to the product of the chamber Lebesgue measures.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction ENNReal

noncomputable section

def chamberVolume (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.restrict (strictChamber n)

instance chamberVolume_sigmaFinite (n : ℕ) : SigmaFinite (chamberVolume n) := by
  unfold chamberVolume
  infer_instance

theorem ae_chamberVolume_strict (m n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m => chamberVolume n), ∀ i, StrictMono (x i) := by
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => chamberVolume n) i).tendsto_ae.eventually
    (ae_restrict_mem (isOpen_strictChamber n).measurableSet)

private theorem chamberHeatDensity_integrable_probability {n : ℕ} {v : ℝ}
    (hv : 0 < v) (x : closedChamber n) :
    Integrable (chamberHeatDensity v x.val) (chamberVolume n) ∧
      (∫ y, chamberHeatDensity v x.val y ∂chamberVolume n) = 1 := by
  haveI := dysonMotionMeasure_isProbability hv x
  have h := integral_dysonMotionMeasure hv x (fun _ => 1)
  simp only [integral_const,measureReal_univ_eq_one,smul_eq_mul,mul_one] at h
  have hMass : (∫⁻ y, ENNReal.ofReal (chamberHeatDensity v x.val y) ∂chamberVolume n) = 1 := by
    change _ = 1
    have hm := @withDensity_apply _ _ (chamberVolume n)
      (fun y => ENNReal.ofReal (chamberHeatDensity v x.val y)) univ MeasurableSet.univ
    rw [Measure.restrict_univ] at hm
    have he : (dysonMotionMeasure v x) univ = _ := hm
    rw [← he]
    exact measure_univ
  have hM : Measurable (fun y => ENNReal.ofReal (chamberHeatDensity v x.val y)) :=
    ENNReal.measurable_ofReal.comp (measurable_chamberHeatDensity hv x.val)
  have hInt := integrable_toReal_of_lintegral_ne_top (μ := chamberVolume n) hM.aemeasurable
    (by rw [hMass]; simp)
  refine ⟨hInt.congr ?_,h.symm⟩
  filter_upwards [ae_chamberHeatDensity_nonneg hv x.val x.property] with y hy
  exact ENNReal.toReal_ofReal hy

def dysonOUTransitionDensity {n : ℕ} (s t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  chamberHeatDensity (1-Real.exp (s-t)^2) (fun j => Real.exp (s-t)*x j) y

private theorem exp_sub_abs_lt_one {s t : ℝ} (h : s<t) : |Real.exp (s-t)| < 1 := by
  rw [Real.abs_exp,Real.exp_lt_one_iff]
  exact sub_neg.mpr h

private theorem exp_sub_variance_pos {s t : ℝ} (h : s<t) : 0 < 1-Real.exp (s-t)^2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (exp_sub_abs_lt_one h))

private theorem dysonOUTransitionDensity_integrable_probability {n : ℕ} {s t : ℝ} (h : s<t)
    {x : Fin n → ℝ} (hx : Monotone x) :
    Integrable (dysonOUTransitionDensity s t x) (chamberVolume n) ∧
      (∫ y, dysonOUTransitionDensity s t x y ∂chamberVolume n) = 1 :=
  chamberHeatDensity_integrable_probability (exp_sub_variance_pos h)
    (scaleChamberPoint _ (Real.exp_nonneg _) ⟨x,hx⟩)

def dysonOUChainDensity {m n : ℕ} (t : Fin (m+1) → ℝ) (x : Fin (m+1) → Fin n → ℝ) : ℝ :=
  chamberHeatDensity 1 (fun _ => 0) (x 0) *
    ∏ i : Fin m, dysonOUTransitionDensity (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ)

theorem dysonOUChainDensity_eq_hermite {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    {x : Fin (m+1) → Fin n → ℝ} (hx : ∀ i, StrictMono (x i)) :
    dysonOUChainDensity t x =
      (∏ i, ∏ j, heatDensity 1 (x i j)) * (multiSliceHermiteMatrix t x).det :=
  multiSliceHermite_jointDensity ht hx

theorem dysonOUChainDensity_nonneg {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    {x : Fin (m+1) → Fin n → ℝ} (hx : ∀ i, StrictMono (x i)) :
    0 ≤ dysonOUChainDensity t x := by
  unfold dysonOUChainDensity
  apply mul_nonneg
  · exact mul_nonneg (normalizedHeatKernel_pos_of_monotone (by norm_num)
      monotone_const (hx 0).monotone).le (sq_nonneg _)
  · apply Finset.prod_nonneg
    intro i _
    unfold dysonOUTransitionDensity chamberHeatDensity
    apply mul_nonneg _ (sq_nonneg _)
    apply (normalizedHeatKernel_pos_of_monotone
      (exp_sub_variance_pos (ht (Fin.castSucc_lt_succ (i := i)))) _ (hx i.succ).monotone).le
    intro a b hab
    exact mul_le_mul_of_nonneg_left ((hx i.castSucc).monotone hab) (Real.exp_nonneg _)

private theorem continuous_chamberHeatDensity {n : ℕ} {v : ℝ} (hv : 0 < v) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => chamberHeatDensity v p.1 p.2) :=
  (continuous_normalizedHeatKernel_endpoints hv).mul
    ((continuous_vandermonde_det.comp continuous_snd).pow 2)

set_option maxHeartbeats 500000 in
theorem continuous_dysonOUChainDensity {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) : Continuous (dysonOUChainDensity (n := n) t) := by
  have h0 : Continuous (fun x : Fin (m+1) → Fin n → ℝ =>
      chamberHeatDensity 1 (fun _ => 0) (x 0)) := by
    have h : Continuous (fun x : Fin (m+1) → Fin n → ℝ =>
        ((fun _ : Fin n => (0:ℝ)),x 0)) := continuous_const.prodMk (continuous_apply 0)
    have hC := (continuous_chamberHeatDensity (n := n) (v := 1) (by norm_num)).comp h
    simpa only [Function.comp_def] using hC
  have hEach (i : Fin m) : Continuous (fun x : Fin (m+1) → Fin n → ℝ =>
      dysonOUTransitionDensity (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ)) := by
    have hX : Continuous (fun x : Fin (m+1) → Fin n → ℝ => fun j =>
        Real.exp (t i.castSucc-t i.succ)*x i.castSucc j) :=
      continuous_pi fun j => continuous_const.mul
        ((continuous_apply j).comp (continuous_apply i.castSucc))
    have hV := (continuous_chamberHeatDensity (n := n)
      (exp_sub_variance_pos (ht (Fin.castSucc_lt_succ (i := i))))).comp
      (hX.prodMk (continuous_apply i.succ))
    simpa only [Function.comp_def,dysonOUTransitionDensity] using hV
  have hProd : Continuous (fun x : Fin (m+1) → Fin n → ℝ =>
      ∏ i : Fin m, dysonOUTransitionDensity (t i.castSucc) (t i.succ)
        (x i.castSucc) (x i.succ)) :=
    continuous_finsetProd Finset.univ (fun i _ => hEach i)
  unfold dysonOUChainDensity
  exact h0.mul hProd

private theorem dysonOUChainDensity_append {m n : ℕ} (t : Fin (m+2) → ℝ)
    (x : Fin (m+1) → Fin n → ℝ) (y : Fin n → ℝ) :
    dysonOUChainDensity t (Fin.snoc x y) =
      dysonOUChainDensity (fun i => t i.castSucc) x *
      dysonOUTransitionDensity (t (Fin.last m).castSucc) (t (Fin.last (m+1))) (x (Fin.last m)) y := by
  unfold dysonOUChainDensity
  rw [Fin.prod_univ_castSucc,← mul_assoc]
  have hi (i : Fin m) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  rw [show (0 : Fin (m+2)) = (0:Fin (m+1)).castSucc from rfl]
  simp only [hi,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]

private theorem finLast_product_equiv {m n : ℕ} :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => Fin n → ℝ) (Fin.last (m+1))).symm
      ((chamberVolume n).prod (Measure.pi fun _ : Fin (m+1) => chamberVolume n))
      (Measure.pi fun _ : Fin (m+2) => chamberVolume n) :=
  (measurePreserving_piFinSuccAbove (fun _ => chamberVolume n) (Fin.last (m+1))).symm

private theorem finLast_product_equiv_apply {m n : ℕ} (p : (Fin n → ℝ) × (Fin (m+1) → Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => Fin n → ℝ) (Fin.last (m+1))).symm p =
      Fin.snoc p.2 p.1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

theorem integrable_dysonOUChainDensity {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t) :
    Integrable (dysonOUChainDensity (n := n) t) (Measure.pi fun _ : Fin (m+1) => chamberVolume n) := by
  induction m with
  | zero =>
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Fin n → ℝ)
    have hMP := measurePreserving_piUnique (fun _ : Fin 1 => chamberVolume n)
    have hI : Integrable (chamberHeatDensity 1 (fun _ : Fin n => 0)) (chamberVolume n) :=
      (chamberHeatDensity_integrable_probability (by norm_num) (zeroChamberPoint n)).1
    have h := (hMP.integrable_comp_emb e.measurableEmbedding).mpr hI
    unfold dysonOUChainDensity
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    exact h
  | succ m ih =>
    let t' : Fin (m+1) → ℝ := fun i => t i.castSucc
    have ht' : StrictMono t' := ht.comp (fun _ _ h => h)
    have hT : t (Fin.last m).castSucc < t (Fin.last (m+1)) := by
      exact ht (Fin.castSucc_lt_last _)
    let μ := Measure.pi fun _ : Fin (m+1) => chamberVolume n
    let F := dysonOUChainDensity (n := n) t'
    let D := dysonOUTransitionDensity (n := n) (t (Fin.last m).castSucc) (t (Fin.last (m+1)))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => Fin n → ℝ) (Fin.last (m+1))).symm
    rw [← (finLast_product_equiv (m := m) (n := n)).integrable_comp_emb e.measurableEmbedding]
    apply (integrable_prod_iff' ((continuous_dysonOUChainDensity ht).measurable.comp
      e.measurable).aestronglyMeasurable).mpr
    have hG (p : (Fin n → ℝ) × (Fin (m+1) → Fin n → ℝ)) :
        (dysonOUChainDensity t ∘ e) p = F p.2 * D (p.2 (Fin.last m)) p.1 := by
      change dysonOUChainDensity t (e p) = _
      rw [show e p = Fin.snoc p.2 p.1 from finLast_product_equiv_apply p,dysonOUChainDensity_append]
    refine ⟨?_,?_⟩
    · filter_upwards [ae_chamberVolume_strict (m+1) n] with x hx
      simp_rw [hG]
      exact (dysonOUTransitionDensity_integrable_probability hT (hx _).monotone).1.const_mul _
    · refine (ih ht').congr ?_
      filter_upwards [ae_chamberVolume_strict (m+1) n] with x hx
      simp_rw [hG,norm_mul,integral_const_mul]
      rw [Real.norm_of_nonneg (dysonOUChainDensity_nonneg ht' hx)]
      have hI := dysonOUTransitionDensity_integrable_probability hT (hx (Fin.last m)).monotone
      have hEq : ∀ᵐ y ∂chamberVolume n, ‖D (x (Fin.last m)) y‖ = D (x (Fin.last m)) y := by
        apply (ae_chamberHeatDensity_nonneg (exp_sub_variance_pos hT)
          (fun j => Real.exp (t (Fin.last m).castSucc-t (Fin.last (m+1))) * x (Fin.last m) j)
          (fun _ _ h => mul_le_mul_of_nonneg_left ((hx _).monotone h) (Real.exp_nonneg _))).mono
        exact fun y hy => Real.norm_of_nonneg hy
      rw [integral_congr_ae hEq,hI.2,mul_one]


private theorem dysonOUTransitionTest_eq_integral_density {n : ℕ} {s t : ℝ} (h : s<t)
    (g : (Fin n → ℝ) →ᵇ ℝ) {x : Fin n → ℝ} (hx : Monotone x) :
    dysonOUTransitionTest (exp_sub_abs_lt_one h) g x =
      ∫ y, dysonOUTransitionDensity s t x y * g y ∂chamberVolume n := by
  change (∫ y, g y ∂dysonOUTransition (Real.exp (s-t)) (orderedVector x)) = _
  rw [orderedVector_eq_of_monotone _ hx]
  unfold dysonOUTransition
  rw [integral_dysonMotionMeasure (exp_sub_variance_pos h)]
  simp [dysonOUTransitionDensity,chamberVolume,scaleChamberPoint,max_eq_right (Real.exp_nonneg _)]

private theorem integrable_dysonOUChainDensity_mul_tensor {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) (f : Fin (m+1) → (Fin n → ℝ) →ᵇ ℝ) :
    Integrable (fun x => dysonOUChainDensity t x * ∏ i, f i (x i))
      (Measure.pi fun _ : Fin (m+1) => chamberVolume n) := by
  have hC : Continuous (fun x : Fin (m+1) → Fin n → ℝ => ∏ i, f i (x i)) :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  let C := ∏ i, ‖f i‖
  have hBound (x : Fin (m+1) → Fin n → ℝ) : ‖∏ i, f i (x i)‖ ≤ C := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      BoundedContinuousFunction.norm_coe_le_norm _ _)
  apply ((integrable_dysonOUChainDensity ht).norm.mul_const C).mono'
    (((continuous_dysonOUChainDensity ht).mul hC).measurable.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖dysonOUChainDensity t x * ∏ i, f i (x i)‖ ≤ ‖dysonOUChainDensity t x‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound x) (norm_nonneg _)

private theorem integral_dysonOUChainDensity_tensor_append {m n : ℕ} {t : Fin (m+2) → ℝ}
    (ht : StrictMono t) (f : Fin (m+2) → (Fin n → ℝ) →ᵇ ℝ) :
    let t' : Fin (m+1) → ℝ := fun i => t i.castSucc
    let l := Fin.last m
    let L := Fin.last (m+1)
    let hT : t l.castSucc < t L := ht (Fin.castSucc_lt_last l)
    (∫ x, dysonOUChainDensity t x * ∏ i, f i (x i)
      ∂Measure.pi fun _ : Fin (m+2) => chamberVolume n) =
      ∫ x, dysonOUChainDensity t' x * (∏ i : Fin (m+1), f i.castSucc (x i)) *
        dysonOUTransitionTest (exp_sub_abs_lt_one hT) (f L) (x l)
        ∂Measure.pi fun _ : Fin (m+1) => chamberVolume n := by
  dsimp only
  let t' : Fin (m+1) → ℝ := fun i => t i.castSucc
  let L := Fin.last (m+1)
  let l := Fin.last m
  have hT : t l.castSucc < t L := ht (Fin.castSucc_lt_last l)
  let μ := Measure.pi fun _ : Fin (m+1) => chamberVolume n
  let F := fun x : Fin (m+2) → Fin n → ℝ => dysonOUChainDensity t x * ∏ i, f i (x i)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => Fin n → ℝ) L).symm
  have hMP := finLast_product_equiv (m := m) (n := n)
  have hInt : Integrable (F ∘ e) ((chamberVolume n).prod μ) :=
    (hMP.integrable_comp_emb e.measurableEmbedding).mpr
      (integrable_dysonOUChainDensity_mul_tensor ht f)
  change (∫ x, F x ∂Measure.pi fun _ : Fin (m+2) => chamberVolume n) = _
  rw [← hMP.integral_comp']
  change (∫ p, (F ∘ e) p ∂(chamberVolume n).prod μ) = _
  rw [integral_prod_symm _ hInt]
  apply integral_congr_ae
  filter_upwards [ae_chamberVolume_strict (m+1) n] with x hx
  have hF (y : Fin n → ℝ) : F (e (y,x)) =
      (dysonOUChainDensity t' x * ∏ i : Fin (m+1), f i.castSucc (x i)) *
      (dysonOUTransitionDensity (t l.castSucc) (t L) (x l) y * f L y) := by
    unfold F
    rw [show e (y,x) = Fin.snoc x y from finLast_product_equiv_apply (y,x),
      dysonOUChainDensity_append,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    ring
  simp only [Function.comp_def]
  simp_rw [hF,integral_const_mul]
  rw [dysonOUTransitionTest_eq_integral_density hT _ (hx l).monotone]

private theorem tensor_update_last {m n : ℕ}
    (f : Fin (m+1) → (Fin n → ℝ) →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ)
    (x : Fin (m+1) → Fin n → ℝ) :
    (∏ i, Function.update f (Fin.last m) (f (Fin.last m)*g) i (x i)) =
      (∏ i, f i (x i))*g (x (Fin.last m)) := by
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  have hne (i : Fin m) : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
  simp only [Function.update_of_ne (hne _),Function.update_self,
    BoundedContinuousFunction.mul_apply,mul_assoc]

/-- The actual normalized pinned Hermitian bridge has the full
stationary Dyson OU density at every strictly increasing finite time list. -/
theorem integral_hermitianBridge_stationary_tensors_eq_chain {m n : ℕ}
    {t : Fin (m+1) → ℝ} (ht : StrictMono t) (f : Fin (m+1) → (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p, ∏ i, f i (observeStationaryDysonBridge (bridgeUnitTimeOfStationary (t i)) p)
      ∂hermitianBridgeFamilyMeasure n) =
      ∫ x, dysonOUChainDensity t x * ∏ i, f i (x i)
        ∂Measure.pi fun _ : Fin (m+1) => chamberVolume n := by
  induction m with
  | zero =>
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Fin n → ℝ)
    have hMP := measurePreserving_piUnique (fun _ : Fin 1 => chamberVolume n)
    rw [← hMP.symm.integral_comp']
    simp only [Fin.prod_univ_castSucc,dysonOUChainDensity,Finset.univ_eq_empty,
      Finset.prod_empty,one_mul,mul_one,Fin.last_zero]
    have h := integral_hermitianBridge_stationary_snapshot
      (bridgeUnitTimeOfStationary_interior (t 0)) (f 0)
    refine h.trans ?_
    rw [integral_dysonMotionMeasure (by norm_num : 0 < (1:ℝ))]
    rfl
  | succ m ih =>
    let l := Fin.last m
    let L := Fin.last (m+1)
    let t' : Fin (m+1) → ℝ := fun i => t i.castSucc
    have ht' : StrictMono t' := ht.comp (fun _ _ h => h)
    let u : Fin (m+1) → UnitTime := fun i => bridgeUnitTimeOfStationary (t' i)
    let s := u l
    let r := bridgeUnitTimeOfStationary (t L)
    have hs := bridgeUnitTimeOfStationary_interior (t' l)
    have hr := bridgeUnitTimeOfStationary_interior (t L)
    have hGap : t' l < t L := ht (Fin.castSucc_lt_last l)
    have hsr : s < r := strictMono_bridgeUnitTimeOfStationary hGap
    have hu (i : Fin (m+1)) : u i ≤ s :=
      strictMono_bridgeUnitTimeOfStationary.monotone (ht'.monotone (Fin.le_last _))
    have hρ : bridgeStationaryCorrelation s r = Real.exp (t' l-t L) := by
      rw [bridgeStationaryCorrelation_eq_exp hs hr]
      simp only [bridgeStationaryTime_bridgeUnitTimeOfStationary]
      congr 1
      ring
    let g := dysonOUTransitionTest (exp_sub_abs_lt_one hGap) (f L)
    let f' := fun i : Fin (m+1) => f i.castSucc
    let F := Function.update f' l (f' l*g)
    have hTrans := integral_stationaryDysonBridge_extend_tensor hsr hs hr u hu f' (f L)
    have hTest : dysonOUTransitionTest (bridgeStationaryCorrelation_abs_lt_one hsr hs hr) (f L) =
        g := by
      unfold g
      congr 1
    rw [hTest] at hTrans
    have hL :
        (∫ p, (∏ i, f' i (observeStationaryDysonBridge (u i) p)) *
          g (observeStationaryDysonBridge s p) ∂hermitianBridgeFamilyMeasure n) =
        ∫ p, ∏ i, F i (observeStationaryDysonBridge (u i) p)
          ∂hermitianBridgeFamilyMeasure n := by
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      exact (tensor_update_last f' g (fun i => observeStationaryDysonBridge (u i) p)).symm
    have hR := integral_dysonOUChainDensity_tensor_append ht f
    have hP (p : BridgeFamily n) :
        (∏ i, f i (observeStationaryDysonBridge (bridgeUnitTimeOfStationary (t i)) p)) =
        (∏ i, f' i (observeStationaryDysonBridge (u i) p)) *
          f L (observeStationaryDysonBridge r p) := Fin.prod_univ_castSucc _
    simp_rw [hP]
    refine hTrans.trans (hL.trans ((ih ht' F).trans ?_))
    rw [hR]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [show (∏ i, F i (x i)) = (∏ i, f' i (x i)) * g (x l) from tensor_update_last f' g x]
    exact (mul_assoc _ _ _).symm

end

end AggarwalHuang

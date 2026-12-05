module

public import HalfSpaceKPZ.Polymer.BrownianBridgeGridAssociation
public import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeNoBoundary
public import HalfSpaceKPZ.Probability.BrownianBridgeWindowDeviations
import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeEndpointContinuity
import HalfSpaceKPZ.Probability.BrownianBridgeGrid
import HalfSpaceKPZ.Probability.BrownianBridgeAssociation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Two lower-barrier events under strict Brownian bridge order -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def interiorBridgeGrid (T : ℝ≥0) (n : ℕ) (i : Fin (n+1)) : ℝ≥0 :=
  bridgeLeftGrid T (n+1) i.succ

private theorem strictMono_interiorBridgeGrid {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    StrictMono (interiorBridgeGrid T n) := by
  intro i j hij
  unfold interiorBridgeGrid bridgeLeftGrid
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr
    (mul_lt_mul_of_pos_left (by exact_mod_cast Fin.strictMono_succ hij) hT)

private theorem interiorBridgeGrid_mem {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (i : Fin (n+1)) :
    interiorBridgeGrid T n i ∈ Ioo 0 T :=
  ⟨by
    have hi : (0 : ℝ≥0) < (i.succ.val : ℝ≥0) := by exact_mod_cast Fin.succ_pos i
    unfold interiorBridgeGrid bridgeLeftGrid
    exact div_pos (mul_pos hT hi) (by positivity),bridgeLeftGrid_lt hT (n+1) i.succ⟩

private theorem exists_tendsto_interiorBridgeGrid {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioo 0 T) :
    ∃ J : ∀ n, Fin (n+1), Tendsto (fun n ↦ interiorBridgeGrid T n (J n)) atTop (𝓝 s) := by
  let i (n : ℕ) := bridgeLeftGridIndex T (n+1) s
  let J (n : ℕ) : Fin (n+1) := ⟨(i n).val-1,by have := (i n).isLt; omega⟩
  have h : Tendsto (fun n ↦ bridgeLeftGrid T (n+1) (i n)) atTop (𝓝 s) :=
    (tendsto_bridgeLeftGrid_round hT hs.2.le).comp (tendsto_add_atTop_nat 1)
  refine ⟨J,h.congr' ?_⟩
  filter_upwards [h.eventually_const_lt hs.1] with n hn
  have hNonzero : i n ≠ 0 := by
    intro he
    rw [he,bridgeLeftGrid_zero] at hn
    exact (lt_irrefl _ hn)
  have he : (J n).succ = i n := Fin.ext (by
    change (i n).val-1+1 = (i n).val
    have hVal : (i n).val ≠ 0 := fun h ↦ hNonzero (Fin.ext h)
    omega)
  change bridgeLeftGrid T (n+1) (i n) = bridgeLeftGrid T (n+1) (J n).succ
  rw [he]

private theorem exists_tendsto_interiorBridgeGrid_of_le {T s : ℝ≥0} (hT : 0 < T) (hs : s ≤ T) :
    ∃ J : ∀ n, Fin (n+1), Tendsto (fun n ↦ interiorBridgeGrid T n (J n)) atTop (𝓝 s) := by
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ ↦ (T:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  rcases eq_or_lt_of_le (show 0 ≤ s from zero_le) with hs₀ | hs₀
  · subst s
    refine ⟨fun _ ↦ 0,?_⟩
    rw [← NNReal.tendsto_coe]
    have hEq (n : ℕ) : (interiorBridgeGrid T n 0:ℝ) = (T:ℝ)/((n:ℝ)+2) := by
      simp only [interiorBridgeGrid,bridgeLeftGrid,Fin.val_succ,Fin.val_zero,zero_add,NNReal.coe_one,
        NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,Nat.cast_add,Nat.cast_one,mul_one]
      ring
    simp_rw [hEq]
    simpa using hL
  rcases eq_or_lt_of_le hs with hs₁ | hs₁
  · subst s
    refine ⟨Fin.last,?_⟩
    rw [← NNReal.tendsto_coe]
    have hEq (n : ℕ) : (interiorBridgeGrid T n (Fin.last n):ℝ) = (T:ℝ)-(T:ℝ)/((n:ℝ)+2) := by
      simp only [interiorBridgeGrid,bridgeLeftGrid,Fin.val_succ,Fin.val_last,NNReal.coe_div,
        NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    simp_rw [hEq]
    simpa using (tendsto_const_nhds (x := (T:ℝ))).sub hL
  · exact exists_tendsto_interiorBridgeGrid hT ⟨hs₀,hs₁⟩

private theorem exists_neg_interior {T : ℝ≥0} (hT : 0 < T) {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {t : ℝ≥0} (ht : t ≤ T) (h : f t < 0) : ∃ s ∈ Ioo 0 T, f s < 0 := by
  have hClosure : t ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
    exact ⟨zero_le,ht⟩
  obtain ⟨s,hs,hs'⟩ := (mem_closure_iff.mp hClosure) {u | f u < 0}
    (isOpen_lt hf continuous_const) h
  exact ⟨s,hs',hs⟩

private theorem eventually_exists_neg_interiorBridgeGrid {T : ℝ≥0} (hT : 0 < T)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {t : ℝ≥0} (ht : t ≤ T) (h : f t < 0) :
    ∀ᶠ n : ℕ in atTop, ∃ j, f (interiorBridgeGrid T n j) < 0 := by
  obtain ⟨s,hs,hs0⟩ := exists_neg_interior hT hf ht h
  obtain ⟨J,hJ⟩ := exists_tendsto_interiorBridgeGrid hT hs
  filter_upwards [((hf.continuousAt.tendsto).comp hJ).eventually_lt_const hs0] with n hn
  exact ⟨J n,hn⟩

/-- A selected curve lies weakly above a continuous barrier throughout the interval. -/
@[expose] def brownianBridgeFamilyAbove {m : ℕ} (T : ℝ≥0) (i : Fin m) (a : C(ℝ≥0,ℝ)) :
    Set (BrownianBridgeFamily m) := {z | ∀ t ≤ T, a t ≤ z i t}

theorem measurableSet_brownianBridgeFamilyAbove {m : ℕ} (T : ℝ≥0) (i : Fin m) (a : C(ℝ≥0,ℝ)) :
    MeasurableSet (brownianBridgeFamilyAbove T i a) := by
  apply IsClosed.measurableSet
  rw [show brownianBridgeFamilyAbove T i a = ⋂ t : Iic T, {z | a t ≤ z i t} by ext z; simp [brownianBridgeFamilyAbove]]
  exact isClosed_iInter fun t ↦ isClosed_le continuous_const
    ((continuous_apply i).eval continuous_const)

private def gridAbove {m n : ℕ} (T : ℝ≥0) (σ : ℝ) (i : Fin m) (a : C(ℝ≥0,ℝ)) :
    Set (Fin m → Fin (n+1) → ℝ) := {z | ∀ j, a (interiorBridgeGrid T n j) ≤ σ*z i j}

private theorem measurableSet_gridAbove {m n : ℕ} (T : ℝ≥0) (σ : ℝ) (i : Fin m) (a : C(ℝ≥0,ℝ)) :
    MeasurableSet (gridAbove (n := n) T σ i a) := by
  rw [show gridAbove (n := n) T σ i a = ⋂ j : Fin (n+1),
    {z | a (interiorBridgeGrid T n j) ≤ σ*z i j} by ext z; simp [gridAbove]]
  refine .iInter fun j ↦ ?_
  have h : Measurable (fun z : Fin m → Fin (n+1) → ℝ ↦ z i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact measurableSet_le measurable_const (h.const_mul σ)

private theorem indicator_unit {X : Type*} (A : Set X) (x : X) :
    A.indicator (fun _ ↦ (1:ℝ)) x ∈ Icc 0 1 := by
  by_cases h : x ∈ A <;> simp [h]

private theorem mul_mem_unit {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : x*y ∈ Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1,by simpa using mul_le_mul hx.2 hy.2 hy.1 zero_le_one⟩

private theorem monotone_indicator_gridAbove {m n : ℕ} (T : ℝ≥0) {σ : ℝ} (hσ : 0 ≤ σ)
    (i : Fin m) (a : C(ℝ≥0,ℝ)) : Monotone ((gridAbove (n := n) T σ i a).indicator (fun _ ↦ (1:ℝ))) := by
  intro z w hzw
  by_cases hz : z ∈ gridAbove T σ i a
  · have hw : w ∈ gridAbove T σ i a := fun j ↦ (hz j).trans (mul_le_mul_of_nonneg_left (hzw i j) hσ)
    simp [hz,hw]
  · rw [indicator_of_notMem hz]
    exact (indicator_unit _ _).1

private theorem eventually_gridAbove_iff {m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (σ : ℝ) (i : Fin m) (a : C(ℝ≥0,ℝ)) (G : BrownianBridgeFamily m) :
    ∀ᶠ n : ℕ in atTop,
      (fun i j ↦ G i (interiorBridgeGrid T n j)) ∈ gridAbove T σ i a ↔
        (fun i ↦ σ • G i) ∈ brownianBridgeFamilyAbove T i a := by
  by_cases hG : (fun i ↦ σ • G i) ∈ brownianBridgeFamilyAbove T i a
  · exact Eventually.of_forall fun n ↦ ⟨fun _ ↦ hG,fun _ j ↦ hG _ (interiorBridgeGrid_mem hT n j).2.le⟩
  · have hBad : ∃ t ≤ T, σ*G i t < a t := by
      by_contra! h
      exact hG (fun t ht ↦ h t ht)
    obtain ⟨t,ht,h⟩ := hBad
    have cD : Continuous (fun t ↦ σ*G i t-a t) := ((G i).continuous.const_mul σ).sub a.continuous
    filter_upwards [eventually_exists_neg_interiorBridgeGrid hT cD ht (sub_neg.mpr h)] with n hn
    obtain ⟨j,hj⟩ := hn
    exact ⟨fun h ↦ False.elim (not_le_of_gt (sub_neg.mp hj) (h j)),fun h ↦ (hG h).elim⟩

private theorem eventually_gridOrdered_iff {m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (G : BrownianBridgeFamily m)
    (hReg : (∀ i j : Fin m, i < j → ∀ t ≤ T, G j t ≤ G i t) →
      ∀ i j : Fin m, i < j → ∀ t ≤ T, G j t < G i t) :
    ∀ᶠ n : ℕ in atTop,
      (fun i j ↦ G i (interiorBridgeGrid T n j)) ∈ brownianBridgeDescendingGrid m (n+1) ↔
        (∀ i j : Fin m, i < j → ∀ t ≤ T, G j t < G i t) := by
  by_cases hG : ∀ i j : Fin m, i < j → ∀ t ≤ T, G j t < G i t
  · exact Eventually.of_forall fun n ↦ ⟨fun _ ↦ hG,fun _ j i k hik ↦ hG i k hik _ (interiorBridgeGrid_mem hT n j).2.le⟩
  · have hBad : ∃ i j : Fin m, i < j ∧ ∃ t ≤ T, G i t < G j t := by
      by_contra! h
      exact hG (hReg h)
    obtain ⟨i,j,hij,t,ht,h⟩ := hBad
    have cD : Continuous (fun t ↦ G i t-G j t) := (G i).continuous.sub (G j).continuous
    filter_upwards [eventually_exists_neg_interiorBridgeGrid hT cD ht (sub_neg.mpr h)] with n hn
    obtain ⟨j₀,hj⟩ := hn
    exact ⟨fun h ↦ False.elim (lt_asymm (sub_neg.mp hj) (h j₀ hij)),fun h ↦ (hG h).elim⟩

private theorem tendsto_integral_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (mf : ∀ n, Measurable (f n)) (bf : ∀ n x, f n x ∈ Icc 0 1)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x,f n x ∂μ) atTop (𝓝 (∫ x,g x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ (mf n).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ (Real.norm_of_nonneg (bf n x).1).trans_le (bf n x).2) h

private theorem unitIndicator_congr {X Y : Type*} {s : Set X} {t : Set Y} {x : X} {y : Y}
    (h : x ∈ s ↔ y ∈ t) : s.indicator (fun _ ↦ (1:ℝ)) x = t.indicator (fun _ ↦ (1:ℝ)) y := by
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx,indicator_of_mem (h.mp hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (fun hy ↦ hx (h.mpr hy))]

private theorem ae_eventually_brownianMutualOrder_grid_iff {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters m 0 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1) :
    let G (w : BrownianBridgeFamily m) (i : Fin m) :=
      brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (w i)
    let V (n : ℕ) (w : BrownianBridgeFamily m) (i : Fin m) (j : Fin (n+1)) :=
      G w i (interiorBridgeGrid T n j)
    let F (w : BrownianBridgeFamily m) (i : Fin m) := σ • G w i
    ∀ᵐ w ∂(Measure.pi fun _ : Fin m ↦ brownianPathLaw), ∀ᶠ n : ℕ in atTop,
      V n w ∈ brownianBridgeDescendingGrid m (n+1) ↔
        F w ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2 := by
  intro G V F
  let μ := Measure.pi (fun _ : Fin m ↦ brownianPathLaw)
  let O := brownianBridgeBandEvent (n := m) T p.2.2.1 p.2.2.2
  have hPair (r s : Fin m) : ∀ᵐ w ∂μ,
      r < s → (∀ t ≤ T, G w s t ≤ G w r t) → ∀ t ≤ T, G w s t < G w r t := by
    by_cases hrs : r < s
    · have h := ae_brownianBridgeFamily_strict_iff_weak hT (fun r ↦ p.1 r/σ) (fun r ↦ p.2.1 r/σ)
        (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ r)
        (fun _ ↦ div_lt_div_of_pos_right (hx hrs) hσ) (fun _ ↦ div_lt_div_of_pos_right (hy hrs) hσ)
      exact h.mono fun w hw _ ↦ (hw 0).mpr
    · exact ae_of_all _ fun _ h ↦ (hrs h).elim
  filter_upwards [ae_all_iff.mpr fun r ↦ ae_all_iff.mpr (hPair r)] with w hw
  have hReg (h : ∀ r s : Fin m, r < s → ∀ t ≤ T, G w s t ≤ G w r t) :
      ∀ r s : Fin m, r < s → ∀ t ≤ T, G w s t < G w r t := fun r s hrs ↦ hw r s hrs (h r s hrs)
  refine (eventually_gridOrdered_iff hT (G w) hReg).mono fun n hn ↦ ?_
  change V n w ∈ brownianBridgeDescendingGrid m (n+1) ↔ F w ∈ O
  refine hn.trans ⟨?_,?_⟩
  · intro h
    exact ⟨fun r s hrs t ht ↦ mul_lt_mul_of_pos_left (h r s hrs t ht) hσ,
      fun _ e ↦ e.elim0,fun _ e ↦ e.elim0⟩
  · exact fun h r s hrs t ht ↦ (mul_lt_mul_iff_of_pos_left hσ).mp (h.1 r s hrs t ht)

/-- Under strict mutual bridge order, avoidance of two continuous lower
barriers on chosen curves is positively correlated. -/
theorem measure_brownianBridgeFamilyAbove_inter_ge_of_ordered {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters m 0 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1)
    (i j : Fin m) (a b : C(ℝ≥0,ℝ)) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    let O := brownianBridgeBandEvent (n := m) T p.2.2.1 p.2.2.2
    let A := brownianBridgeFamilyAbove T i a
    let B := brownianBridgeFamilyAbove T j b
    ν (O ∩ A)*ν (O ∩ B) ≤ ν O*ν (O ∩ (A ∩ B)) := by
  intro ν O A B
  let Ω := BrownianBridgeFamily m
  let μ := Measure.pi (fun _ : Fin m ↦ brownianPathLaw)
  let G (w : Ω) (i : Fin m) := brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (w i)
  let F (w : Ω) (i : Fin m) := σ • G w i
  let V (n : ℕ) (w : Ω) (i : Fin m) (j : Fin (n+1)) := G w i (interiorBridgeGrid T n j)
  let U (r : Fin m) (c : C(ℝ≥0,ℝ)) (n : ℕ) := (gridAbove (n := n) T σ r c).indicator (fun _ ↦ (1:ℝ))
  let W (n : ℕ) (w : Ω) := ((V n) ⁻¹' brownianBridgeDescendingGrid m (n+1)).indicator (fun _ ↦ (1:ℝ)) w
  let U₀ (r : Fin m) (c : C(ℝ≥0,ℝ)) (w : Ω) :=
    (F ⁻¹' brownianBridgeFamilyAbove T r c).indicator (fun _ ↦ (1:ℝ)) w
  let W₀ (w : Ω) := (F ⁻¹' O).indicator (fun _ ↦ (1:ℝ)) w
  have mF : Measurable F := ((continuous_continuousBridgeFamilyReferenceMap σ hT).comp
    (continuous_const.prodMk continuous_id) (f := fun w : Ω ↦ (p,w))).measurable
  have mV (n : ℕ) : Measurable (V n) := Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply r))
  have mU (r : Fin m) (c) (n : ℕ) : Measurable (U r c n) :=
    measurable_const.indicator (measurableSet_gridAbove T σ r c)
  have mW (n : ℕ) : Measurable (W n) :=
    measurable_const.indicator (mV n (measurableSet_brownianBridgeDescendingGrid m (n+1)))
  have hW : ∀ᵐ w ∂μ, (fun n ↦ W n w) =ᶠ[atTop] fun _ ↦ W₀ w :=
    (ae_eventually_brownianMutualOrder_grid_iff hσ hT p hx hy).mono fun _ h ↦
      h.mono fun _ hn ↦ unitIndicator_congr hn
  have hU (r : Fin m) (c) (w : Ω) :
      (fun n ↦ U r c n (V n w)) =ᶠ[atTop] fun _ ↦ U₀ r c w := by
    exact (eventually_gridAbove_iff hT σ r c (G w)).mono fun n hn ↦ unitIndicator_congr hn
  have bW (n : ℕ) (w : Ω) : W n w ∈ Icc 0 1 := indicator_unit _ _
  have bU (r : Fin m) (c) (n : ℕ) (v : Fin m → Fin (n+1) → ℝ) : U r c n v ∈ Icc 0 1 := indicator_unit _ _
  have hGrid (n : ℕ) := integral_fkg_brownianBridgeDescendingGrid_on_samples hT
    (interiorBridgeGrid T n) (strictMono_interiorBridgeGrid hT n) (interiorBridgeGrid_mem hT n)
    (fun i ↦ p.1 i/σ) (fun i ↦ p.2.1 i/σ) (U i a n) (U j b n) (mU i a n) (mU j b n)
    (monotone_indicator_gridAbove T hσ.le i a) (monotone_indicator_gridAbove T hσ.le j b)
    (bU i a n) (bU j b n)
  have lW := tendsto_integral_unit (μ := μ) mW bW (hW.mono fun _ h ↦ tendsto_const_nhds.congr' h.symm)
  have lMix (r : Fin m) (c) := tendsto_integral_unit (μ := μ)
    (fun n ↦ (mW n).mul ((mU r c n).comp (mV n)))
    (fun n w ↦ mul_mem_unit (bW n w) (bU r c n (V n w)))
    (hW.mono fun w hw ↦ tendsto_const_nhds.congr' <| ((hw.mul (hU r c w))).symm)
  have lProd : Tendsto (fun n ↦ ∫ w,W n w*(U i a n (V n w)*U j b n (V n w)) ∂μ) atTop
      (𝓝 (∫ w,W₀ w*(U₀ i a w*U₀ j b w) ∂μ)) := by
    refine tendsto_integral_unit
      (fun n ↦ (mW n).mul (((mU i a n).comp (mV n)).mul ((mU j b n).comp (mV n))))
      (fun n w ↦ mul_mem_unit (bW n w) (mul_mem_unit (bU i a n (V n w)) (bU j b n (V n w)))) ?_
    filter_upwards [hW] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw,hU i a w,hU j b w] with n h₀ h₁ h₂
    rw [h₀,h₁,h₂]
  have hLimit := le_of_tendsto_of_tendsto' ((lMix i a).mul (lMix j b)) (lW.mul lProd) hGrid
  have hν : ν = μ.map F := brownianBridgeFamilyReferenceKernel_apply σ hT p
  have mO : MeasurableSet O := measurableSet_brownianBridgeBandEvent T _ _
  have mA : MeasurableSet A := measurableSet_brownianBridgeFamilyAbove T i a
  have mB : MeasurableSet B := measurableSet_brownianBridgeFamilyAbove T j b
  have hMass (S : Set Ω) (mS : MeasurableSet S) :
      (∫ w,(F ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) w ∂μ) = ν.real S := by
    rw [hν,measureReal_def,Measure.map_apply mF mS,
      show (fun _ : Ω ↦ (1:ℝ)) = 1 from rfl,integral_indicator_one (mF mS)]
    rfl
  have hInter (S₁ S₂ : Set Ω) (w : Ω) :
      (F ⁻¹' S₁).indicator (fun _ ↦ (1:ℝ)) w * (F ⁻¹' S₂).indicator (fun _ ↦ (1:ℝ)) w =
        (F ⁻¹' (S₁∩S₂)).indicator (fun _ ↦ (1:ℝ)) w := by
    by_cases h₁ : w ∈ F ⁻¹' S₁ <;> by_cases h₂ : w ∈ F ⁻¹' S₂ <;>
      simp only [preimage_inter,indicator_of_mem,indicator_of_notMem,h₁,h₂,mem_inter_iff,
        true_and,false_and,and_false,not_false_eq_true,one_mul,zero_mul,mul_zero]
  have hLimit' : ν.real (O ∩ A)*ν.real (O ∩ B) ≤ ν.real O*ν.real (O ∩ (A ∩ B)) := by
    change (∫ w,W₀ w*U₀ i a w ∂μ)*(∫ w,W₀ w*U₀ j b w ∂μ) ≤
      (∫ w,W₀ w ∂μ)*(∫ w,W₀ w*(U₀ i a w*U₀ j b w) ∂μ) at hLimit
    unfold W₀ U₀ at hLimit
    simp only [hInter] at hLimit
    change (∫ w,(F ⁻¹' (O∩A)).indicator (fun _ ↦ (1:ℝ)) w ∂μ)*
      (∫ w,(F ⁻¹' (O∩B)).indicator (fun _ ↦ (1:ℝ)) w ∂μ) ≤
      (∫ w,(F ⁻¹' O).indicator (fun _ ↦ (1:ℝ)) w ∂μ)*
        (∫ w,(F ⁻¹' (O∩(A∩B))).indicator (fun _ ↦ (1:ℝ)) w ∂μ) at hLimit
    rwa [hMass (O∩A) (mO.inter mA),hMass (O∩B) (mO.inter mB),hMass O mO,
      hMass (O∩(A∩B)) (mO.inter (mA.inter mB))] at hLimit
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  simpa only [ENNReal.toReal_mul,← measureReal_def] using hLimit'

private theorem cond_compl_le_of_inter_cov {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {O A B : Set Ω} (mO : MeasurableSet O)
    (mA : MeasurableSet A) (mB : MeasurableSet B)
    (h : ν (O∩A)*ν (O∩B) ≤ ν O*ν (O∩(A∩B))) :
    ν[Bᶜ | O∩A] ≤ ν[Bᶜ | O] := by
  rw [cond_apply (mO.inter mA),cond_apply mO]
  by_cases hA : ν (O∩A) = 0
  · rw [measure_mono_null inter_subset_left hA,mul_zero]
    exact zero_le
  have hO : ν O ≠ 0 := fun hO ↦ hA (measure_mono_null inter_subset_left hO)
  have hSplit (S : Set Ω) : ν (S∩B)+ν (S∩Bᶜ) = ν S := by
    simpa only [Set.sdiff_eq] using measure_inter_add_sdiff (μ := ν) S mB
  have hTop : ν O*ν ((O∩A)∩B) ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hCross : ν O*ν ((O∩A)∩Bᶜ) ≤ ν (O∩A)*ν (O∩Bᶜ) := by
    apply ENNReal.le_of_add_le_add_right hTop
    calc
      _ = ν O*ν (O∩A) := by rw [← mul_add,add_comm,hSplit]
      _ = ν (O∩A)*ν O := mul_comm _ _
      _ = ν (O∩A)*ν (O∩Bᶜ)+ν (O∩A)*ν (O∩B) := by rw [← mul_add,add_comm,hSplit]
      _ ≤ ν (O∩A)*ν (O∩Bᶜ)+ν O*ν ((O∩A)∩B) := by
        rw [inter_assoc]
        exact add_le_add le_rfl h
  have ho := ENNReal.inv_mul_cancel hO (measure_ne_top _ _)
  have ha := ENNReal.inv_mul_cancel hA (measure_ne_top _ _)
  calc
    _ = ((ν (O∩A))⁻¹*(ν O)⁻¹)*(ν O*ν ((O∩A)∩Bᶜ)) := by rw [mul_assoc,← mul_assoc (ν O)⁻¹,ho,one_mul]
    _ ≤ ((ν (O∩A))⁻¹*(ν O)⁻¹)*(ν (O∩A)*ν (O∩Bᶜ)) := mul_le_mul_right hCross _
    _ = _ := by rw [mul_comm (ν (O∩A))⁻¹,mul_assoc,← mul_assoc (ν (O∩A))⁻¹,ha,one_mul]

/-- Conditional on mutual bridge order, imposing an extra lower barrier
can only decrease the probability that a chosen curve dips below a second barrier. -/
theorem cond_brownianBridgeFamilyBelow_le_of_ordered {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters m 0 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1) (i j : Fin m) (a b : C(ℝ≥0,ℝ)) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    let O := brownianBridgeBandEvent (n := m) T p.2.2.1 p.2.2.2
    let A := brownianBridgeFamilyAbove T i a
    let D := (brownianBridgeFamilyAbove T j b)ᶜ
    ν[D | O∩A] ≤ ν[D | O] := by
  intro ν O A D
  exact cond_compl_le_of_inter_cov (measurableSet_brownianBridgeBandEvent T _ _)
    (measurableSet_brownianBridgeFamilyAbove T i a) (measurableSet_brownianBridgeFamilyAbove T j b)
    (measure_brownianBridgeFamilyAbove_inter_ge_of_ordered hσ hT p hx hy i j a b)

/-- With strict endpoint data, hard avoidance of the lower wall is
equivalent almost surely to mutual order and weak clearance of the
wall by the lowest bridge. -/
theorem ae_brownianBridgeBandEvent_eq_mutualOrder_inter_bottomAbove (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters (m+1) 1 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1)
    (h₀ : p.2.2.1 0 0 < p.1 (Fin.last m)) (h₁ : p.2.2.1 0 T < p.2.1 (Fin.last m)) :
    brownianBridgeBandEvent T p.2.2.1 p.2.2.2 =ᵐ[brownianBridgeFamilyReferenceKernel σ hT p]
      brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0) ∩
        brownianBridgeFamilyAbove T (Fin.last m) (p.2.2.1 0) := by
  have hReg := ae_brownianBridgeFamilyReference_weak_imp_strict_of_wall hσ hT p hx hy
    (fun i j ↦ ?_) (fun _ j ↦ j.elim0)
  · filter_upwards [hReg] with f hf
    refine ⟨fun he ↦ ⟨⟨he.1,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩,
      fun t ht ↦ (he.2.1 (Fin.last m) 0 t ht).le⟩,?_⟩
    intro he
    apply hf
    refine ⟨fun i j hij t ht ↦ (he.1.1 i j hij t ht).le,?_,fun _ j ↦ j.elim0⟩
    intro i j t ht
    have hj : j = 0 := Subsingleton.elim _ _
    have hi : f (Fin.last m) t ≤ f i t := by
      rcases lt_or_eq_of_le (Fin.le_last i) with hi | hi
      · exact (he.1.1 i (Fin.last m) hi t ht).le
      · rw [hi]
    simpa only [hj] using (he.2 t ht).trans hi
  · have hj : j = 0 := Subsingleton.elim _ _
    have hx' : p.1 (Fin.last m) ≤ p.1 i := hx.antitone (Fin.le_last i)
    have hy' : p.2.1 (Fin.last m) ≤ p.2.1 i := hy.antitone (Fin.le_last i)
    rw [hj]
    exact (ae_scaledBrownianBridge_strictLower_iff_weak hσ hT (p.2.2.1 0) (h₀.trans_le hx') (h₁.trans_le hy')).mono
      (fun _ hw ↦ hw.mp)

/-- The lowest-curve dip probe under a strict external lower wall is
bounded by the same probe under the mutually avoiding reference bridges. -/
theorem cond_brownianBridgeLowestDip_le_of_lower_wall {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters (m+1) 1 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1)
    (h₀ : p.2.2.1 0 0 < p.1 (Fin.last m)) (h₁ : p.2.2.1 0 T < p.2.1 (Fin.last m)) (r : ℝ) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    let O := brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0)
    let E := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
    let D : Set (BrownianBridgeFamily (m+1)) := {f | ∃ t ≤ T, f (Fin.last m) t < r}
    ν[D | E] ≤ ν[D | O] := by
  intro ν O E D
  let p₀ : BrownianBridgeBandParameters (m+1) 0 0 := (p.1,p.2.1,Fin.elim0,Fin.elim0)
  let A := brownianBridgeFamilyAbove T (Fin.last m) (p.2.2.1 0)
  let B := brownianBridgeFamilyAbove T (Fin.last m) (ContinuousMap.const ℝ≥0 r)
  have hD : D = Bᶜ := by
    ext f
    simp [D,B,brownianBridgeFamilyAbove,not_forall,not_le]
  have hν : ν = brownianBridgeFamilyReferenceKernel σ hT p₀ := by
    show brownianBridgeFamilyReferenceKernel σ hT p = _
    rw [brownianBridgeFamilyReferenceKernel_apply,brownianBridgeFamilyReferenceKernel_apply]
  have hAE : E =ᵐ[ν] O ∩ A :=
    ae_brownianBridgeBandEvent_eq_mutualOrder_inter_bottomAbove m hσ hT p hx hy h₀ h₁
  have hCond : ν[|E] = ν[|O∩A] := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hAE,Measure.restrict_congr_set hAE]
  rw [hCond,hD,hν]
  exact cond_brownianBridgeFamilyBelow_le_of_ordered hσ hT p₀ hx hy _ _ _ _

/-- A free bridge that dips below a fixed threshold is no more likely to
rise above another threshold than the original free bridge. -/
theorem cond_brownianBridgeRise_dip_le {σ : ℝ} (hσ : 0 ≤ σ) {T : ℝ≥0} (hT : 0 < T)
    (x y r q : ℝ) :
    brownianPathLaw[brownianBridgeRise σ T x y q | brownianBridgeDip σ T x y r] ≤
      brownianPathLaw (brownianBridgeRise σ T x y q) := by
  let Ω := C(ℝ≥0,ℝ)
  let μ := brownianPathLaw
  let D := brownianBridgeDip σ T x y r
  let A := Dᶜ
  let B := brownianBridgeRise σ T x y q
  let G (p : Ω) := brownianBridgePath T (x/σ) (y/σ) p
  let F (p : Ω) := scaledBrownianBridgePath σ T x y p
  let V (n : ℕ) (p : Ω) (j : Fin (n+2)) := G p (bridgeLeftGrid T (n+1) j)
  let Aₙ (n : ℕ) : Set (Fin (n+2) → ℝ) := {z | ∀ j : Fin (n+1), r ≤ σ*z j.succ}
  let Bₙ (n : ℕ) : Set (Fin (n+2) → ℝ) := {z | ∃ j : Fin (n+1), q < σ*z j.succ}
  let I {Z : Type} (S : Set Z) (z : Z) := S.indicator (fun _ ↦ (1:ℝ)) z
  have mV (n : ℕ) : Measurable (V n) := Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp (measurable_brownianBridgePath _ _ _)
  have mAₙ (n : ℕ) : MeasurableSet (Aₙ n) := by
    rw [show Aₙ n = ⋂ j : Fin (n+1), {z | r ≤ σ*z j.succ} by ext; simp [Aₙ]]
    refine .iInter fun j ↦ ?_
    have m : Measurable (fun z : Fin (n+2) → ℝ ↦ z j.succ) := measurable_pi_apply j.succ
    exact measurableSet_le measurable_const (m.const_mul σ)
  have mBₙ (n : ℕ) : MeasurableSet (Bₙ n) := by
    rw [show Bₙ n = ⋃ j : Fin (n+1), {z | q < σ*z j.succ} by ext; simp [Bₙ]]
    refine .iUnion fun j ↦ ?_
    have m : Measurable (fun z : Fin (n+2) → ℝ ↦ z j.succ) := measurable_pi_apply j.succ
    exact measurableSet_lt measurable_const (m.const_mul σ)
  have hMon (n : ℕ) (S : Set (Fin (n+2) → ℝ)) (hS : IsUpperSet S) : Monotone (I S) := by
    intro v w hvw
    by_cases hv : v ∈ S
    · simp only [I,indicator_of_mem hv,indicator_of_mem (hS hvw hv),le_rfl]
    · exact (le_of_eq (indicator_of_notMem hv _)).trans (indicator_unit S w).1
  have hUpA (n : ℕ) : IsUpperSet (Aₙ n) := fun _ _ huv hu j ↦
    (hu j).trans (mul_le_mul_of_nonneg_left (huv j.succ) hσ)
  have hUpB (n : ℕ) : IsUpperSet (Bₙ n) := by
    intro v w hvw hv
    obtain ⟨j,hj⟩ := hv
    exact ⟨j,hj.trans_le (mul_le_mul_of_nonneg_left (hvw j.succ) hσ)⟩
  have hGrid (n : ℕ) : (∫ p,I (Aₙ n) (V n p) ∂μ)*(∫ p,I (Bₙ n) (V n p) ∂μ) ≤
      ∫ p,I (Aₙ n) (V n p)*I (Bₙ n) (V n p) ∂μ := by
    have mA : Measurable (I (Aₙ n)) := measurable_const.indicator (mAₙ n)
    have mB : Measurable (I (Bₙ n)) := measurable_const.indicator (mBₙ n)
    have mAB : Measurable (fun z ↦ I (Aₙ n) z * I (Bₙ n) z) := mA.mul mB
    have h := isPositivelyAssociated_brownianBridge_positions hT (x/σ) (y/σ) (bridgeLeftGrid T (n+1))
      (monotone_bridgeLeftGrid _ _) (bridgeLeftGrid_zero _ _) (bridgeLeftGrid_lt hT _)
      (I (Aₙ n)) (I (Bₙ n)) mA mB (hMon _ _ (hUpA n)) (hMon _ _ (hUpB n))
      (indicator_unit _) (indicator_unit _)
    change (∫ z,I (Aₙ n) z ∂μ.map (V n))*(∫ z,I (Bₙ n) z ∂μ.map (V n)) ≤
      ∫ z,I (Aₙ n) z*I (Bₙ n) z ∂μ.map (V n) at h
    rwa [integral_map (mV n).aemeasurable mA.aestronglyMeasurable,
      integral_map (mV n).aemeasurable mB.aestronglyMeasurable,
      integral_map (mV n).aemeasurable mAB.aestronglyMeasurable] at h
  have hA (p : Ω) : (fun n ↦ I (Aₙ n) (V n p)) =ᶠ[atTop] fun _ ↦ I A p := by
    apply (eventually_gridAbove_iff hT σ (0:Fin 1) (ContinuousMap.const _ r) (fun _ ↦ G p)).mono
    intro n hn
    apply unitIndicator_congr
    refine hn.trans ?_
    simp [A,D,brownianBridgeFamilyAbove,brownianBridgeDip,brownianBridgeCrossesLower,G,scaledBrownianBridgePath,not_lt]
  have hB (p : Ω) : (fun n ↦ I (Bₙ n) (V n p)) =ᶠ[atTop] fun _ ↦ I B p := by
    by_cases hp : p ∈ B
    · obtain ⟨t,ht,hqt⟩ := hp
      have hcont : Continuous (fun s ↦ q-F p s) := continuous_const.sub (F p).continuous
      filter_upwards [eventually_exists_neg_interiorBridgeGrid hT hcont ht (sub_neg.mpr hqt)] with n hn
      obtain ⟨j,hj⟩ := hn
      exact unitIndicator_congr ⟨fun _ ↦ ⟨t,ht,hqt⟩,fun _ ↦ ⟨j,sub_neg.mp hj⟩⟩
    · apply Eventually.of_forall
      intro n
      apply unitIndicator_congr
      exact ⟨fun ⟨j,hj⟩ ↦ False.elim (hp ⟨_,(interiorBridgeGrid_mem hT n j).2.le,hj⟩),fun h ↦ (hp h).elim⟩
  have mA (n : ℕ) : Measurable (fun p ↦ I (Aₙ n) (V n p)) :=
    (measurable_const.indicator (mAₙ n)).comp (mV n)
  have mB (n : ℕ) : Measurable (fun p ↦ I (Bₙ n) (V n p)) :=
    (measurable_const.indicator (mBₙ n)).comp (mV n)
  have lA := tendsto_integral_unit (μ := μ) mA (fun _ _ ↦ indicator_unit _ _)
    (ae_of_all _ fun p ↦ tendsto_const_nhds.congr' (hA p).symm)
  have lB := tendsto_integral_unit (μ := μ) mB (fun _ _ ↦ indicator_unit _ _)
    (ae_of_all _ fun p ↦ tendsto_const_nhds.congr' (hB p).symm)
  have lAB := tendsto_integral_unit (μ := μ) (fun n ↦ (mA n).mul (mB n))
    (fun _ _ ↦ mul_mem_unit (indicator_unit _ _) (indicator_unit _ _))
    (ae_of_all _ fun p ↦ tendsto_const_nhds.congr' ((hA p).mul (hB p)).symm)
  have h := le_of_tendsto_of_tendsto' (lA.mul lB) lAB hGrid
  have mD : MeasurableSet D := measurableSet_brownianBridgeDip ..
  have mRise : MeasurableSet B := measurableSet_brownianBridgeRise ..
  have hMul (p : Ω) : I A p*I B p = I (A∩B) p := by
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [I,ha,hb]
  change (∫ p,I A p ∂μ)*(∫ p,I B p ∂μ) ≤ ∫ p,I A p*I B p ∂μ at h
  simp_rw [hMul] at h
  have hInt (S : Set Ω) (mS : MeasurableSet S) : (∫ p,I S p ∂μ) = μ.real S := by
    unfold I
    rw [show (fun _ : Ω ↦ (1:ℝ)) = 1 from rfl,integral_indicator_one mS]
  rw [hInt A mD.compl,hInt B mRise,hInt (A∩B) (mD.compl.inter mRise)] at h
  have hCov : μ A*μ B ≤ μ (A∩B) := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (measure_ne_top _ _)).mp
    simpa only [ENNReal.toReal_mul,← measureReal_def] using h
  change μ[B | D] ≤ μ B
  rw [cond_apply mD]
  have hSplit : μ (B∩D) + μ (B∩A) = μ B := by
    simpa only [Set.sdiff_eq] using measure_inter_add_sdiff (μ := μ) B mD
  have hD : μ D + μ A = 1 := by
    simpa only [univ_inter,Set.sdiff_eq,measure_univ] using
      measure_inter_add_sdiff (μ := μ) (univ : Set Ω) mD
  have hBD : μ (B∩D) ≤ μ B*μ D := by
    apply ENNReal.le_of_add_le_add_right (measure_ne_top μ (B∩A))
    calc
      _ = μ B := hSplit
      _ = μ B*μ D + μ B*μ A := by rw [← mul_add,hD,mul_one]
      _ ≤ _ := add_le_add le_rfl (by simpa only [mul_comm (μ B),inter_comm B] using hCov)
  by_cases hD₀ : μ D = 0
  · rw [measure_mono_null inter_subset_left hD₀,mul_zero]
    exact zero_le
  · rw [inter_comm D]
    calc
      _ ≤ (μ D)⁻¹*(μ B*μ D) := mul_le_mul_right hBD _
      _ = μ B := by rw [mul_comm (μ B),← mul_assoc,ENNReal.inv_mul_cancel hD₀ (measure_ne_top _ _),one_mul]


private theorem gridAbove_inf {m n : ℕ} (T : ℝ≥0) (σ : ℝ)
    (i : Fin m) (a : C(ℝ≥0,ℝ)) {u v : Fin m → Fin (n+1) → ℝ}
    (hu : u ∈ gridAbove T σ i a) (hv : v ∈ gridAbove T σ i a) :
    u ⊓ v ∈ gridAbove T σ i a := by
  intro j
  change a (interiorBridgeGrid T n j) ≤ σ*min (u i j) (v i j)
  rcases le_total (u i j) (v i j) with h | h
  · rw [min_eq_left h]
    exact hu j
  · rw [min_eq_right h]
    exact hv j

private theorem gridAbove_sup {m n : ℕ} (T : ℝ≥0) {σ : ℝ} (hσ : 0 ≤ σ)
    (i : Fin m) (a : C(ℝ≥0,ℝ)) {u v : Fin m → Fin (n+1) → ℝ}
    (hu : u ∈ gridAbove T σ i a) :
    u ⊔ v ∈ gridAbove T σ i a := by
  intro j
  exact (hu j).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hσ)

private theorem bridgeFamily_setIntegral_eq_weighted_sample {m : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters m 0 0)
    (S : Set (BrownianBridgeFamily m)) (mS : MeasurableSet S)
    (f : BrownianBridgeFamily m → ℝ) (mf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin m ↦ brownianPathLaw)
    let F (w : BrownianBridgeFamily m) (i : Fin m) := σ •
      brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (w i)
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    (∫ q in S, f q ∂ν) = ∫ w,(F ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) w * f (F w) ∂μ := by
  intro μ F ν
  have hν : ν = μ.map F := brownianBridgeFamilyReferenceKernel_apply σ hT p
  have mF : Measurable F := ((continuous_continuousBridgeFamilyReferenceMap σ hT).comp
    (continuous_const.prodMk continuous_id) (f := fun w : BrownianBridgeFamily m ↦ (p,w))).measurable
  rw [hν,← integral_indicator mS,integral_map mF.aemeasurable (mf.indicator mS).aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun w ↦ ?_
  change S.indicator f (F w) = (F ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) w * f (F w)
  by_cases h : F w ∈ S
  · rw [indicator_of_mem h,indicator_of_mem (show w ∈ F ⁻¹' S from h),one_mul]
  · rw [indicator_of_notMem h,indicator_of_notMem (show w ∉ F ⁻¹' S from h),zero_mul]

private theorem integral_fkg_brownianBridgeFamily_with_lower_wall_gridLimit
    {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters m 0 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1) (r : Fin m) (lower : C(ℝ≥0,ℝ))
    (L U : ∀ n : ℕ, (Fin m → Fin (n+1) → ℝ) → ℝ)
    (mL : ∀ n, Measurable (L n)) (mU : ∀ n, Measurable (U n))
    (hL : ∀ n, Monotone (L n)) (hU : ∀ n, Monotone (U n))
    (bL : ∀ n z, L n z ∈ Icc 0 1) (bU : ∀ n z, U n z ∈ Icc 0 1)
    (H₁ H₂ : BrownianBridgeFamily m → ℝ) (mH₁ : Measurable H₁) (mH₂ : Measurable H₂)
    (hLim : let G (w : BrownianBridgeFamily m) (i : Fin m) :=
        brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (w i)
      let V (n : ℕ) (w : BrownianBridgeFamily m) (i : Fin m) (j : Fin (n+1)) :=
        G w i (interiorBridgeGrid T n j)
      let F (w : BrownianBridgeFamily m) (i : Fin m) := σ • G w i
      ∀ w, Tendsto (fun n ↦ L n (V n w)) atTop (𝓝 (H₁ (F w))) ∧
        Tendsto (fun n ↦ U n (V n w)) atTop (𝓝 (H₂ (F w)))) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    let O := brownianBridgeBandEvent (n := m) T p.2.2.1 p.2.2.2
    let A := O ∩ brownianBridgeFamilyAbove T r lower
    (∫ q in A,H₁ q ∂ν)*(∫ q in A,H₂ q ∂ν) ≤ ν.real A*(∫ q in A,H₁ q*H₂ q ∂ν) := by
  intro ν O A
  let Ω := BrownianBridgeFamily m
  let μ := Measure.pi (fun _ : Fin m ↦ brownianPathLaw)
  let G (w : Ω) (i : Fin m) := brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (w i)
  let F (w : Ω) (i : Fin m) := σ • G w i
  let V (n : ℕ) (w : Ω) (i : Fin m) (j : Fin (n+1)) := G w i (interiorBridgeGrid T n j)
  let C (n : ℕ) := brownianBridgeDescendingGrid m (n+1) ∩ gridAbove T σ r lower
  let W (n : ℕ) := (V n ⁻¹' C n).indicator (fun _ ↦ (1:ℝ))
  let W₀ := (F ⁻¹' A).indicator (fun _ ↦ (1:ℝ))
  have mV (n : ℕ) : Measurable (V n) := Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply r))
  have mC (n : ℕ) := (measurableSet_brownianBridgeDescendingGrid m (n+1)).inter
    (measurableSet_gridAbove (n := n) T σ r lower)
  have mW (n : ℕ) : Measurable (W n) := measurable_const.indicator (mV n (mC n))
  have bW (n : ℕ) (w : Ω) : W n w ∈ Icc 0 1 := indicator_unit _ _
  have hW : ∀ᵐ w ∂μ, Tendsto (fun n ↦ W n w) atTop (𝓝 (W₀ w)) := by
    filter_upwards [ae_eventually_brownianMutualOrder_grid_iff hσ hT p hx hy] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw,eventually_gridAbove_iff hT σ r lower (G w)] with n hO hLow
    exact (unitIndicator_congr (and_congr hO hLow)).symm
  have hGrid (n : ℕ) := integral_fkg_brownianBridgeGrid_on_sublattice_samples hT
    (interiorBridgeGrid T n) (strictMono_interiorBridgeGrid hT n) (interiorBridgeGrid_mem hT n)
    (fun i ↦ p.1 i/σ) (fun i ↦ p.2.1 i/σ) (C n) (mC n)
    (fun _ hu _ hv ↦ ⟨brownianBridgeDescendingGrid_inf hu.1 hv.1,gridAbove_inf T σ r lower hu.2 hv.2⟩)
    (fun _ hu _ hv ↦ ⟨brownianBridgeDescendingGrid_sup hu.1 hv.1,gridAbove_sup T hσ.le r lower hu.2⟩)
    (L n) (U n) (mL n) (mU n) (hL n) (hU n) (bL n) (bU n)
  have hw := tendsto_integral_unit (μ := μ) mW bW hW
  have hl := tendsto_integral_unit (μ := μ) (fun n ↦ (mW n).mul ((mL n).comp (mV n)))
    (fun n w ↦ mul_mem_unit (bW n w) (bL n _)) (hW.mono fun w hw ↦ hw.mul (hLim w).1)
  have hu := tendsto_integral_unit (μ := μ) (fun n ↦ (mW n).mul ((mU n).comp (mV n)))
    (fun n w ↦ mul_mem_unit (bW n w) (bU n _)) (hW.mono fun w hw ↦ hw.mul (hLim w).2)
  have hlu := tendsto_integral_unit (μ := μ)
    (fun n ↦ (mW n).mul (((mL n).comp (mV n)).mul ((mU n).comp (mV n))))
    (fun n w ↦ mul_mem_unit (bW n w) (mul_mem_unit (bL n _) (bU n _)))
    (hW.mono fun w hw ↦ hw.mul ((hLim w).1.mul (hLim w).2))
  have h := le_of_tendsto_of_tendsto' (hl.mul hu) (hw.mul hlu) hGrid
  have mA : MeasurableSet A := (measurableSet_brownianBridgeBandEvent T _ _).inter
    (measurableSet_brownianBridgeFamilyAbove T r lower)
  have hInt := bridgeFamily_setIntegral_eq_weighted_sample σ hT p A mA
  have hMass : ν.real A = ∫ w,W₀ w ∂μ := by
    simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ]
      using hInt (fun _ ↦ 1) measurable_const
  rw [hInt H₁ mH₁,hInt H₂ mH₂,hMass,hInt (fun f ↦ H₁ f*H₂ f) (mH₁.mul mH₂)]
  exact h

private theorem exists_bridgeGrid_test_approx {m : ℕ} (σ : ℝ) (hσ : 0 ≤ σ)
    {T : ℝ≥0} (hT : 0 < T) {J : Type*} [Fintype J] (rank : J → Fin m)
    (time : J → ℝ≥0) (hTime : ∀ i, time i ≤ T)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    ∃ L : ∀ n : ℕ, (Fin m → Fin (n+1) → ℝ) → ℝ,
      (∀ n, Measurable (L n)) ∧ (∀ n, Monotone (L n)) ∧ (∀ n z, L n z ∈ Icc 0 1) ∧
      (∀ q : BrownianBridgeFamily m,
        Tendsto (fun n ↦ L n (fun i j ↦ q i (interiorBridgeGrid T n j))) atTop
          (𝓝 (φ (fun i ↦ σ*q (rank i) (time i))))) := by
  choose K hK using fun i ↦ exists_tendsto_interiorBridgeGrid_of_le hT (hTime i)
  let L (n : ℕ) (z : Fin m → Fin (n+1) → ℝ) := φ (fun i ↦ σ*z (rank i) (K i n))
  refine ⟨L,?_,?_,fun _ _ ↦ bφ _,?_⟩
  · intro n
    exact cφ.measurable.comp (Measurable.of_eval fun i ↦
      ((show Measurable (fun z : Fin m → Fin (n+1) → ℝ ↦ z (rank i) (K i n)) from
        (measurable_pi_apply (K i n)).comp (measurable_pi_apply (rank i))).const_mul σ))
  · intro n
    exact hφ.comp fun _ _ h i ↦ mul_le_mul_of_nonneg_left (h (rank i) (K i n)) hσ
  · intro q
    apply cφ.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun i ↦ (((q (rank i)).continuous.continuousAt.tendsto.comp
      (hK i)).const_mul σ)

/-- Lower-wall constrained bridges are positively associated for two
bounded continuous increasing tests of finitely many curve values. -/
theorem integral_fkg_brownianBridgeFamily_finiteTests_with_lower_wall
    {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters m 0 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1)
    (r : Fin m) (lower : C(ℝ≥0,ℝ)) {J : Type*} [Fintype J] (rank : J → Fin m)
    (time : J → ℝ≥0) (hTime : ∀ i, time i ≤ T)
    (φ ψ : (J → ℝ) → ℝ) (cφ : Continuous φ) (cψ : Continuous ψ)
    (hφ : Monotone φ) (hψ : Monotone ψ) (bφ : ∀ x, φ x ∈ Icc 0 1) (bψ : ∀ x, ψ x ∈ Icc 0 1) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    let O := brownianBridgeBandEvent (n := m) T p.2.2.1 p.2.2.2
    let A := O ∩ brownianBridgeFamilyAbove T r lower
    let E (q : BrownianBridgeFamily m) := fun i ↦ q (rank i) (time i)
    (∫ q in A,φ (E q) ∂ν)*(∫ q in A,ψ (E q) ∂ν) ≤ ν.real A*(∫ q in A,φ (E q)*ψ (E q) ∂ν) := by
  intro ν O A E
  obtain ⟨L,mL,hL,bL,lL⟩ := exists_bridgeGrid_test_approx σ hσ.le hT rank time hTime φ cφ hφ bφ
  obtain ⟨U,mU,hU,bU,lU⟩ := exists_bridgeGrid_test_approx σ hσ.le hT rank time hTime ψ cψ hψ bψ
  have mE : Measurable E := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply (rank i))
  exact integral_fkg_brownianBridgeFamily_with_lower_wall_gridLimit hσ hT p hx hy r lower
    L U mL mU hL hU bL bU (φ ∘ E) (ψ ∘ E) (cφ.measurable.comp mE) (cψ.measurable.comp mE)
    (fun w ↦ ⟨lL (fun i ↦ brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (w i)),
      lU (fun i ↦ brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (w i))⟩)

/-- Under bridge order and one lower barrier, a bounded increasing
finite-time test is positively correlated with a second barrier event. -/
theorem integral_fkg_brownianBridgeFamily_with_lower_wall {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters m 0 0)
    (hx : StrictAnti p.1) (hy : StrictAnti p.2.1)
    (r s : Fin m) (lower upper : C(ℝ≥0,ℝ)) {J : Type*} [Fintype J]
    (rank : J → Fin m) (time : J → ℝ≥0) (hTime : ∀ i, time i ≤ T)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    let O := brownianBridgeBandEvent (n := m) T p.2.2.1 p.2.2.2
    let A := O ∩ brownianBridgeFamilyAbove T r lower
    let B := brownianBridgeFamilyAbove T s upper
    let H (q : BrownianBridgeFamily m) := φ (fun i ↦ q (rank i) (time i))
    (∫ q in A, H q ∂ν)*ν.real (A ∩ B) ≤ ν.real A*(∫ q in A ∩ B, H q ∂ν) := by
  intro ν O A B H
  obtain ⟨L,mL,hL,bL,lL⟩ := exists_bridgeGrid_test_approx σ hσ.le hT rank time hTime φ cφ hφ bφ
  let U (n : ℕ) := (gridAbove (n := n) T σ s upper).indicator (fun _ ↦ (1:ℝ))
  let H₂ := B.indicator (fun _ ↦ (1:ℝ))
  have mH : Measurable H := cφ.measurable.comp (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply (rank i)))
  have mB : MeasurableSet B := measurableSet_brownianBridgeFamilyAbove T s upper
  have mH₂ : Measurable H₂ := measurable_const.indicator mB
  have h := integral_fkg_brownianBridgeFamily_with_lower_wall_gridLimit hσ hT p hx hy r lower
    L U mL (fun n ↦ measurable_const.indicator (measurableSet_gridAbove (n := n) T σ s upper))
    hL (fun n ↦ monotone_indicator_gridAbove (n := n) T hσ.le s upper) bL
    (fun _ _ ↦ indicator_unit _ _) H H₂ mH mH₂ (by
      intro G V F w
      refine ⟨lL (G w),tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_gridAbove_iff hT σ s upper (G w)] with n hn
      exact (unitIndicator_congr hn).symm)
  change (∫ q in A,H q ∂ν)*(∫ q in A,H₂ q ∂ν) ≤ ν.real A*(∫ q in A,H q*H₂ q ∂ν) at h
  have hEq (q : BrownianBridgeFamily m) : H q*H₂ q = B.indicator H q := by
    by_cases hq : q ∈ B <;> simp [H₂,hq]
  simp_rw [hEq] at h
  rw [show H₂ = B.indicator (fun _ ↦ (1:ℝ)) from rfl,integral_indicator mB,integral_indicator mB,
    Measure.restrict_restrict mB,inter_comm B A] at h
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ] using h

/-- At fixed lower-wall data, raising the pin vectors increases finite-time
increasing tests, in unnormalized form before dividing by survival mass. -/
theorem integral_brownianBridgeFamily_with_lower_wall_le_of_endpoint_le
    {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeBandParameters m 0 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2.1)
    (h₀ : p.1 ≤ q.1) (h₁ : p.2.1 ≤ q.2.1)
    (r : Fin m) (lower : C(ℝ≥0,ℝ)) {J : Type*} [Fintype J]
    (rank : J → Fin m) (time : J → ℝ≥0) (hTime : ∀ i, time i ≤ T)
    (φ : (J → ℝ) → ℝ) (cφ : Continuous φ) (hφ : Monotone φ) (bφ : ∀ x, φ x ∈ Icc 0 1) :
    let ν := brownianBridgeFamilyReferenceKernel σ hT p
    let ν' := brownianBridgeFamilyReferenceKernel σ hT q
    let O := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
    let A := O ∩ brownianBridgeFamilyAbove T r lower
    let H (f : BrownianBridgeFamily m) := φ (fun i ↦ f (rank i) (time i))
    (∫ f in A, H f ∂ν)*ν'.real A ≤ ν.real A*(∫ f in A, H f ∂ν') := by
  intro ν ν' O A H
  let Ω := BrownianBridgeFamily m
  let μ := Measure.pi (fun _ : Fin m ↦ brownianPathLaw)
  let G (a : BrownianBridgeBandParameters m 0 0) (w : Ω) (i : Fin m) :=
    brownianBridgePath T (a.1 i/σ) (a.2.1 i/σ) (w i)
  let F (a : BrownianBridgeBandParameters m 0 0) (w : Ω) (i : Fin m) := σ • G a w i
  let V (a : BrownianBridgeBandParameters m 0 0) (n : ℕ) (w : Ω) (i : Fin m) (j : Fin (n+1)) :=
    G a w i (interiorBridgeGrid T n j)
  let C (n : ℕ) := brownianBridgeDescendingGrid m (n+1) ∩ gridAbove T σ r lower
  let W (a : BrownianBridgeBandParameters m 0 0) (n : ℕ) :=
    (V a n ⁻¹' C n).indicator (fun _ ↦ (1:ℝ))
  let W₀ (a : BrownianBridgeBandParameters m 0 0) :=
    (F a ⁻¹' A).indicator (fun _ ↦ (1:ℝ))
  choose K hK using fun i ↦ exists_tendsto_interiorBridgeGrid_of_le hT (hTime i)
  let L (n : ℕ) (z : Fin m → Fin (n+1) → ℝ) := φ (fun i ↦ σ*z (rank i) (K i n))
  have mH : Measurable H := cφ.measurable.comp (Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (time i)).comp (measurable_pi_apply (rank i)))
  have mV (a : BrownianBridgeBandParameters m 0 0) (n : ℕ) : Measurable (V a n) :=
    Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ (ContinuousMap.measurable_eval _).comp
      ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply r))
  have mC (n : ℕ) := (measurableSet_brownianBridgeDescendingGrid m (n+1)).inter
    (measurableSet_gridAbove (n := n) T σ r lower)
  have mW (a : BrownianBridgeBandParameters m 0 0) (n : ℕ) : Measurable (W a n) :=
    measurable_const.indicator (mV a n (mC n))
  have mL (n : ℕ) : Measurable (L n) := cφ.measurable.comp (Measurable.of_eval fun i ↦
    ((show Measurable (fun z : Fin m → Fin (n+1) → ℝ ↦ z (rank i) (K i n)) from
      (measurable_pi_apply (K i n)).comp (measurable_pi_apply (rank i))).const_mul σ))
  have hL (n : ℕ) : Monotone (L n) := hφ.comp fun _ _ h i ↦
    mul_le_mul_of_nonneg_left (h (rank i) (K i n)) hσ.le
  have bW (a : BrownianBridgeBandParameters m 0 0) (n : ℕ) (w : Ω) : W a n w ∈ Icc 0 1 :=
    indicator_unit _ _
  have hW (a : BrownianBridgeBandParameters m 0 0) (hx : StrictAnti a.1) (hy : StrictAnti a.2.1) :
      ∀ᵐ w ∂μ, (fun n ↦ W a n w) =ᶠ[atTop] fun _ ↦ W₀ a w := by
    filter_upwards [ae_eventually_brownianMutualOrder_grid_iff hσ hT a hx hy] with w hw
    filter_upwards [hw,eventually_gridAbove_iff hT σ r lower (G a w)] with n hO hLow
    have hEq : brownianBridgeBandEvent (n := m) T a.2.2.1 a.2.2.2 = O := by
      unfold O
      rw [Subsingleton.elim a.2.2.1 p.2.2.1,Subsingleton.elim a.2.2.2 p.2.2.2]
    rw [hEq] at hO
    exact unitIndicator_congr (and_congr hO hLow)
  have lL (a : BrownianBridgeBandParameters m 0 0) (w : Ω) :
      Tendsto (fun n ↦ L n (V a n w)) atTop (𝓝 (H (F a w))) := by
    apply cφ.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun i ↦ (((G a w (rank i)).continuous.continuousAt.tendsto.comp
      (hK i)).const_mul σ)
  have lW (a : BrownianBridgeBandParameters m 0 0) (hx : StrictAnti a.1) (hy : StrictAnti a.2.1) :=
    tendsto_integral_unit (μ := μ) (mW a) (bW a)
      ((hW a hx hy).mono fun _ h ↦ tendsto_const_nhds.congr' h.symm)
  have lMix (a : BrownianBridgeBandParameters m 0 0) (hx : StrictAnti a.1) (hy : StrictAnti a.2.1) :=
    tendsto_integral_unit (μ := μ) (fun n ↦ (mW a n).mul ((mL n).comp (mV a n)))
      (fun n w ↦ mul_mem_unit (bW a n w) (bφ _))
      ((hW a hx hy).mono fun w h ↦ (tendsto_const_nhds.congr' h.symm).mul (lL a w))
  have hGrid (n : ℕ) := integral_mixed_fkg_brownianBridgeGrid_on_sublattice_samples hT
    (interiorBridgeGrid T n) (strictMono_interiorBridgeGrid hT n) (interiorBridgeGrid_mem hT n)
    (fun i ↦ p.1 i/σ) (fun i ↦ p.2.1 i/σ) (fun i ↦ q.1 i/σ) (fun i ↦ q.2.1 i/σ)
    (bridgeGridProductDensity_mul_le_inf_sup_of_endpoint_le T (interiorBridgeGrid T n)
      (fun i ↦ div_le_div_of_nonneg_right (h₀ i) hσ.le)
      (fun i ↦ div_le_div_of_nonneg_right (h₁ i) hσ.le))
    (C n) (mC n)
    (fun _ hu _ hv ↦ ⟨brownianBridgeDescendingGrid_inf hu.1 hv.1,gridAbove_inf T σ r lower hu.2 hv.2⟩)
    (fun _ hu _ hv ↦ ⟨brownianBridgeDescendingGrid_sup hu.1 hv.1,gridAbove_sup T hσ.le r lower hu.2⟩)
    (L n) (mL n) (hL n) (fun z ↦ bφ _)
  have hLimit := le_of_tendsto_of_tendsto' ((lMix p hp₀ hp₁).mul (lW q hq₀ hq₁))
    ((lW p hp₀ hp₁).mul (lMix q hq₀ hq₁)) hGrid
  have mA : MeasurableSet A := (measurableSet_brownianBridgeBandEvent T _ _).inter
    (measurableSet_brownianBridgeFamilyAbove T r lower)
  have hMass (a : BrownianBridgeBandParameters m 0 0) :
      (brownianBridgeFamilyReferenceKernel σ hT a).real A = ∫ w,W₀ a w ∂μ := by
    simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ] using
      bridgeFamily_setIntegral_eq_weighted_sample σ hT a A mA (fun _ ↦ 1) measurable_const
  rw [show ν = brownianBridgeFamilyReferenceKernel σ hT p from rfl,
    show ν' = brownianBridgeFamilyReferenceKernel σ hT q from rfl,
    bridgeFamily_setIntegral_eq_weighted_sample σ hT p A mA H mH,
    bridgeFamily_setIntegral_eq_weighted_sample σ hT q A mA H mH,hMass p,hMass q]
  exact hLimit

end HalfSpaceKPZ.Polymer

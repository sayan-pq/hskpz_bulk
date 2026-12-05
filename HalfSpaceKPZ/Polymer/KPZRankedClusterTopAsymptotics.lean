module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterMarginals
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform far-field top height bounds for ranked KPZ cluster laws -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

private def boxEvent (a b u : ℝ) : Set Paths :=
  {f | ∃ x ∈ Icc a b, u < |f 0 x+x^2|}

private theorem measure_boxEvent_unit_spatial_shift
    (μ : ProbabilityMeasure Paths)
    (hStat : ∀ a : ℝ, μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0))
    (a u : ℝ) : μ.toMeasure (boxEvent a (a+1) u) = μ.toMeasure (boxEvent 0 1 u) := by
  let V : Set Paths := {f | ∃ y ∈ Icc (0:ℝ) 1, u < |f 0 y|}
  have mV : MeasurableSet V := by
    rw [show V = ⋃ y : Icc (0:ℝ) 1, {f : Paths | u < |f 0 y.val|} by ext f; simp [V]]
    exact (isOpen_iUnion fun y : Icc (0:ℝ) 1 ↦ isOpen_lt continuous_const
      (((continuous_eval_const y.val).comp (continuous_apply (0:ℕ))).abs)).measurableSet
  have h (c : ℝ) : kpzRestoredRankedPathShift c ⁻¹' V = boxEvent c (c+1) u := by
    ext f
    constructor
    · rintro ⟨y,hy,hf⟩
      exact ⟨y+c,⟨by linarith only [hy.1],by linarith only [hy.2]⟩,hf⟩
    · rintro ⟨x,hx,hf⟩
      refine ⟨x-c,⟨by linarith only [hx.1],by linarith only [hx.2]⟩,?_⟩
      change u < |f 0 ((x-c)+c)+((x-c)+c)^2|
      rwa [sub_add_cancel]
  have he := congrArg (fun ν : ProbabilityMeasure Paths ↦ ν.toMeasure V) (hStat a)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_kpzRestoredRankedPathShift a).measurable mV,
    Measure.map_apply (continuous_kpzRestoredRankedPathShift 0).measurable mV,h,h,zero_add] at he
  exact he

private theorem exists_boxEvent_windowAnchor (m : ℕ) {s : ℝ} (hs : s ∈ Icc (-(m:ℝ)) m) :
    ∃ i : Fin (2*m+1), s ∈ Icc ((i.val:ℝ)-(m:ℝ)) ((i.val:ℝ)-(m:ℝ)+1) := by
  let j := ⌊s⌋
  have hJLo : -(m:ℤ) ≤ j := Int.le_floor.mpr (by exact_mod_cast hs.1)
  have hJUp : j ≤ (m:ℤ) := by exact_mod_cast (Int.floor_le s).trans hs.2
  let k := (j+(m:ℤ)).toNat
  have hK : (k:ℤ) = j+(m:ℤ) := Int.toNat_of_nonneg (by omega)
  let i : Fin (2*m+1) := ⟨k,by omega⟩
  have he : (i.val:ℝ)-(m:ℝ) = (j:ℝ) := by
    have e : (k:ℝ) = (j:ℝ)+m := by exact_mod_cast hK
    change (k:ℝ)-(m:ℝ) = _
    linarith only [e]
  exact ⟨i, by rw [he]; exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩⟩

/-- Unit-window exponential tails under parabolic stationarity imply
logarithmic growth of the restored top line uniformly on growing boxes.
No independence of disjoint windows is needed. -/
theorem ae_kpzRanked_top_dyadicBoxes_le_of_unit_tail
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hStat : ∀ a : ℝ, μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0))
    {B : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hTail : ∀ᶠ N : ℕ in atTop,
      μ.toMeasure {f | ∃ x ∈ Icc (0:ℝ) 1, B*((N:ℝ)+1) < |f 0 x+x^2|} ≤ C*(1/2:ℝ≥0∞)^N) :
    ∀ᵐ f ∂μ.toMeasure, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (-(2:ℝ)^n) ((2:ℝ)^n),
      |f 0 x+x^2| ≤ B*(2*(n:ℝ)+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  let U (n : ℕ) : Set Paths := boxEvent (-(2:ℝ)^n) ((2:ℝ)^n) (B*(2*(n:ℝ)+1))
  have hBound (n : ℕ) (hn : N ≤ n) : μ.toMeasure (U n) ≤ (3*C)*(1/2:ℝ≥0∞)^n := by
    let m : ℕ := 2^n
    let a (i : Fin (2*m+1)) : ℝ := (i.val:ℝ)-(m:ℝ)
    let E (i : Fin (2*m+1)) : Set Paths := boxEvent (a i) (a i+1) (B*(2*(n:ℝ)+1))
    have hSub : U n ⊆ ⋃ i, E i := by
      rintro f ⟨x,hx,hf⟩
      have hx' : x ∈ Icc (-(m:ℝ)) m := by simpa [m] using hx
      obtain ⟨i,hi⟩ := exists_boxEvent_windowAnchor m hx'
      exact mem_iUnion.mpr ⟨i,x,hi,hf⟩
    have hMass (i : Fin (2*m+1)) : μ.toMeasure (E i) ≤ C*(1/2:ℝ≥0∞)^(2*n) := by
      dsimp [E]
      rw [measure_boxEvent_unit_spatial_shift μ hStat]
      simpa only [boxEvent,Nat.cast_mul,Nat.cast_ofNat] using hN (2*n) (by omega)
    have hm : ((2*m+1:ℕ):ℝ≥0∞) ≤ (3:ℝ≥0∞)*(2:ℝ≥0∞)^n := by
      have hm' : 1 ≤ m := Nat.succ_le_iff.mpr (by unfold m; positivity)
      have hM : 2*m+1 ≤ 3*m := by omega
      exact_mod_cast hM
    calc
      _ ≤ ∑' i, μ.toMeasure (E i) := (measure_mono hSub).trans (measure_iUnion_le _)
      _ ≤ ∑' _ : Fin (2*m+1), C*(1/2:ℝ≥0∞)^(2*n) := tsum_le_tsum hMass
      _ = ((2*m+1:ℕ):ℝ≥0∞)*(C*(1/2:ℝ≥0∞)^(2*n)) := by
        simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ ((3:ℝ≥0∞)*(2:ℝ≥0∞)^n)*(C*((1/2:ℝ≥0∞)^n*(1/2:ℝ≥0∞)^n)) := by
        rw [show 2*n = n+n by omega,pow_add]
        exact mul_le_mul' hm le_rfl
      _ = (3*C)*((2*(1/2):ℝ≥0∞)^n*(1/2)^n) := by rw [mul_pow]; ac_rfl
      _ = _ := by
        have hTwo : (2:ℝ≥0∞)*(1/2) = 1 := by
          rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        rw [hTwo,one_pow,one_mul]
  have hShift (n : ℕ) : μ.toMeasure (U (n+N)) ≤ (3*C)*(1/2:ℝ≥0∞)^n := by
    refine (hBound (n+N) (by omega)).trans ?_
    exact mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' (by norm_num) (by omega))
  have hSum : (∑' n, μ.toMeasure (U (n+N))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hShift)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC)
    norm_num
  filter_upwards [ae_eventually_notMem hSum] with f hf
  obtain ⟨M,hM⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (M+N)] with n hn
  intro x hx
  have h := hM (n-N) (by omega)
  rw [Nat.sub_add_cancel (by omega : N ≤ n)] at h
  exact le_of_not_gt fun h' ↦ h ⟨x,hx,h'⟩

/-- The top path of each actual large-duration cluster stays within a
logarithmic distance of its parabola on all sufficiently large dyadic boxes. -/
theorem ae_oyLargeDurationRankedProbabilityLaw_cluster_top_dyadicBoxes_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ f ∂μ.toMeasure, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ Icc (-(2:ℝ)^n) ((2:ℝ)^n), |f 0 x+x^2| ≤ B*(2*(n:ℝ)+1) := by
  obtain ⟨B,hB,C,hC,hTail⟩ := exists_eventually_oyLargeDurationRankedProbabilityLaw_cluster_top_unit_tail
    Z mZ τ hτ hScale G hμ
  exact ⟨B,hB,ae_kpzRanked_top_dyadicBoxes_le_of_unit_tail μ
    (map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift τ hτ G hμ) hC hTail⟩


/-- The restored top path of every actual ranked cluster admits an
almost-sure global logarithmic envelope, with a deterministic
logarithmic coefficient and a path-dependent additive constant. -/
theorem ae_oyLargeDurationRankedProbabilityLaw_cluster_top_logEnvelope
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᵐ f ∂μ.toMeasure, ∃ D : ℝ, 0 ≤ D ∧
      ∀ x : ℝ, |f 0 x+x^2| ≤ D+L*log (2+|x|) := by
  obtain ⟨B,hB,hBox⟩ := ae_oyLargeDurationRankedProbabilityLaw_cluster_top_dyadicBoxes_le
    Z mZ τ hτ hScale G hμ
  have hLog : 0 < log 2 := log_pos one_lt_two
  refine ⟨2*B/log 2,by positivity,?_⟩
  filter_upwards [hBox] with f hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  refine ⟨B*(2*(N:ℝ)+3),by positivity,fun x ↦ ?_⟩
  let R := 2+|x|
  let q := log R/log 2
  let n := N+⌈q⌉₊
  have hR : 0 < R := by unfold R; positivity
  have hQ : 0 ≤ q := div_nonneg (log_nonneg (by unfold R; linarith only [abs_nonneg x])) hLog.le
  have hNn : N ≤ n := by unfold n; omega
  have hPow : R ≤ (2:ℝ)^n := by
    apply (log_le_log_iff hR (by positivity)).1
    rw [log_pow]
    have hN' : (⌈q⌉₊:ℝ) ≤ n := by exact_mod_cast (show ⌈q⌉₊ ≤ n by unfold n; omega)
    exact (div_le_iff₀ hLog).1 ((Nat.le_ceil q).trans hN')
  have hX : x ∈ Icc (-(2:ℝ)^n) ((2:ℝ)^n) := abs_le.mp ((by
    unfold R
    linarith : |x| ≤ R).trans hPow)
  have hCeil := Nat.ceil_lt_add_one hQ
  have hn : (n:ℝ) ≤ (N:ℝ)+q+1 := by unfold n; push_cast; linarith only [hCeil]
  calc
    _ ≤ B*(2*(n:ℝ)+1) := hN n hNn x hX
    _ ≤ B*(2*((N:ℝ)+q+1)+1) := mul_le_mul_of_nonneg_left (by linarith only [hn]) hB.le
    _ = _ := by unfold q R; ring


/-- On a common event of probability one, the error in the quadratic
top profile of an actual cluster is subpolynomial in both time directions. -/
theorem ae_oyLargeDurationRankedProbabilityLaw_cluster_top_subpower
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    ∀ᵐ f ∂μ.toMeasure, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun x : ℝ ↦ (f 0 x+x^2)/(2+|x|)^ε) (atBot ⊔ atTop) (𝓝 0) := by
  obtain ⟨L,_,hEnvelope⟩ := ae_oyLargeDurationRankedProbabilityLaw_cluster_top_logEnvelope
    Z mZ τ hτ hScale G hμ
  filter_upwards [hEnvelope] with f hf
  obtain ⟨D,_,hD⟩ := hf
  intro ε hε
  let R (x : ℝ) := 2+|x|
  have hR : Tendsto R (atBot ⊔ atTop) atTop :=
    tendsto_atTop_mono (fun x : ℝ ↦ by unfold R; linarith) (tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop)
  have hA : Tendsto (fun x ↦ D/(R x)^ε) (atBot ⊔ atTop) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hε).comp hR)
  have hB : Tendsto (fun x ↦ log (R x)/(R x)^ε) (atBot ⊔ atTop) (𝓝 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp hR
  have hC : Tendsto (fun x ↦ (D+L*log (R x))/(R x)^ε) (atBot ⊔ atTop) (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero,add_zero] using hA.add (hB.const_mul L)
  refine squeeze_zero_norm (fun x ↦ ?_) hC
  have hP : 0 ≤ R x ^ ε := rpow_nonneg (by unfold R; positivity) _
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg hP]
  exact div_le_div_of_nonneg_right (hD x) hP

end HalfSpaceKPZ.Polymer

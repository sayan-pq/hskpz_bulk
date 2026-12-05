module

public import HalfSpaceKPZ.Polymer.KPZHardWallSelectedPins
public import HalfSpaceKPZ.Polymer.KPZRankedClusterTopAsymptotics
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Uniform high-rank descent on growing spatial windows -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Spatial stationarity translates the entire restored high-window event. -/
theorem measure_kpzRestoredRankHighWindow_translate
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hStationary : ∀ a : ℝ, μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0))
    (m : ℕ) (b l r a : ℝ) :
    μ.toMeasure (kpzRestoredRankHighWindow m b (l+a) (r+a)) =
      μ.toMeasure (kpzRestoredRankHighWindow m b l r) := by
  let I : Set (ℕ → C(ℝ,ℝ)) := {f | ∃ x ∈ Ioo l r, b < f m x}
  have mI : MeasurableSet I := by
    rw [show I = ⋃ x : Ioo l r, {f | b < f m x.val} by
      ext f
      simp [I]]
    exact (isOpen_iUnion fun x : Ioo l r ↦ isOpen_lt continuous_const
      (show Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ f m x.val) by fun_prop)).measurableSet
  have h := congrArg (fun ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) ↦ ν.toMeasure I) (hStationary a)
  have he (s : ℝ) : (kpzRestoredRankedPathShift s) ⁻¹' I = kpzRestoredRankHighWindow m b (l+s) (r+s) := by
    ext f
    change (∃ x ∈ Ioo l r, b < f m (x+s)+(x+s)^2) ↔ ∃ x ∈ Ioo (l+s) (r+s), b < f m x+x^2
    constructor
    · rintro ⟨x,hx,hb⟩
      exact ⟨x+s,⟨add_lt_add_left hx.1 _,add_lt_add_left hx.2 _⟩,hb⟩
    · rintro ⟨x,hx,hb⟩
      refine ⟨x-s,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      rwa [sub_add_cancel]
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_kpzRestoredRankedPathShift a).measurable mI,
    Measure.map_apply (continuous_kpzRestoredRankedPathShift 0).measurable mI,he,he] at h
  simpa only [add_zero] using h

private theorem tendsto_measure_kpzRestoredTopHighWindow_of_logEnvelope
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hLog : ∃ L : ℝ, 0 < L ∧ ∀ᵐ f ∂μ.toMeasure, ∃ D : ℝ, 0 ≤ D ∧
      ∀ x : ℝ, |f 0 x+x^2| ≤ D+L*log (2+|x|)) {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 < κ) :
    Tendsto (fun m : ℕ ↦ μ.toMeasure (kpzRestoredRankHighWindow 0 (κ*((m:ℝ)+1)^(2/3:ℝ))
      (-1) (ρ*((m:ℝ)+1)^(1/3:ℝ)+1))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hEnvelope⟩ := hLog
  let R (m : ℕ) := ((m:ℝ)+1)^(1/3:ℝ)
  let W (m : ℕ) := ((m:ℝ)+1)^(2/3:ℝ)
  let U (m : ℕ) := kpzRestoredRankHighWindow 0 (κ*W m) (-1) (ρ*R m+1)
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hW : Tendsto W atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hSq (m : ℕ) : (R m)^2 = W m := by
    unfold R W
    rw [← rpow_mul_natCast (by positivity : 0 ≤ (m:ℝ)+1)]
    congr 1
    norm_num
  change Tendsto (fun m ↦ μ.toMeasure (U m)) atTop (𝓝 0)
  rw [← measure_empty (μ := μ.toMeasure)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
    (fun _ ↦ measurableSet_kpzRestoredRankHighWindow _ _ _ _)
  filter_upwards [hEnvelope] with f hf
  obtain ⟨D,_,hD⟩ := hf
  filter_upwards [(hW.const_mul_atTop (half_pos hκ)).eventually_ge_atTop (D+3*L),
    (hR.const_mul_atTop (half_pos hκ)).eventually_ge_atTop (L*ρ)] with m hD₀ hL₀
  refine iff_of_false ?_ (notMem_empty f)
  rintro ⟨x,hx,hHigh⟩
  have hR₀ : 0 ≤ R m := rpow_nonneg (by positivity) _
  have hX : |x| ≤ ρ*R m+1 := abs_le.mpr ⟨by linarith [hx.1,mul_nonneg hρ hR₀],hx.2.le⟩
  have hLog₁ : log (2+|x|) ≤ ρ*R m+3 := by
    have h₁ := log_le_sub_one_of_pos (show 0 < 2+|x| by positivity)
    linarith
  have hL₁ := mul_le_mul_of_nonneg_right hL₀ hR₀
  have hL₂ : L*ρ*R m ≤ κ/2*W m := by
    calc
      _ ≤ (κ/2*R m)*R m := hL₁
      _ = _ := by rw [mul_assoc,← pow_two,hSq]
  change κ*W m < f 0 x+x^2 at hHigh
  have hUpper := (le_abs_self (f 0 x+x^2)).trans (hD x)
  have hUp := mul_le_mul_of_nonneg_left hLog₁ hL.le
  nlinarith only [hD₀,hL₂,hHigh,hUpper,hUp]

private theorem radius_coefficient {c : ℝ} (hc : 0 < c) {n : ℝ} (hn : 0 < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ^2 ≤ c*√(ρ/n) := by
  let a := min 1 (c/(4*√n))
  have ha : 0 < a := lt_min one_pos (div_pos hc (by positivity))
  have ha₁ : a ≤ 1 := min_le_left _ _
  let ρ := a^2
  have hρ : 0 < ρ := sq_pos_of_pos ha
  have ha₂ : 4*a*√n ≤ c := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*√n)).mp (min_le_right 1 (c/(4*√n)))
    nlinarith only [h]
  have h₁ : 4*a ≤ c/√n := (le_div_iff₀ (sqrt_pos.mpr hn)).mpr ha₂
  have h₂ : a^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (add_nonneg one_pos.le ha.le)]
  have h₃ := mul_le_mul_of_nonneg_right h₁ ha.le
  have h₄ : ρ^2 ≤ a^2 := by
    rw [pow_two]
    exact mul_le_of_le_one_right hρ.le h₂
  refine ⟨ρ,hρ,?_⟩
  rw [Real.sqrt_div hρ.le,show √ρ = a from Real.sqrt_sq ha.le]
  calc
    _ ≤ 4*a^2 := mul_le_mul_of_nonneg_left h₄ (by norm_num)
    _ = 4*a*a := by ring
    _ ≤ c/√n*a := h₃
    _ = _ := by ring

/-- Uniform rank descent on an interval whose radius has the natural
one-third rank scale. The radius and height coefficients can depend on
the requested exceptional probability. -/
theorem eventually_measureReal_kpzRestoredRankHighWindow_growing_lt
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hStationary : ∀ a : ℝ, μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0))
    (hOrdered : ∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hLog : ∃ L : ℝ, 0 < L ∧ ∀ᵐ f ∂μ.toMeasure, ∃ D : ℝ, 0 ≤ D ∧
      ∀ x : ℝ, |f 0 x+x^2| ≤ D+L*log (2+|x|)) {p : ℝ} (hp : 0 < p) :
    ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop,
      μ.toMeasure.real {f | ∃ x ∈ Icc (-η*((m:ℝ)+1)^(1/3:ℝ)) (η*((m:ℝ)+1)^(1/3:ℝ)),
        -κ*((m:ℝ)+1)^(2/3:ℝ) < f (m+1) x+x^2} < p := by
  obtain ⟨c,hc,q,hq,_,hTwo⟩ := exists_kpzRestoredRankHighWindows_bound_of_hardGibbs μ hOrdered hGibbs
  obtain ⟨n,hn⟩ := exists_nat_gt (2/p^2)
  have hn₀ : 0 < (n:ℝ) := (by positivity : 0 ≤ 2/p^2).trans_lt hn
  have hn' : 2 < (n:ℝ)*p^2 := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hn
  obtain ⟨ρ,hρ,hρc⟩ := radius_coefficient hc (show 0 < 2*(n:ℝ) by positivity)
  let κ := ρ^2
  have hκ : 0 < κ := sq_pos_of_pos hρ
  let η := ρ/(8*(n:ℝ))
  have hη : 0 < η := div_pos hρ (by positivity)
  let ε := q*ENNReal.ofReal (p^2/2)
  have hε : 0 < ε := ENNReal.mul_pos hq.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hTop := (tendsto_measure_kpzRestoredTopHighWindow_of_logEnvelope μ hLog hρ.le hκ).eventually_lt_const hε
  refine ⟨η,hη,κ,hκ,?_⟩
  filter_upwards [hTwo,hTop] with m hm hTopm
  let M : ℝ := (m:ℝ)+1
  let W := M^(2/3:ℝ)
  let R := M^(1/3:ℝ)
  let D := ρ*R
  let w := D/(2*(n:ℝ))
  let b := -κ*W
  let K := κ*W
  have hM : 0 < M := by unfold M; positivity
  have hW : 0 < W := rpow_pos_of_pos hM _
  have hR : 0 < R := rpow_pos_of_pos hM _
  have hw : 0 < w := div_pos (mul_pos hρ hR) (by positivity)
  have hD : D^2 = κ*W := by
    unfold D κ R W
    rw [mul_pow,← rpow_mul_natCast hM.le]
    norm_num
  have hs : √(w*M) = √(ρ/(2*(n:ℝ)))*W := by
    have hr : w*M = (ρ/(2*(n:ℝ)))*W^2 := by
      unfold w D R W
      rw [← rpow_mul_natCast hM.le,show (2/3:ℝ)*↑(2:ℕ) = (1/3:ℝ)+1 by norm_num,
        rpow_add hM,rpow_one]
      ring
    rw [hr,Real.sqrt_mul (by positivity : 0 ≤ ρ/(2*(n:ℝ))) _,Real.sqrt_sq hW.le]
  have hLift : K < b-D^2+c*√(w*M) := by
    have hh := mul_le_mul_of_nonneg_right hρc hW.le
    have hp : 0 < κ*W := mul_pos hκ hW
    rw [hD,hs]
    change κ*W < -κ*W-κ*W+c*(√(ρ/(2*(n:ℝ)))*W)
    nlinarith only [hh,hp]
  have hBase : μ.toMeasure.real (kpzRestoredRankHighWindow (m+1) b 0 w) < p := by
    by_contra! hBase
    let l (i : Fin n) := 2*w*(i.val:ℝ)
    let r (i : Fin n) := l i+w
    let A (i : Fin n) := kpzRestoredRankHighWindow (m+1) b (l i) (r i)
    have hA (i : Fin n) : p ≤ μ.toMeasure.real (A i) := by
      have he := measure_kpzRestoredRankHighWindow_translate μ hStationary (m+1) b 0 w (l i)
      rw [zero_add,add_comm w] at he
      change p ≤ (μ.toMeasure (kpzRestoredRankHighWindow (m+1) b (l i) (l i+w))).toReal
      rwa [he]
    obtain ⟨i,j,hij,hBoth⟩ := exists_fin_pair_measureReal_inter_ge_of_marginal_ge μ.toMeasure hp hn'
      A (fun i ↦ measurableSet_kpzRestoredRankHighWindow _ _ _ _) hA
    have hl : 0 ≤ l i := by unfold l; positivity
    have hr : r j ≤ D := by
      have hJ : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
      have he : (2*(n:ℝ))*w = D := by unfold w; exact mul_div_cancel₀ _ (by positivity)
      unfold r l
      nlinarith only [mul_le_mul_of_nonneg_left hJ hw.le,he,hw]
    have hgap : w ≤ l j-r i := by
      have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
      unfold l r
      nlinarith only [mul_le_mul_of_nonneg_left hi hw.le]
    have hBoth' : ENNReal.ofReal (p^2/2) ≤ μ.toMeasure (A i ∩ A j) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hBoth
    have hu := hm b K D (l i) (r i) (l j) (r j) w hl hr hgap hw hLift
    exact hTopm.not_ge ((mul_le_mul_of_nonneg_left hBoth' (by positivity : 0 ≤ q)).trans hu)
  have hwR : η*R = w/4 := by unfold η w D; ring
  refine (measureReal_mono (s₂ := kpzRestoredRankHighWindow (m+1) b (0+(-w/2)) (w+(-w/2))) ?_).trans_lt ?_
  · rintro f ⟨x,hx,hb⟩
    change x ∈ Icc (-η*R) (η*R) at hx
    rw [neg_mul,hwR] at hx
    exact ⟨x,⟨by linarith [hx.1],by linarith [hx.2]⟩,hb⟩
  · change (μ.toMeasure (kpzRestoredRankHighWindow (m+1) b (0+(-w/2)) (w+(-w/2)))).toReal < p
    rw [measure_kpzRestoredRankHighWindow_translate μ hStationary]
    exact hBase

/-- The actual ranked SHE clusters satisfy the growing-window upper envelope. -/
theorem eventually_measureReal_oyLargeDurationRankedCluster_rank_high_growing_window_lt
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) {p : ℝ} (hp : 0 < p) :
    ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop,
      μ.toMeasure.real {f | ∃ x ∈ Icc (-η*((m:ℝ)+1)^(1/3:ℝ)) (η*((m:ℝ)+1)^(1/3:ℝ)),
        -κ*((m:ℝ)+1)^(2/3:ℝ) < f (m+1) x+x^2} < p := by
  obtain ⟨hOrdered,hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  exact eventually_measureReal_kpzRestoredRankHighWindow_growing_lt μ
    (map_oyLargeDurationRankedProbabilityLaw_cluster_spatial_shift τ hτ G hμ) hOrdered hGibbs
    (ae_oyLargeDurationRankedProbabilityLaw_cluster_top_logEnvelope F mF τ hτ hScale G hμ) hp

/-- The lower exterior of every actual ranked cluster tends to minus
infinity locally uniformly on one common full-measure event. -/
theorem ae_oyLargeDurationRankedCluster_rank_descends_locally_uniform
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    ∀ᵐ f ∂μ.toMeasure, ∀ R B : ℝ, ∀ᶠ m : ℕ in atTop,
      ∀ x ∈ Icc (-R) R, f (m+1) x+x^2 ≤ B := by
  let U (j m : ℕ) := kpzRestoredRankHighWindow (m+1) (-(j:ℝ)) (-(j:ℝ)-1) ((j:ℝ)+1)
  have hNull (j : ℕ) : μ.toMeasure (⋂ m, U j m) = 0 := by
    by_contra! h
    let p := μ.toMeasure.real (⋂ m, U j m)
    have hp : 0 < p := ENNReal.toReal_pos h (measure_ne_top _ _)
    obtain ⟨η,hη,κ,hκ,hBound⟩ :=
      eventually_measureReal_oyLargeDurationRankedCluster_rank_high_growing_window_lt F mF τ hτ hScale G hμ hp
    have hR : Tendsto (fun m : ℕ ↦ η*((m:ℝ)+1)^(1/3:ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop hη
    have hB : Tendsto (fun m : ℕ ↦ κ*((m:ℝ)+1)^(2/3:ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop hκ
    obtain ⟨m,hm,hR₀,hB₀⟩ := (hBound.and ((hR.eventually_ge_atTop ((j:ℝ)+1)).and
      (hB.eventually_ge_atTop (j:ℝ)))).exists
    refine hm.not_ge ((measureReal_mono (iInter_subset (U j) m)).trans (measureReal_mono ?_))
    rintro f ⟨x,hx,hb⟩
    exact ⟨x,⟨by linarith [hx.1],by linarith [hx.2]⟩,by linarith⟩
  have ha (j : ℕ) : ∀ᵐ f ∂μ.toMeasure, ∃ m, f ∉ U j m := by
    rw [ae_iff]
    simpa only [not_exists,not_not,← mem_iInter,Set.ofPred_mem_eq] using hNull j
  obtain ⟨hOrdered,_⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  filter_upwards [ae_all_iff.mpr ha,hOrdered] with f hf hOrd
  intro R B
  obtain ⟨j,hj⟩ := exists_nat_gt (max R (-B))
  obtain ⟨m₀,hm₀⟩ := hf j
  filter_upwards [eventually_ge_atTop m₀] with m hm
  intro x hx
  have hX : x ∈ Ioo (-(j:ℝ)-1) ((j:ℝ)+1) := by
    have hJ := (le_max_left R (-B)).trans_lt hj
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h₀ : f (m₀+1) x+x^2 ≤ -(j:ℝ) := le_of_not_gt fun hb ↦ hm₀ ⟨x,hX,hb⟩
  have hm₀' : m₀+1 ≤ m+1 := Nat.succ_le_succ hm
  have h₁ := add_le_add_left ((hOrd x).antitone hm₀') (x^2)
  have hJ : -(j:ℝ) ≤ B := by linarith [(le_max_right R (-B)).trans_lt hj]
  exact h₁.trans (h₀.trans hJ)

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.WalkKernelLimit
import HalfSpaceKPZ.Polymer.WalkKernelBounds
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Control of short time gaps and fixed-order walk kernel convergence -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private def timesWithEndpoints {k : ℕ} (start finish : ℝ) (u : Fin k → ℝ) :
    Fin (k + 2) → ℝ :=
  Fin.cons start (Fin.snoc (α := fun _ ↦ ℝ) u finish)

private theorem separatedWalkTimes_of_adjacent {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {a b : ℝ × ℝ} {z : Fin k → ℝ × ℝ}
    (h : ∀ e : Fin (k + 1),
      timesWithEndpoints a.2 b.2 (fun j ↦ (z j).2) e.castSucc + δ ≤
        timesWithEndpoints a.2 b.2 (fun j ↦ (z j).2) e.succ) :
    separatedWalkTimes δ a b z := by
  let U := timesWithEndpoints a.2 b.2 (fun j ↦ (z j).2)
  have hmono : Monotone (fun i : Fin (k + 2) ↦ U i - δ * i.val) :=
    Fin.monotone_iff_le_succ.2 fun e ↦ by
      have he := h e
      change U e.castSucc - δ * (e.val : ℝ) ≤ U e.succ - δ * ((e.val + 1 : ℕ) : ℝ)
      push_cast
      linarith
  have hlt (i j : Fin (k + 2)) (hij : i < j) : U i + δ ≤ U j := by
    have hji : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith [hmono hij.le, mul_le_mul_of_nonneg_left hji hδ]
  have hzero : U 0 = a.2 := by simp [U, timesWithEndpoints]
  have hlast : U (Fin.last (k + 1)) = b.2 := by simp [U, timesWithEndpoints, ← Fin.succ_last]
  have hinner (i : Fin k) : U i.castSucc.succ = (z i).2 := by simp [U, timesWithEndpoints]
  unfold separatedWalkTimes
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hzero, hlast] using hlt 0 (Fin.last (k + 1)) (by change 0 < k + 1; omega)
  · intro i
    refine ⟨?_, ?_⟩
    · simpa only [hzero, hinner] using hlt 0 i.castSucc.succ (Fin.succ_pos _)
    · simpa only [hinner, hlast] using
        hlt i.castSucc.succ (Fin.last (k + 1)) (by rw [← Fin.succ_last]; exact Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last _))
  · intro i j hij
    simpa only [hinner] using hlt i.castSucc.succ j.castSucc.succ
      (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))

private theorem exists_markGap_le_of_not_separated {N k : ℕ} (hN : 0 < N)
    {kind : WalkKind} {p q : Site} (hpq : time p ≤ time q) {v : Fin k → Site}
    (hv : v ∈ walkKernelTuples kind p q k)
    {a b : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : |(scaledWalkSite N p).2 - a.2| ≤ δ)
    (hb : |(scaledWalkSite N q).2 - b.2| ≤ δ)
    (hmesh : 1 / (N : ℝ) ≤ δ)
    {x : Fin k → ℝ × ℝ} (hx : x ∈ productNoiseCell N v)
    (hbad : ¬ separatedWalkTimes δ a b (fun i ↦ (x i).swap)) :
    ∃ e : Fin (k + 1), markGap (time p) (time q) v e ≤ ⌈3 * δ * (N : ℝ)⌉₊ := by
  classical
  let D := markTimes (time p) (time q) v
  let U := timesWithEndpoints a.2 b.2 (fun j ↦ (x j).1)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hclose (i : Fin (k + 2)) : |(D i : ℝ) / N - U i| ≤ δ := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [D, U, markTimes, timesWithEndpoints, Fin.cons_zero, scaledWalkSite] using ha
    · induction j using Fin.lastCases with
      | last => simpa only [D, U, markTimes, timesWithEndpoints, Fin.cons_succ, Fin.snoc_last, scaledWalkSite] using hb
      | cast j =>
        have hj := (abs_scaled_time_error_mem_cell (hx j (mem_univ j))).trans hmesh
        simpa only [D, U, markTimes, timesWithEndpoints, Fin.cons_succ, Fin.snoc_castSucc, scaledWalkSite] using hj
  have hbad' : ¬ ∀ e : Fin (k + 1), U e.castSucc + δ ≤ U e.succ :=
    fun h ↦ hbad (separatedWalkTimes_of_adjacent hδ.le h)
  obtain ⟨e, he⟩ := not_forall.mp hbad'
  have hmono := markTimes_mono_adjacent hpq (mem_walkKernelTuples.1 hv).2.1
    (fun j ↦ ⟨((mem_walkKernelTuples.1 hv).2.2 j).1, ((mem_walkKernelTuples.1 hv).2.2 j).2.1⟩) e
  have hgap : ((markGap (time p) (time q) v e : ℕ) : ℝ) = (D e.succ : ℝ) - (D e.castSucc : ℝ) := by
    have hcast : (markGap (time p) (time q) v e : ℤ) = D e.succ - D e.castSucc :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hmono)
    exact_mod_cast hcast
  have hle : ((markGap (time p) (time q) v e : ℕ) : ℝ) ≤ 3 * δ * N := by
    apply (div_le_iff₀ hN').1
    rw [hgap, sub_div]
    have h₁ := (abs_le.mp (hclose e.castSucc)).1
    have h₂ := (abs_le.mp (hclose e.succ)).2
    linarith [lt_of_not_ge he]
  exact ⟨e, by exact_mod_cast hle.trans (Nat.le_ceil _)⟩

private theorem tendsto_scaled_stepCount {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b)) :
    Tendsto (fun N ↦ (stepCount (p N) (q N) : ℝ) / N) atTop (𝓝 (b.2 - a.2)) ∧
      ∀ᶠ N in atTop, time (p N) ≤ time (q N) := by
  have hdiff : Tendsto (fun N ↦ (scaledWalkSite N (q N)).2 - (scaledWalkSite N (p N)).2)
      atTop (𝓝 (b.2 - a.2)) := ((continuous_snd.tendsto b).comp hq).sub ((continuous_snd.tendsto a).comp hp)
  have hdpos : ∀ᶠ N in atTop, 0 < (scaledWalkSite N (q N)).2 - (scaledWalkSite N (p N)).2 :=
    hdiff (Ioi_mem_nhds (sub_pos.mpr hab))
  have htime : ∀ᶠ N in atTop, time (p N) ≤ time (q N) := by
    filter_upwards [hdpos, eventually_gt_atTop (0 : ℕ)] with N hN hpos
    have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
    change 0 < (time (q N) : ℝ) / N - (time (p N) : ℝ) / N at hN
    rw [← sub_div] at hN
    exact_mod_cast (sub_pos.mp ((div_pos_iff_of_pos_right hpos').1 hN)).le
  refine ⟨hdiff.congr' ?_, htime⟩
  filter_upwards [htime] with N hN
  have hcast : (stepCount (p N) (q N) : ℤ) = time (q N) - time (p N) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hN)
  change (time (q N) : ℝ) / N - (time (p N) : ℝ) / N = _
  rw [← sub_div, show (stepCount (p N) (q N) : ℝ) = (time (q N) : ℝ) - time (p N) by exact_mod_cast hcast]

private theorem eventually_abs_scaled_time_sub_le {p : ℕ → Site} {a : ℝ × ℝ}
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, |(scaledWalkSite N (p N)).2 - a.2| ≤ δ := by
  have h := ((continuous_snd.tendsto a).comp hp).sub (tendsto_const_nhds (x := a.2))
  rw [sub_self] at h
  exact h.abs.eventually_le_const (by simpa using hδ)

private theorem eventually_integral_sq_walkCellKernel_shortTimes_le {k : ℕ} (hk : 0 < k)
    (kind : WalkKind) (α : ℝ) {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b)) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → (4 * δ) * (k + 1 : ℝ) < (b.2 - a.2) / 2 →
      ∀ᶠ N in atTop, (∫ z in {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z}ᶜ,
        walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k (fun i ↦ (z i).swap) ^ 2) ≤ B * sqrt δ := by
  let L := b.2 - a.2
  let A := α - 1 / 2
  obtain ⟨C, hC, hshort⟩ := sum_walkTupleKernel_sq_shortGap_le A
    (t := L / 2) (T := 2 * L) (by unfold L; linarith) (by unfold L; linarith) hk
  refine ⟨(k + 1 : ℝ) * C * 3, by positivity, fun δ hδ hδk ↦ ?_⟩
  obtain ⟨hℓ, htime⟩ := tendsto_scaled_stepCount hab hp hq
  have hLo' : ∀ᶠ N in atTop, L / 2 < (stepCount (p N) (q N) : ℝ) / N :=
    hℓ (Ioi_mem_nhds (by unfold L; linarith))
  have hLo : ∀ᶠ N in atTop, L / 2 ≤ (stepCount (p N) (q N) : ℝ) / N :=
    hLo'.mono fun _ h ↦ h.le
  have hHi : ∀ᶠ N in atTop, (stepCount (p N) (q N) : ℝ) / N ≤ 2 * L :=
    hℓ.eventually_le_const (by unfold L; linarith)
  have hsmall : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ≤ δ :=
    (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)).eventually_le_const (by simpa using hδ)
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * |A| ≤ sqrt N :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hLo, hHi, htime, hsmall, hlarge, eventually_gt_atTop (0 : ℕ),
    eventually_abs_scaled_time_sub_le hp hδ, eventually_abs_scaled_time_sub_le hq hδ]
    with N hNLo hNHi hpq hmesh hNA hN hpa hqb
  let r : ℕ := ⌈3 * δ * (N : ℝ)⌉₊
  let S := walkKernelTuples kind (p N) (q N) k
  let V := S.filter (fun v ↦ ∃ e : Fin (k + 1), markGap (time (p N)) (time (q N)) v e ≤ r)
  let E := {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z}ᶜ
  let σ : (Fin k → ℝ × ℝ) ≃ᵐ (Fin k → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ ↦ MeasurableEquiv.prodComm)
  let F := walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
  have hE : MeasurableSet E := (measurableSet_separatedWalkTimes δ a b).compl
  have hmeas : MeasurePreserving σ volume volume := measurePreserving_swapNoiseCoordinates k
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (r : ℝ) / N ≤ 4 * δ := by
    have ht := (Nat.ceil_lt_add_one (show 0 ≤ 3 * δ * (N : ℝ) by positivity)).le
    calc
      _ ≤ (3 * δ * N + 1) / N := div_le_div_of_nonneg_right ht hN'.le
      _ = 3 * δ + 1 / N := by field_simp
      _ ≤ _ := by linarith
  have hrℓ : (k + 1) * r < stepCount (p N) (q N) := by
    have ht₀ : (k + 1 : ℝ) * ((r : ℝ) / N) < (stepCount (p N) (q N) : ℝ) / N := by
      have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (k + 1 : ℝ) by positivity)
      exact (hh.trans_lt (by simpa only [mul_comm] using hδk)).trans_le hNLo
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hN'] at ht₀
    exact_mod_cast ht₀
  have hV : V ⊆ S := Finset.filter_subset _ _
  have hcover : ∀ v ∈ S, ∀ z ∈ σ ⁻¹' E, z ∈ productNoiseCell N v → v ∈ V := by
    intro v hv z hz hcell
    exact Finset.mem_filter.mpr ⟨hv, exists_markGap_le_of_not_separated hN hpq hv hδ hpa hqb hmesh hcell hz⟩
  have hswap :
      (∫ z in E, F (σ z) ^ 2) = ∫ z in σ ⁻¹' E, F z ^ 2 := by
    rw [← integral_indicator hE, ← integral_indicator (σ.measurable hE)]
    have eq : E.indicator (fun z ↦ F (σ z) ^ 2) =
        (fun z ↦ (σ ⁻¹' E).indicator (fun x ↦ F x ^ 2) (σ z)) := by
      funext z
      have hinv : σ (σ z) = z := by funext i; exact Prod.swap_swap _
      by_cases hz : z ∈ E
      · have hs : σ z ∈ σ ⁻¹' E := by change σ (σ z) ∈ E; simpa only [hinv] using hz
        rw [indicator_of_mem hz, indicator_of_mem hs]
      · have hs : σ z ∉ σ ⁻¹' E := by change σ (σ z) ∉ E; simpa only [hinv] using hz
        rw [indicator_of_notMem hz, indicator_of_notMem hs]
    rw [eq]
    exact hmeas.integral_comp' _
  let f (v : Fin k → Site) := ((noiseCellCoefficient N) ^ k * walkTupleKernel N kind
    (walkDiffusiveTilt α N) (p N) (q N) v) ^ 2
  have hfsum (e : Fin (k + 1)) : (∑ v ∈ S.filter (fun v ↦ markGap (time (p N)) (time (q N)) v e ≤ r), f v) ≤
      C * ((sqrt (N : ℝ))⁻¹ + sqrt ((r : ℝ) / N)) :=
    hshort N hN hNA kind (p N) (q N) hpq ((le_div_iff₀ hN').1 hNLo)
      ((div_le_iff₀ hN').1 hNHi) e r hrℓ
  have hroot : (sqrt (N : ℝ))⁻¹ + sqrt ((r : ℝ) / N) ≤ 3 * sqrt δ := by
    have h₁ : (sqrt (N : ℝ))⁻¹ ≤ sqrt δ := by
      simpa only [one_div, sqrt_inv] using sqrt_le_sqrt hmesh
    have h₂ := sqrt_le_sqrt hr
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]] at h₂
    linarith
  change (∫ z in E, F (σ z) ^ 2) ≤ _
  rw [hswap]
  calc
    _ ≤ ∑ v ∈ V, f v := integral_sq_walkCellKernel_le_sum hN kind _ _ _ V hV
      (σ.measurable hE) hcover
    _ ≤ ∑ v ∈ S, ∑ e : Fin (k + 1), if markGap (time (p N)) (time (q N)) v e ≤ r then f v else 0 := by
      classical
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      by_cases h : ∃ e : Fin (k + 1), markGap (time (p N)) (time (q N)) v e ≤ r
      · obtain ⟨e, he⟩ := h
        rw [ite_eq_left ⟨e, he⟩]
        simpa only [ite_eq_left he] using
          (Finset.single_le_sum (f := fun j : Fin (k + 1) ↦
            if markGap (time (p N)) (time (q N)) v j ≤ r then f v else 0)
            (fun j _ ↦ by split_ifs <;> first | exact sq_nonneg _ | exact le_rfl) (Finset.mem_univ e))
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
    _ = ∑ e : Fin (k + 1), ∑ v ∈ S.filter (fun v ↦ markGap (time (p N)) (time (q N)) v e ≤ r), f v := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _e : Fin (k + 1), C * ((sqrt (N : ℝ))⁻¹ + sqrt ((r : ℝ) / N)) :=
      Finset.sum_le_sum fun e _ ↦ hfsum e
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ ((k : ℝ) + 1) * C by positivity)]

/-- The continuum squared chain places vanishing mass on short time gaps. -/
theorem tendsto_setIntegral_sq_kernelChain_compl_separatedTimes {k : ℕ} {a b : ℝ × ℝ}
    {p : ℝ → ℝ → ℝ → ℝ} (H : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    Tendsto (fun δ : ℝ ↦ ∫ z in {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z}ᶜ,
      kernelChain p k a b z ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S (δ : ℝ) := {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z}
  let K := kernelChain p k a b
  have hK : Integrable (fun z ↦ K z ^ (2 : ℕ)) volume :=
    (memLp_kernelChain_of_gaussianKernelBound H hab k).integrable_sq
  have hmeas (δ : ℝ) : MeasurableSet (S δ)ᶜ := (measurableSet_separatedWalkTimes δ a b).compl
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ≤ ε := by
    have h : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < ε := Iio_mem_nhds hε
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
  have hpoint (z : Fin k → ℝ × ℝ) : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (S δ)ᶜ.indicator (fun w ↦ K w ^ (2 : ℕ)) z = 0 := by
    by_cases hz : K z = 0
    · exact Eventually.of_forall fun _ ↦ by simp [hz]
    · obtain ⟨hmono, hwin⟩ := kernelChain_nonzero_timeOrder hz
      have h₁ := hsmall (sub_pos.mpr hab)
      have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ ≤ (z i).2 - a.2 ∧ δ ≤ b.2 - (z i).2 :=
        eventually_all.mpr fun i ↦ (hsmall (sub_pos.mpr (hwin i).1)).and (hsmall (sub_pos.mpr (hwin i).2))
      have h₃ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ⦃i j⦄, i < j → δ ≤ (z j).2 - (z i).2 := by
        refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
        by_cases hij : i < j
        · exact (hsmall (sub_pos.mpr (hmono hij))).mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ h ↦ (hij h).elim
      filter_upwards [h₁, h₂, h₃] with δ h₁ h₂ h₃
      have hs : separatedWalkTimes δ a b z :=
        ⟨by linarith, fun i ↦ ⟨by linarith [(h₂ i).1], by linarith [(h₂ i).2]⟩,
          fun i j hij ↦ by linarith [h₃ hij]⟩
      have hzout : z ∉ (S δ)ᶜ := notMem_compl_iff.mpr hs
      exact indicator_of_notMem hzout _
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Fin k → ℝ × ℝ))) (l := 𝓝[>] (0 : ℝ))
    (F := fun δ ↦ (S δ)ᶜ.indicator (fun w ↦ K w ^ (2 : ℕ))) (f := fun _ ↦ (0 : ℝ))
    (fun z ↦ K z ^ (2 : ℕ))
    (Eventually.of_forall fun δ ↦ hK.aestronglyMeasurable.indicator (hmeas δ))
    (Eventually.of_forall fun δ ↦ ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ (S δ)ᶜ
      · rw [indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hz, norm_zero]; exact sq_nonneg _)
    hK (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ((hpoint z).mono fun _ h ↦ h.symm))
  have hI : ∀ δ, (∫ z, (S δ)ᶜ.indicator (fun w ↦ K w ^ (2 : ℕ)) z) =
      ∫ z in (S δ)ᶜ, K z ^ (2 : ℕ) := fun δ ↦ integral_indicator (hmeas δ)
  simpa only [hI, integral_zero, S, K] using hDCT

/-- The discrete kernels of (2.17) converge in squared integral to the
continuum chain at every fixed chaos order, including the deterministic leg. -/
theorem tendsto_integral_sq_sub_walkCellKernel {k : ℕ}
    (kind : WalkKind) (α : ℝ) {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    (ha : walkSpatialDomain kind a.1) (hb : walkSpatialDomain kind b.1)
    (hclosed : ∀ᶠ N in atTop,
      walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N)))
    (H : GaussianKernelBound (walkContinuumKernel kind α) (b.2 - a.2)) :
    Tendsto (fun N ↦ ∫ z, (walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
      (fun i ↦ (z i).swap) - kernelChain (walkContinuumKernel kind α) k a b z) ^ 2) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst k
    let δ := (b.2 - a.2) / 2
    have hδ : 0 < δ := by unfold δ; linarith
    have huniv : {z : Fin 0 → ℝ × ℝ | separatedWalkTimes δ a b z} = univ := by
      ext z
      change separatedWalkTimes δ a b z ↔ True
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨by unfold δ; linarith, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
    simpa only [huniv, Measure.restrict_univ] using
      tendsto_setIntegral_sq_sub_walkCellKernel_on_separatedTimes (k := 0) kind α hab hp hq ha hb hclosed H hδ
  let F (N : ℕ) (z : Fin k → ℝ × ℝ) :=
    walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k (fun i ↦ (z i).swap)
  let K := kernelChain (walkContinuumKernel kind α) k a b
  let L := b.2 - a.2
  have hL : 0 < L := sub_pos.mpr hab
  have hK := memLp_kernelChain_of_gaussianKernelBound H hab k
  obtain ⟨B, hB, hshort⟩ := eventually_integral_sq_walkCellKernel_shortTimes_le (Nat.pos_of_ne_zero hk)
    kind α hab hp hq
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hcont :=
    (tendsto_setIntegral_sq_kernelChain_compl_separatedTimes (k := k) H hab).eventually_le_const
      (show 0 < ε / 8 by positivity)
  have hδs : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < L / (8 * ((k : ℝ) + 1)) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show 0 < L / (8 * ((k : ℝ) + 1)) by positivity))
  have hδt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), B * sqrt δ ≤ ε / 8 := by
    have h : Tendsto (fun δ : ℝ ↦ B * sqrt δ) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h₀ := (continuous_sqrt.tendsto (0 : ℝ)).const_mul B
      simpa only [sqrt_zero, mul_zero] using h₀
    exact (h.eventually_le_const (by positivity : 0 < ε / 8)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδs, hδt, hKtail⟩ :=
    (eventually_mem_nhdsWithin.and (hδs.and (hδt.and hcont))).exists
  change 0 < δ at hδ
  have hgap : (4 * δ) * (k + 1 : ℝ) < L / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 8 * ((k : ℝ) + 1))).1 hδs
    nlinarith
  let E := {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z}
  have hE : MeasurableSet E := measurableSet_separatedWalkTimes δ a b
  have hlocal := (tendsto_setIntegral_sq_sub_walkCellKernel_on_separatedTimes
    (k := k) kind α hab hp hq ha hb hclosed H hδ).eventually_le_const (show 0 < ε / 4 by positivity)
  filter_upwards [hlocal, hshort δ hδ hgap, eventually_gt_atTop (0 : ℕ)] with N hloc htail hN
  have hF : MemLp (F N) 2 volume :=
    (memLp_walkCellKernel hN kind _ _ _ _).comp_measurePreserving (measurePreserving_swapNoiseCoordinates k)
  have hI : Integrable (fun z ↦ (F N z - K z) ^ (2 : ℕ)) volume := (hF.sub hK).integrable_sq
  have hcompl : (∫ z in Eᶜ, (F N z - K z) ^ 2) ≤
      2 * (∫ z in Eᶜ, F N z ^ 2) + 2 * ∫ z in Eᶜ, K z ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (hF.integrable_sq.integrableOn.const_mul _) (hK.integrable_sq.integrableOn.const_mul _)]
    exact integral_mono hI.integrableOn
      ((hF.integrable_sq.integrableOn.const_mul _).add (hK.integrable_sq.integrableOn.const_mul _))
      (fun z ↦ by nlinarith [sq_nonneg (F N z + K z)])
  change dist (∫ z, (F N z - K z) ^ 2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z ↦ sq_nonneg _),
    ← integral_add_compl hE hI]
  linarith

/-- Fixed-order convergence in the common ordered Wiener test space. -/
theorem tendsto_walkOrderedWienerKernel {k : ℕ} (kind : WalkKind) (α : ℝ)
    {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    (ha : walkSpatialDomain kind a.1) (hb : walkSpatialDomain kind b.1)
    (hclosed : ∀ᶠ N in atTop,
      walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N)))
    (H : GaussianKernelBound (walkContinuumKernel kind α) (b.2 - a.2)) :
    Tendsto (fun N ↦ walkOrderedWienerKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k)
      atTop (𝓝 (kernelChainTest H hab k)) := by
  let F (N : ℕ) := walkOrderedWienerKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
  let K := kernelChainTest H hab k
  have hsq : ∀ᶠ N in atTop, ‖F N - K‖ ^ 2 =
      ∫ z, (walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
        (fun i ↦ (z i).swap) - kernelChain (walkContinuumKernel kind α) k a b z) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hval := (measurePreserving_swapNoiseCoordinates k).quasiMeasurePreserving.ae_eq_comp
      (orderedKernelOnCells_walkOrderedWienerKernel hN kind (walkDiffusiveTilt α N) (p N) (q N) k)
    have hker := coeFn_kernelChainTest H hab k
    change ‖(F N).val - K.val‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hval, hker, Lp.coeFn_sub (F N).val K.val] with z hF hz hd
    have hF' : (F N).val z = walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
        (fun i ↦ (z i).swap) := by
      simpa only [Function.comp_apply, orderedKernelOnCells, Prod.swap_swap] using hF
    change K.val z = _ at hz
    change ⟪((F N).val - K.val) z, ((F N).val - K.val) z⟫_ℝ = _
    rw [hd, Pi.sub_apply, hF', hz, Real.inner_apply, pow_two]
  have ht := (tendsto_integral_sq_sub_walkCellKernel (k := k) kind α hab hp hq ha hb hclosed H).congr'
    (hsq.mono fun _ h ↦ h.symm)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.1 ht (ε ^ 2) (by positivity)] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hN
  rw [dist_eq_norm]
  exact lt_of_not_ge fun hh ↦ (not_lt_of_ge (pow_le_pow_left₀ hε.le hh 2)) hN

end HalfSpaceKPZ.Polymer

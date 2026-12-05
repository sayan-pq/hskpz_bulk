module

public import HalfSpaceKPZ.Polymer.ACQInitialMixedEnvelope
public import HalfSpaceKPZ.Polymer.ACQSaddleRightLineShift

/-! # The finite residual after removing the right-saddle series tail -/

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- At coincident nodes the initial signed contour coefficients still
vanish above the size of the square. -/
theorem fredholmPlusTerm_initialSplit_eq_zero_of_lt (n k : ℕ)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) (hk : n+1 < k) :
    fredholmPlusTerm volume (initialHomogeneousSplitKernel n γ r) k = 0 := by
  rw [← fredholmPlusTerm_homogeneousCircle_eq_initialSplit n hγ r k]
  exact (squareSpectralLogGammaLaplace_homogeneous_eq_circleFredholm_and_truncates n
    (by linarith : 1 ≤ γ) hr).2 k hk

/-- The sum of the degree-`k` contributions using at least one negative
initial line. Signs are already included in each branch kernel. -/
@[expose] noncomputable def initialMixedFredholmTerm (n k : ℕ) (γ r : ℝ) : ℂ :=
  ∑ e : Fin k → Bool with e ≠ (fun _ ↦ true), (k.factorial:ℂ)⁻¹ *
    ∫ y : Fin k → ℝ,
      (Matrix.of fun i j ↦ initialMellinBranchKernel (n+1) γ r (e j) (y i) (y j)).det

/-- The exact finite degree comparison with the remaining pure-right
series tail shown explicitly. -/
theorem initialSplit_det_sub_right_eq_finite_mixed_sub_tail (n : ℕ) (hd : 4 ≤ n+1)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r)
    (hR : Summable (fun k ↦ fredholmPlusTerm volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)) k)) :
    fredholmPlusDet volume (initialHomogeneousSplitKernel n γ r) -
      fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)) =
      (∑ k ∈ range (n+2), initialMixedFredholmTerm n k γ r) -
        ∑' k, fredholmPlusTerm volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)) (k+(n+2)) := by
  unfold fredholmPlusDet
  rw [tsum_eq_sum (s := range (n+2))
    (fun k hk ↦ fredholmPlusTerm_initialSplit_eq_zero_of_lt n k hγ hr
      (by rw [mem_range,not_lt] at hk; omega)),← hR.sum_add_tsum_nat_add (n+2),
    ← sub_sub,← Finset.sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ ↦ fredholmPlusTerm_initialSplit_sub_right_eq_mixed n k hd hγ r

private theorem tendsto_series_tail_of_eventually_bound {f : ℕ → ℕ → ℂ} {D : ℕ → ℝ}
    (hD : Summable D) (hBound : ∀ᶠ N in atTop, ∀ k, ‖f N k‖ ≤ D k)
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun N ↦ ∑' k, f N (k+a N)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_sum_nat_add D).comp ha)
  filter_upwards [hBound] with N hN
  have hDS : Summable (fun k ↦ D (k+a N)) := (summable_nat_add_iff _).2 hD
  have hfS : Summable (fun k ↦ ‖f N (k+a N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ hN _) hDS
  exact (norm_tsum_le_tsum_norm hfS).trans (Summable.tsum_le_tsum (fun _ ↦ hN _) hfS hDS)

/-- The residual estimate with only degrees at most the lattice square
size. The pure-right terms beyond that degree are uniformly negligible. -/
@[expose] def FullOriginSquareFiniteMixedLimit : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ s : ℝ,
    let κ := (t/2)^(1/3:ℝ)
    4 ≤ κ →
      Tendsto (fun N : ℕ ↦
        let n := ⌊t*(N:ℝ)/2⌋.toNat
        let c := latticeTheta N
        let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
        ∑ k ∈ range (n+2), initialMixedFredholmTerm n k (2*c) r) atTop (𝓝 0)

/-- The checked right-saddle bound controls the entire discarded tail, so
the open contour limit is equivalent to a finite signed mixed sum. -/
theorem fullOriginSquareLeftMixedLimit_iff_finite :
    FullOriginSquareLeftMixedLimit ↔ FullOriginSquareFiniteMixedLimit := by
  have hEq (t : ℝ) (ht : 0 < t) (s : ℝ) :
      let κ := (t/2)^(1/3:ℝ)
      4 ≤ κ →
        let n (N : ℕ) := ⌊t*(N:ℝ)/2⌋.toNat
        let c (N : ℕ) := latticeTheta N
        let r (N : ℕ) := exp (t/24-κ*s)*(N:ℝ)^(n N+1)
        let K (N : ℕ) := homogeneousRightMellinKernel (n N+1) (2*c N) (r N) (1/4) (1/4)
        let D (N : ℕ) := fredholmPlusDet volume (initialHomogeneousSplitKernel (n N) (2*c N) (r N)) -
          fredholmPlusDet volume (K N)
        let S (N : ℕ) := ∑ k ∈ range (n N+2), initialMixedFredholmTerm (n N) k (2*c N) (r N)
        (Tendsto D atTop (𝓝 0) ↔ Tendsto S atTop (𝓝 0)) := by
    intro κ hκ n c r K D S
    have hκ₀ : 0 < κ := by linarith
    have htEq : 2*κ^3 = t := by
      unfold κ
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ t/2)]
      norm_num
      ring
    have hScale : Tendsto (fun N : ℕ ↦ t*(N:ℝ)/2) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht).atTop_div_const two_pos
    have hN : Tendsto n atTop atTop := by
      refine tendsto_atTop.2 fun m ↦ ?_
      filter_upwards [hScale.eventually_ge_atTop (m:ℝ)] with N hN
      have hh : (m:ℤ) ≤ ⌊t*(N:ℝ)/2⌋ := Int.le_floor.mpr (by exact_mod_cast hN)
      simpa only [n,Int.toNat_natCast] using Int.toNat_le_toNat hh
    obtain ⟨M,hM,hG⟩ := exists_bound_acqSquareVerticalFredholmTerm hκ₀ s
    have hRight : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ‖fredholmPlusTerm volume (K N) k‖ ≤ M^k/k.factorial := by
      filter_upwards [hG,eventually_integrable_acqSquareLeftWeight (show 0 < 2*κ^3 by positivity),
        hN.eventually_ge_atTop 7,eventually_gt_atTop (0:ℕ)] with N hG' hL hn hN₀ k
      have hD : 8 ≤ ⌊2*κ^3*(N:ℝ)/2⌋.toNat+1 := by rw [htEq]; change 8 ≤ n N+1; omega
      have hS := squareVerticalMellinFredholmTerm_eq_initial_pureRight hN₀ κ s hD k
      dsimp only at hS
      rw [htEq] at hS
      change fredholmPlusTerm volume (squareVerticalMellinKernel κ N s) k =
        fredholmPlusTerm volume (K N) k at hS
      rw [← hS,squareVerticalMellinFredholmTerm_eq_gram hκ₀ N s hL,Complex.norm_real]
      exact hG' k
    let E (N : ℕ) := ∑' k, fredholmPlusTerm volume (K N) (k+(n N+2))
    have hTail : Tendsto E atTop (𝓝 0) :=
      tendsto_series_tail_of_eventually_bound (Real.summable_pow_div_factorial M) hRight
        (tendsto_atTop_mono' atTop (Eventually.of_forall fun N ↦ Nat.le_add_right (n N) 2) hN)
    have hResidual : D =ᶠ[atTop] fun N ↦ S N-E N := by
      filter_upwards [hRight,hN.eventually_ge_atTop 3,eventually_gt_atTop (0:ℕ)] with N hB hn hN₀
      have hr : 0 < r N := by unfold r; positivity
      have hγ : 3/2 ≤ 2*c N := by
        have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN₀
        unfold c latticeTheta
        linarith [one_le_sqrt.mpr hN']
      have hS : Summable (fun k ↦ fredholmPlusTerm volume (K N) k) :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hB (Real.summable_pow_div_factorial M)).of_norm
      exact initialSplit_det_sub_right_eq_finite_mixed_sub_tail (n N) (by omega) hγ hr hS
    constructor
    · intro h
      have h' := (h.congr' hResidual).add hTail
      simpa only [sub_add_cancel,add_zero] using h'
    · intro h
      simpa only [sub_zero] using (h.sub hTail).congr' hResidual.symm
  unfold FullOriginSquareLeftMixedLimit FullOriginSquareFiniteMixedLimit
  exact ⟨fun h t ht s hκ ↦ (hEq t ht s hκ).1 (h t ht s hκ),
    fun h t ht s hκ ↦ (hEq t ht s hκ).2 (h t ht s hκ)⟩

/-- Pointwise cancellation at each fixed degree and a summable bound
for the retained mixed terms suffice to pass to the large-square limit. -/
theorem fullOriginSquareFiniteMixedLimit_of_summable_bound
    (h : ∀ (t : ℝ), 0 < t → ∀ s : ℝ,
      let κ := (t/2)^(1/3:ℝ)
      4 ≤ κ →
        let n (N : ℕ) := ⌊t*(N:ℝ)/2⌋.toNat
        let r (N : ℕ) := exp (t/24-κ*s)*(N:ℝ)^(n N+1)
        let K (N k : ℕ) := initialMixedFredholmTerm (n N) k (2*latticeTheta N) (r N)
        (∀ k, Tendsto (fun N ↦ K N k) atTop (𝓝 0)) ∧
        ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ Summable B ∧
          ∀ᶠ N in atTop, ∀ k < n N+2, ‖K N k‖ ≤ B k) :
    FullOriginSquareFiniteMixedLimit := by
  intro t ht s κ hκ
  let n (N : ℕ) := ⌊t*(N:ℝ)/2⌋.toNat
  let r (N : ℕ) := exp (t/24-κ*s)*(N:ℝ)^(n N+1)
  let K (N k : ℕ) := initialMixedFredholmTerm (n N) k (2*latticeTheta N) (r N)
  obtain ⟨hK,B,hB₀,hB,hBound⟩ := h t ht s hκ
  let Q (N k : ℕ) := if k < n N+2 then K N k else 0
  have hScale : Tendsto (fun N : ℕ ↦ t*(N:ℝ)/2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht).atTop_div_const two_pos
  have hN : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [hScale.eventually_ge_atTop (m:ℝ)] with N hN
    have hh : (m:ℤ) ≤ ⌊t*(N:ℝ)/2⌋ := Int.le_floor.mpr (by exact_mod_cast hN)
    simpa only [n,Int.toNat_natCast] using Int.toNat_le_toNat hh
  have hQ : Tendsto (fun N ↦ ∑' k, Q N k) atTop (𝓝 0) := by
    have hh : Tendsto (fun N ↦ ∑' k, Q N k) atTop (𝓝 (∑' _ : ℕ, (0:ℂ))) := by
      refine tendsto_tsum_of_dominated_convergence hB ?_ ?_
      · intro k
        refine (hK k).congr' ?_
        filter_upwards [hN.eventually_ge_atTop k] with N hN'
        exact (ite_eq_left (show k < n N+2 by omega)).symm
      · filter_upwards [hBound] with N hBN k
        by_cases hk : k < n N+2
        · simpa only [Q,ite_eq_left hk] using hBN k hk
        · simpa only [Q,ite_eq_right hk,norm_zero] using hB₀ k
    simpa only [tsum_zero] using hh
  refine hQ.congr fun N ↦ ?_
  change (∑' k, Q N k) = ∑ k ∈ range (n N+2), K N k
  rw [tsum_eq_sum (s := range (n N+2)) (fun k hk ↦ by
    simp only [Q,ite_eq_right (fun h ↦ hk (Finset.mem_range.mpr h))])]
  exact sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)

/-- The finite signed mixed estimate suffices for the actual crossover law. -/
theorem fullSHEAiryCrossoverLaw_of_squareFiniteMixedLimit
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) (h : FullOriginSquareFiniteMixedLimit) :
    FullSHEAiryCrossoverLaw F :=
  fullSHEAiryCrossoverLaw_of_squareLeftMixedLimit F (fullOriginSquareLeftMixedLimit_iff_finite.mpr h)

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.OConnellYorConsecutiveCompactPin
public import HalfSpaceKPZ.Polymer.OConnellYorPinnedExponentialOverlap
import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaos
import Mathlib.Topology.Sequences

/-! # Compact-uniform exponential bounds for coalescing clock overlaps -/

noncomputable section

public section

open Filter Function MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A bound that holds along every convergent diffusive grid sequence holds
uniformly on every compact endpoint window. The grid sequence constructed
in the proof agrees with a fixed reference ray off a single subsequence. -/
theorem exists_eventually_oyConsecutivePins_bound_of_tendsto {t : ℝ} (ht : 0 < t) (R : ℝ)
    (F : ℕ → ℕ → ℝ)
    (hSeq : ∀ {k : ℕ → ℕ} {x : ℝ},
      Tendsto (fun N ↦ (k N:ℝ)/N) atTop (𝓝 t) →
      Tendsto (fun N ↦ oyConsecutivePinCenter N t (k N)) atTop (𝓝 x) →
      ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, F N (k N) ≤ E) :
    ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |oyConsecutivePinCenter N t k| ≤ R → F N k ≤ E := by
  classical
  by_contra hNot
  push Not at hNot
  have hPick (j N₀ : ℕ) : ∃ N k : ℕ, N₀ < N ∧ |oyConsecutivePinCenter N t k| ≤ R ∧ (j:ℝ) < F N k := by
    obtain ⟨N,⟨k,hR,hF⟩,hN⟩ := ((hNot (j:ℝ)).and_eventually (eventually_gt_atTop N₀)).exists
    exact ⟨N,k,hN,hR,hF⟩
  choose p w hp hw hF using hPick
  let n : ℕ → ℕ := Nat.rec (p 0 0) fun j N ↦ p (j+1) N
  let k : ℕ → ℕ := Nat.rec (w 0 0) fun j _ ↦ w (j+1) (n j)
  have hn : StrictMono n := strictMono_nat_of_lt_succ fun j ↦ hp (j+1) (n j)
  have hR (j : ℕ) : |oyConsecutivePinCenter (n j) t (k j)| ≤ R := by
    cases j with
    | zero => exact hw 0 0
    | succ j => exact hw (j+1) (n j)
  have hLarge (j : ℕ) : (j:ℝ) < F (n j) (k j) := by
    cases j with
    | zero => exact hF 0 0
    | succ j => exact hF (j+1) (n j)
  let z (j : ℕ) := oyConsecutivePinCenter (n j) t (k j)
  have hz (j : ℕ) : z j ∈ Icc (-R) R := abs_le.mp (hR j)
  obtain ⟨x,_,φ,hφ,hzφ⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).isSeqCompact hz
  let Nsub := n ∘ φ
  let ksub := k ∘ φ
  have hNsub : StrictMono Nsub := hn.comp hφ
  let ref (N : ℕ) := oyDiffusiveCount N 0 0 t (-x)
  let pick (N : ℕ) := if h : N ∈ range Nsub then ksub (Classical.choose h) else ref N
  have hPick_sub (j : ℕ) : pick (Nsub j) = ksub j := by
    have h : Nsub j ∈ range Nsub := mem_range_self j
    simp only [pick,dite_eq_left h]
    congr 1
    exact hNsub.injective (Classical.choose_spec h)
  have hRef : Tendsto (fun N ↦ oyConsecutivePinCenter N t (ref N)) atTop (𝓝 x) := by
    simpa only [ref,oyConsecutivePinCenter,sub_zero,zero_sub,neg_neg] using
      (oyDiffusiveCount_scaling (s := 0) (t := t) (x := 0) (y := -x) ht).2.2
  have hCenter : Tendsto (fun N ↦ oyConsecutivePinCenter N t (pick N)) atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨u,hu⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hzφ ε hε)
    obtain ⟨v,hv⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hRef ε hε)
    refine eventually_atTop.mpr ⟨max (Nsub u) v,?_⟩
    intro N hN
    by_cases hr : N ∈ range Nsub
    · obtain ⟨j,rfl⟩ := hr
      rw [hPick_sub j]
      exact hu j (hNsub.le_iff_le.mp ((le_max_left _ _).trans hN))
    · simp only [pick,dite_eq_right hr]
      exact hv N ((le_max_right _ _).trans hN)
  have hRatio : Tendsto (fun N ↦ (pick N:ℝ)/N) atTop (𝓝 t) := by
    have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hRoot := Real.tendsto_sqrt_atTop.comp hN
    have hInv := tendsto_inv_atTop_zero.comp hRoot
    have h := (hCenter.mul hInv).const_add t
    simp only [mul_zero,add_zero,Function.comp_def] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    unfold oyConsecutivePinCenter
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hN'.le]
    field_simp [hN'.ne']
    ring
  obtain ⟨E,hBound⟩ := hSeq hRatio hCenter
  have hBound' := hNsub.tendsto_atTop.eventually hBound
  have hLarge' : ∀ᶠ j : ℕ in atTop, E < F (Nsub j) (ksub j) := by
    obtain ⟨L,hL⟩ := exists_nat_gt E
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop L)] with j hj
    exact (hL.trans_le (Nat.cast_le.mpr hj)).trans (hLarge (φ j))
  obtain ⟨j,hj,hj'⟩ := (hBound'.and hLarge').exists
  change F (Nsub j) (pick (Nsub j)) ≤ E at hj
  rw [hPick_sub] at hj
  exact hj'.not_ge hj

/-- Uniform exponential moments on a whole compact spatial range can be
obtained from the exact sequencewise consecutive bridge estimate. -/
theorem exists_eventually_integral_exp_oyConsecutiveClockOverlap_le_compact
    {m : ℕ} (hm : 0 < m) {t R : ℝ} (ht : 0 < t) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |oyConsecutivePinCenter N t k| ≤ R →
      let a := oyConsecutiveParticleConfiguration m 0
      let b := oyConsecutiveParticleConfiguration m k
      let μ := oyHistoryClockLaw a b 0 t
      (∫ p, exp (θ*√(N:ℝ)*(∫ v in Ioo 0 t, oyHistoryClockSharedOccupation (p,v))) ∂μ.prod μ) ≤ E := by
  apply exists_eventually_oyConsecutivePins_bound_of_tendsto ht R
  intro k x hk hx
  exact exists_eventually_integral_exp_oyConsecutiveClockOverlap_le hm ht hk hx θ hθ

/-- Diffusively scaled expected shared occupied lines of two independent
consecutive bridge clocks. -/
@[expose] def oyConsecutiveClockMeanSharedOccupation (m N : ℕ) (t : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  let a := oyConsecutiveParticleConfiguration m 0
  let b := oyConsecutiveParticleConfiguration m k
  let μ := oyHistoryClockLaw a b 0 t
  √(N:ℝ) * ∫ p, oyHistoryClockSharedOccupation (p,u) ∂μ.prod μ

/-- The backward one-cut inverse-square-root estimate is uniform over all
coalescing pin locations in a compact window. -/
theorem exists_eventually_oyConsecutiveClockMeanSharedOccupation_le_compact
    {m : ℕ} (hm : 0 < m) {t R : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |oyConsecutivePinCenter N t k| ≤ R →
      ∀ {u : ℝ}, t/2 ≤ u → u < t →
        oyConsecutiveClockMeanSharedOccupation m N t k u ≤ C*(√(t-u))⁻¹ := by
  let f (N k : ℕ) (u : ℝ) := √(t-u)*oyConsecutiveClockMeanSharedOccupation m N t k u
  let U := Ico (t/2) t
  let Z (N k : ℕ) := f N k '' U
  have hU : U.Nonempty := ⟨t/2,le_rfl,half_lt_self ht⟩
  have hZ₀ (N k : ℕ) : (Z N k).Nonempty := hU.image _
  have hZB (N k : ℕ) : BddAbove (Z N k) := by
    refine ⟨√t*(√(N:ℝ)*(m:ℝ)^2),?_⟩
    rintro z ⟨u,hu,rfl⟩
    let a := oyConsecutiveParticleConfiguration m 0
    let b := oyConsecutiveParticleConfiguration m k
    let μ := oyHistoryClockLaw a b 0 t
    have hab (i : Fin m) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
    have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
    have hMean : (∫ p, oyHistoryClockSharedOccupation (p,u) ∂μ.prod μ) ≤ (m:ℝ)^2 := by
      have h := integral_mono_of_nonneg (μ := μ.prod μ)
        (ae_of_all _ fun p ↦ (oyHistoryClockSharedOccupation_nonneg_le (p,u)).1)
        (integrable_const ((m:ℝ)^2))
        (ae_of_all _ fun p ↦ (oyHistoryClockSharedOccupation_nonneg_le (p,u)).2)
      simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] using h
    have hu₀ : 0 ≤ u := (show 0 ≤ t/2 by linarith).trans hu.1
    have hRoot : √(t-u) ≤ √t := sqrt_le_sqrt (sub_le_self _ hu₀)
    change √(t-u)*(√(N:ℝ)*(∫ p, oyHistoryClockSharedOccupation (p,u) ∂μ.prod μ)) ≤ _
    exact mul_le_mul hRoot (mul_le_mul_of_nonneg_left hMean (sqrt_nonneg _))
      (mul_nonneg (sqrt_nonneg _) (integral_nonneg fun p ↦ (oyHistoryClockSharedOccupation_nonneg_le (p,u)).1))
      (sqrt_nonneg _)
  have hUniform : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |oyConsecutivePinCenter N t k| ≤ R → sSup (Z N k) ≤ C := by
    apply exists_eventually_oyConsecutivePins_bound_of_tendsto ht R
    intro k x hk hx
    obtain ⟨C,D,hC,hD,hCuts⟩ := eventually_oyPoissonBridgeCollisionCylinderSum_le hm ht hk hx
    refine ⟨C^2*D,?_⟩
    filter_upwards [hCuts,eventually_gt_atTop (0:ℕ)] with N hCutsN hN
    apply csSup_le (hZ₀ N (k N))
    rintro z ⟨u,hu,rfl⟩
    let a := oyConsecutiveParticleConfiguration m 0
    let b := oyConsecutiveParticleConfiguration m (k N)
    let μ := oyHistoryClockLaw a b 0 t
    let L := k N+(m-1)
    have ha : a ∈ oyBoundedConfigurations m L := mem_oyBoundedConfigurations.mpr (fun i ↦ by
      dsimp [a,L,oyConsecutiveParticleConfiguration]; have := i.isLt; omega)
    have hb : b ∈ oyBoundedConfigurations m L := mem_oyBoundedConfigurations.mpr (fun i ↦ by
      dsimp [b,L,oyConsecutiveParticleConfiguration]; have := i.isLt; omega)
    have hab (i : Fin m) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
    let q : Fin 1 → ℝ := fun _ ↦ u
    have hq : StrictMono q := fun i j hij ↦ False.elim (hij.ne (Subsingleton.elim _ _))
    have hu₀ : 0 ≤ u := (show 0 ≤ t/2 by linarith).trans hu.1
    have hObs := integral_prod_oyHistoryClockSharedOccupation_eq_cylinderSum
      (Nat.cast_pos.mpr hN) ⟨a,ha⟩ ⟨b,hb⟩ hab q hq.monotone ht hu₀ hu.2.le
    simp only [q,Fin.prod_const,Nat.zero_add,pow_one] at hObs
    change (∫ p,oyHistoryClockSharedOccupation (p,u) ∂μ.prod μ) = _ at hObs
    have hBound := (hCutsN ⟨a,ha⟩ ⟨b,hb⟩ rfl rfl 0 q hq).2 hu.1 hu.2
    simp only [q,Fin.prod_univ_zero,mul_one] at hBound
    change √(t-u)*(√(N:ℝ)*(∫ p, oyHistoryClockSharedOccupation (p,u) ∂μ.prod μ)) ≤ _
    rw [hObs]
    calc
      _ ≤ √(t-u)*(√(N:ℝ)*(C^2*(D/√((N:ℝ)*(t-u))))) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg N)]
        field_simp [(sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne', (sqrt_pos.mpr (sub_pos.mpr hu.2)).ne']
  obtain ⟨C,hC⟩ := hUniform
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hC] with N hCN
  intro k hk u hu hu'
  have huU : u ∈ U := ⟨hu,hu'⟩
  have hZu : f N k u ∈ Z N k := Set.mem_image_of_mem (f N k) huU
  have h : f N k u ≤ max C 1 := (le_csSup (hZB N k) hZu).trans ((hCN k hk).trans (le_max_left _ _))
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr hu'))).mpr
  rw [mul_comm]
  exact h

end HalfSpaceKPZ.Polymer

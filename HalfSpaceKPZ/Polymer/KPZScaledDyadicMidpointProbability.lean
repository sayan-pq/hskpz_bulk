module

public import HalfSpaceKPZ.Polymer.KPZScaledBottomRankMidpointTail
public import HalfSpaceKPZ.Polymer.KPZScaledDyadicTentForce
public import HalfSpaceKPZ.Polymer.KPZDyadicMidpointScales

/-! # Global dyadic probability bounds from localized scalar Gibbs redraws -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Bad midpoint deviations at one level of the physical grid. -/
@[expose] def kpzScaledDyadicMidpointBad (m : ℕ) (a : ℝ) (L : ℝ≥0) (D : ℝ) (n : ℕ) :
    Set (ℕ → C(ℝ,ℝ)) :=
  {p | ∃ j : Fin (2^n), kpzDyadicMidpointTolerance L D*((3:ℝ)/4)^n <
    kpzScaledRankMidpointDeviation (m+1) (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n) p}

set_option maxHeartbeats 1000000 in
/-- A level bound on a common capped event. Its force contribution uses
one bound on the *sum* of the expectations over the disjoint cells. -/
theorem measure_kpzScaledDyadicMidpointBad_inter_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m k : ℕ) (a : ℝ) {L : ℝ≥0} (hL : 0 < L)
    {D : ℝ} (hD : 0 < D) (n : ℕ) (c : ℝ≥0) (C : Set (ℕ → C(ℝ,ℝ))) (Q : ℝ≥0∞)
    (hGibbs : ∀ j : Fin (2^n), let a' := kpzDyadicCellStart a L n j.val
      let T := L/(2:ℝ≥0)^n
      let hT : 0 < T := by unfold T; positivity
      let E := oySpatialTopBlockPrefixExterior (m+1) k a' T
      let I := oySpatialTopBlockWindow (m+1) a' T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel (m+1) k a' hT c))
    (hExterior : ∀ j : Fin (2^n), let a' := kpzDyadicCellStart a L n j.val
      let T := L/(2:ℝ≥0)^n
      ∃ S : Set (KPZScaledBottomRankExterior m k a' T), MeasurableSet S ∧
        C = kpzScaledBottomRankExteriorReadout m k a' T ⁻¹' S)
    (hForce : (∑ j : Fin (2^n), ∫⁻ p in C, ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce m k
      (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n) c p|) ∂μ.toMeasure) ≤ Q) :
    μ.toMeasure (C ∩ kpzScaledDyadicMidpointBad m a L D n) ≤
      ENNReal.ofReal ((2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)*((2:ℝ)*(8/9)^8)^n)+
        ENNReal.ofReal (((L:ℝ)/(4*D))*((2:ℝ)/3)^n)*Q := by
  let T : ℝ≥0 := L/(2:ℝ≥0)^n
  let v := kpzDyadicMidpointVariance L n
  let d := kpzDyadicMidpointAllowance D n
  let a' (j : Fin (2^n)) := kpzDyadicCellStart a L n j.val
  let A := 2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ))))
  let B := ENNReal.ofReal ((v:ℝ)/d)
  let U (j : Fin (2^n)) : Set (ℕ → C(ℝ,ℝ)) := {p | p ∈ C ∧
    kpzDyadicMidpointTolerance L D*((3:ℝ)/4)^n < kpzScaledRankMidpointDeviation (m+1) (a' j) T p}
  let F (j : Fin (2^n)) := ∫⁻ p in C, ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce m k (a' j) T c p|) ∂μ.toMeasure
  have hT : 0 < T := by unfold T; positivity
  have hd : 0 < d := kpzDyadicMidpointAllowance_pos hD n
  have hCell (j : Fin (2^n)) : μ.toMeasure (U j) ≤ A+B*F j := by
    obtain ⟨S,mS,hCS⟩ := hExterior j
    have h := measure_kpzScaledBottomRank_midpointDeviation_with_exterior_le μ m k (a' j) hT c
      mS hd.le hd (hGibbs j)
    dsimp only at h
    change C = kpzScaledBottomRankExteriorReadout m k (a' j) T ⁻¹' S at hCS
    rw [← hCS] at h
    have hSub : U j ⊆ {p | p ∈ C ∧
        √2*(d+2*exp (1/2)*√(v:ℝ)+d) ≤ kpzScaledRankMidpointDeviation (m+1) (a' j) T p} :=
      fun _ hp ↦ ⟨hp.1,(kpzDyadicMidpoint_threshold_le L D n).trans hp.2.le⟩
    refine ((measure_mono hSub).trans h).trans ?_
    change A*μ.toMeasure C+B*F j ≤ A+B*F j
    exact add_le_add (mul_le_of_le_one_right' prob_le_one) le_rfl
  have hSub : C ∩ kpzScaledDyadicMidpointBad m a L D n ⊆ ⋃ j, U j := by
    rintro p ⟨hp, j, hj⟩
    exact mem_iUnion.mpr ⟨j,hp,hj⟩
  have hUnion := (measure_mono (μ := μ.toMeasure) hSub).trans (measure_iUnion_le U)
  rw [tsum_fintype] at hUnion
  refine hUnion.trans ((Finset.sum_le_sum fun j _ ↦ hCell j).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  apply add_le_add
  · have hNum := ENNReal.ofReal_le_ofReal (kpzDyadicMidpointGaussian_level_le hL hD n)
    have hRe (x : ℝ) : ENNReal.ofReal ((2:ℝ)^n*(2*exp x)) =
        ((2^n:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (exp x)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n),ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
      norm_num
    rwa [hRe] at hNum
  · rw [show B = ENNReal.ofReal (((L:ℝ)/(4*D))*((2:ℝ)/3)^n) from
      congrArg ENNReal.ofReal (kpzDyadicMidpointVariance_div_allowance L D n)]
    gcongr

/-- Sum over all dyadic scales of the Gaussian and force errors. -/
@[expose] def kpzDyadicMidpointTailMassBudget (L : ℝ≥0) (Q : ℝ≥0∞) (D : ℝ) : ℝ≥0∞ :=
  (1-ENNReal.ofReal (2*((8:ℝ)/9)^8))⁻¹*ENNReal.ofReal (2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)+
    (Q*(1-ENNReal.ofReal ((2:ℝ)/3))⁻¹)*ENNReal.ofReal ((L:ℝ)/(4*D))

theorem tsum_le_kpzDyadicMidpointTailMassBudget {L : ℝ≥0} (hL : 0 < L) {D : ℝ} (hD : 0 < D)
    (Q : ℝ≥0∞) (a : ℕ → ℝ≥0∞)
    (h : ∀ n, a n ≤ ENNReal.ofReal ((2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)*((2:ℝ)*(8/9)^8)^n)+
      ENNReal.ofReal (((L:ℝ)/(4*D))*((2:ℝ)/3)^n)*Q) :
    ∑' n, a n ≤ kpzDyadicMidpointTailMassBudget L Q D := by
  refine (tsum_le_tsum h).trans_eq ?_
  let β := ENNReal.ofReal (2*((8:ℝ)/9)^8)
  let γ := ENNReal.ofReal ((2:ℝ)/3)
  let A := ENNReal.ofReal (2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)
  let B := ENNReal.ofReal ((L:ℝ)/(4*D))
  have hA : 0 ≤ (2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8) := by positivity
  have hB : 0 ≤ (L:ℝ)/(4*D) := by positivity
  have hRewrite (n : ℕ) : ENNReal.ofReal ((2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)*((2:ℝ)*(8/9)^8)^n)+
      ENNReal.ofReal (((L:ℝ)/(4*D))*((2:ℝ)/3)^n)*Q = A*β^n+(Q*B)*γ^n := by
    rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hB,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    change A*β^n+(B*γ^n)*Q = A*β^n+(Q*B)*γ^n
    ac_rfl
  simp_rw [hRewrite]
  rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.tsum_geometric]
  change A*(1-β)⁻¹+(Q*B)*(1-γ)⁻¹ = (1-β)⁻¹*A+(Q*(1-γ)⁻¹)*B
  ac_rfl

theorem tendsto_kpzDyadicMidpointTailMassBudget {L : ℝ≥0} (hL : 0 < L) {Q : ℝ≥0∞}
    (hQ : Q ≠ ∞) : Filter.Tendsto (kpzDyadicMidpointTailMassBudget L Q) Filter.atTop (𝓝 0) := by
  let β := ENNReal.ofReal (2*((8:ℝ)/9)^8)
  let γ := ENNReal.ofReal ((2:ℝ)/3)
  let A (D : ℝ) := 2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8
  let B (D : ℝ) := (L:ℝ)/(4*D)
  have hβ : β < 1 := by unfold β; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hγ : γ < 1 := by unfold γ; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hβFin : (1-β)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hβ).ne'
  have hγFin : (1-γ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hγ).ne'
  have hDen : Filter.Tendsto (fun D : ℝ ↦ 2*D^2/(L:ℝ)) Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop (n := 2) (by decide : 2 ≠ 0)).const_mul_atTop two_pos).atTop_div_const hL
  have hA : Filter.Tendsto A Filter.atTop (𝓝 0) :=
    ((tendsto_pow_atTop (n := 8) (by decide : 8 ≠ 0)).comp hDen).const_div_atTop _
  have hB : Filter.Tendsto B Filter.atTop (𝓝 0) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4)).const_div_atTop _
  have hA' : Filter.Tendsto (fun D ↦ (1-β)⁻¹*ENNReal.ofReal (A D)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA) (Or.inr hβFin)
  have hB' : Filter.Tendsto (fun D ↦ (Q*(1-γ)⁻¹)*ENNReal.ofReal (B D)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB)
        (Or.inr (ENNReal.mul_ne_top hQ hγFin))
  change Tendsto (fun D ↦ (1-β)⁻¹*ENNReal.ofReal (A D)+(Q*(1-γ)⁻¹)*ENNReal.ofReal (B D)) atTop (𝓝 0)
  simpa only [zero_add] using hA'.add hB'

end HalfSpaceKPZ.Polymer

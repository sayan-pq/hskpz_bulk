import AggarwalHuang.DeformedDysonCountConcentration
import AggarwalHuang.GUERankRigidity
import AggarwalHuang.SmallSupportDysonFromRigidity

/-!
# Rank tails from deformed Dyson half-line count estimates
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory ProbabilityTheory Filter
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

def deformedDysonCountMean {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (s : ℝ) : ℝ :=
  (dysonCountCompression t x s).trace

def deformedDysonCountVariance {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (s : ℝ) : ℝ :=
  let M := dysonCountCompression t x s
  M.trace-(M*M).trace

/-- The centered count obeys a signed Chernoff bound with a free tilting
parameter, with the actual mean and variance of the count. -/
theorem deformedDysonCount_signed_tail {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (s r σ : ℝ) (hσ : σ=1 ∨ σ= -1) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
      {y | r ≤ σ*((gueCountAbove s y : ℝ)-deformedDysonCountMean t x.val s)} ≤
      ENNReal.ofReal (Real.exp (θ^2*deformedDysonCountVariance t x.val s-θ*r)) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let N (y : Fin n → ℝ) := (gueCountAbove s y : ℝ)-deformedDysonCountMean t x.val s
  let V := deformedDysonCountVariance t x.val s
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hT : |θ*σ| ≤ 1 := by
    rcases hσ with rfl | rfl <;> simpa only [mul_one,mul_neg,abs_neg,abs_of_nonneg hθ.1] using hθ.2
  have hE := centered_exp_gueCountAbove_deformed_bound hn ht x s (θ*σ) hT
  have hIntegrable : Integrable (fun y => Real.exp (θ*(σ*N y))) μ := by
    unfold N μ deformedDysonCountMean
    simpa only [mul_assoc] using hE.1
  have hSq : (θ*σ)^2=θ^2 := by rcases hσ with rfl | rfl <;> simp
  have hBound : mgf (fun y => σ*N y) μ θ ≤ Real.exp (θ^2*V) := by
    have hB := hE.2
    dsimp only at hB
    rw [hSq] at hB
    unfold mgf N μ V deformedDysonCountVariance deformedDysonCountMean
    simpa only [mul_assoc] using hB
  have hM := measure_ge_le_exp_mul_mgf (X := fun y => σ*N y) (μ := μ) (t := θ) r hθ.1 hIntegrable
  change μ {y | r ≤ σ*N y} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (hM.trans (mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _))).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Two kernel mean comparisons and corresponding variance bounds imply
a tail for the selected decreasingly indexed Dyson particle. -/
theorem deformedDyson_rank_tail_of_counts {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (i : Fin n) (γ ε rPlus rMinus : ℝ)
    (hPlus : deformedDysonCountMean t x.val (γ+ε)+rPlus ≤ (i.val:ℝ)+1)
    (hMinus : (i.val:ℝ)+rMinus ≤ deformedDysonCountMean t x.val (γ-ε)) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ {y | ε < |y i.rev-γ|} ≤
      ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val (γ+ε)-rPlus))+
      ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val (γ-ε)-rMinus)) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let EPlus : Set (Fin n → ℝ) :=
    {y | rPlus ≤ (1:ℝ)*((gueCountAbove (γ+ε) y : ℝ)-deformedDysonCountMean t x.val (γ+ε))}
  let EMinus : Set (Fin n → ℝ) :=
    {y | rMinus ≤ (-1:ℝ)*((gueCountAbove (γ-ε) y : ℝ)-deformedDysonCountMean t x.val (γ-ε))}
  have hSub : ∀ᵐ y ∂μ,
      y ∈ {y : Fin n → ℝ | ε < |y i.rev-γ|} → y ∈ EPlus ∪ EMinus := by
    filter_upwards [ae_mem_strictChamber_dysonMotionMeasure t ⟨x.val,x.property.monotone⟩] with y hy hFail
    have hAnti : Antitone (y ∘ Fin.rev) := fun j k hjk =>
      (show StrictMono y from hy).monotone (Fin.rev_le_rev.mpr hjk)
    change ε < |y i.rev-γ| at hFail
    rw [lt_abs] at hFail
    change y ∈ EPlus ∨ y ∈ EMinus
    rcases hFail with h | h
    · left
      have hN : (i.val:ℝ)+1 ≤ (gueCountAbove (γ+ε) (y ∘ Fin.rev) : ℝ) := by
        exact_mod_cast (rank_succ_le_gueCountAbove hAnti (s := γ+ε) (i := i) (by
          change γ+ε < y i.rev
          linarith))
      rw [show y ∘ Fin.rev = y ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hN
      change rPlus ≤ 1*((gueCountAbove (γ+ε) y : ℝ)-deformedDysonCountMean t x.val (γ+ε))
      linarith
    · right
      have hN : (gueCountAbove (γ-ε) (y ∘ Fin.rev) : ℝ) ≤ (i.val:ℝ) := by
        exact_mod_cast (gueCountAbove_le_rank hAnti (s := γ-ε) (i := i) (by
          change y i.rev ≤ γ-ε
          linarith))
      rw [show y ∘ Fin.rev = y ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hN
      change rMinus ≤ -1*((gueCountAbove (γ-ε) y : ℝ)-deformedDysonCountMean t x.val (γ-ε))
      linarith
  refine (measure_mono_ae hSub).trans ((measure_union_le EPlus EMinus).trans (add_le_add ?_ ?_))
  · simpa only [μ,EPlus,one_pow,one_mul] using deformedDysonCount_signed_tail hn ht x (γ+ε) rPlus 1
      (Or.inl rfl) (θ := 1) ⟨zero_le_one,le_rfl⟩
  · simpa only [μ,EMinus,one_pow,one_mul] using deformedDysonCount_signed_tail hn ht x (γ-ε) rMinus (-1)
      (Or.inr rfl) (θ := 1) ⟨zero_le_one,le_rfl⟩

/-- At every rank, the expected count above the threshold is an upper
bound on the chance that the rank exceeds that threshold. -/
theorem deformedDyson_upper_rank_tail_le_mean {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (i : Fin n) (s : ℝ) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ {y | s < y i.rev} ≤
      ENNReal.ofReal (deformedDysonCountMean t x.val s) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let N (y : Fin n → ℝ) := (gueCountAbove s y : ℝ)
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hN : Measurable N :=
    (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp (measurable_gueCountAbove s)
  have hI : Integrable N μ := (integrable_const (n:ℝ)).mono' hN.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [show ‖N y‖ = N y from Real.norm_of_nonneg (Nat.cast_nonneg _)]
      change (gueCountAbove s y : ℝ) ≤ n
      exact_mod_cast (show gueCountAbove s y ≤ n by simpa using gueCountAbove_le_card s y))
  have hMean : (∫ y, N y ∂μ) = deformedDysonCountMean t x.val s := by
    unfold deformedDysonCountMean
    rw [dysonCountCompression_trace_eq_kernel ht]
    exact integral_gueCountAbove_deformed (by have := i.isLt; omega) ht x s
  rw [← hMean]
  refine hI.measure_le_integral (ae_of_all _ fun y => Nat.cast_nonneg _) ?_
  intro y hy
  have h := Finset.single_le_sum
    (f := fun j : Fin n => if s < y j then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.rev)
  change (if s < y i.rev then 1 else 0) ≤ gueCountAbove s y at h
  rw [if_pos (show s < y i.rev from hy)] at h
  change (1:ℝ) ≤ (gueCountAbove s y : ℝ)
  exact_mod_cast h

theorem deformedDyson_lower_rank_tail_of_count {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (i : Fin n) (s r : ℝ)
    (hMean : (i.val:ℝ)+r ≤ deformedDysonCountMean t x.val s) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ {y | y i.rev < s} ≤
      ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val s-r)) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let E : Set (Fin n → ℝ) :=
    {y | r ≤ (-1:ℝ)*((gueCountAbove s y : ℝ)-deformedDysonCountMean t x.val s)}
  have hSub : ∀ᵐ y ∂μ, y ∈ {y : Fin n → ℝ | y i.rev < s} → y ∈ E := by
    filter_upwards [ae_mem_strictChamber_dysonMotionMeasure t ⟨x.val,x.property.monotone⟩] with y hy hFail
    have hAnti : Antitone (y ∘ Fin.rev) := fun j k hjk =>
      (show StrictMono y from hy).monotone (Fin.rev_le_rev.mpr hjk)
    have hN : (gueCountAbove s (y ∘ Fin.rev):ℝ) ≤ (i.val:ℝ) := by
      exact_mod_cast gueCountAbove_le_rank hAnti (s := s) (i := i) (show y i.rev ≤ s from hFail.le)
    rw [show y ∘ Fin.rev = y ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hN
    change r ≤ -1*((gueCountAbove s y : ℝ)-deformedDysonCountMean t x.val s)
    linarith
  refine (measure_mono_ae hSub).trans ?_
  simpa only [μ,E,one_pow,one_mul] using
    deformedDysonCount_signed_tail hn ht x s r (-1) (Or.inr rfl) (θ := 1) ⟨zero_le_one,le_rfl⟩

/-- The classical quantile gaps and bounds on the deformed count at the
two ends of each rank window give the small-support gap estimate. A
small expected count suffices at the upper end, including beyond the
right spectral edge. -/
theorem hasSmallSupportDysonGapBounds_of_count_brackets
    (h : ∃ ρ > (0:ℝ), ∃ R > (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ x : strictChamber n, (∀ i, |x.val i| ≤ ρ*onScaleTime n^2) →
        ∃ γ : Fin n → ℝ,
          (∀ i j : Fin n, i < j → j.val < n/2 →
            γ i-γ j ≤ R*(onScaleRankHeight j-onScaleRankHeight i)) ∧
          (∀ i : Fin n, i.val < n/2 →
            let t := onScaleTime n
            let L := Real.log (n:ℝ)
            let ε := L^17*onScaleInverseRank i
            let a := γ i+ε
            let b := γ i-ε
            (deformedDysonCountMean t x.val a+deformedDysonCountVariance t x.val a+c*L^2 ≤
              (i.val:ℝ)+1 ∨ deformedDysonCountMean t x.val a ≤ Real.exp (-(c*L^2))) ∧
            (i.val:ℝ)+deformedDysonCountVariance t x.val b+c*L^2 ≤
              deformedDysonCountMean t x.val b)) :
    HasSmallSupportDysonGapBounds := by
  obtain ⟨ρ,hρ,R,hR,c,hc,h⟩ := h
  apply hasSmallSupportDysonGapBounds_of_strict_rankEstimates
  let d := min c (1/2:ℝ)
  have hd : 0 < d := lt_min hc (by norm_num)
  refine ⟨ρ,hρ,R,hR,d,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn h₂
  intro x hx
  obtain ⟨γ,hγ,hB⟩ := hn x hx
  refine ⟨γ,hγ,fun i hi => ?_⟩
  let L := Real.log (n:ℝ)
  let t := onScaleTime n
  let ε := L^17*onScaleInverseRank i
  let a := γ i+ε
  let b := γ i-ε
  have ht : 0 < t := by unfold t onScaleTime; positivity
  obtain ⟨hA,hB⟩ := hB i hi
  let rA := deformedDysonCountVariance t x.val a+c*L^2
  let rB := deformedDysonCountVariance t x.val b+c*L^2
  have hRA : deformedDysonCountVariance t x.val a-rA = -(c*L^2) := by unfold rA; ring
  have hRB : deformedDysonCountVariance t x.val b-rB = -(c*L^2) := by unfold rB; ring
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  have hRank : μ {y | ε < |y i.rev-γ i|} ≤
      ENNReal.ofReal (Real.exp (-(c*L^2)))+ENNReal.ofReal (Real.exp (-(c*L^2))) := by
    rcases hA with hA | hA
    · have hRank := deformedDyson_rank_tail_of_counts h₂ ht x i (γ i) ε rA rB (by
        dsimp only [rA]; linarith only [hA]) (by dsimp only [rB]; linarith only [hB])
      change _ ≤ ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val a-rA))+
        ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val b-rB)) at hRank
      rwa [hRA,hRB] at hRank
    · have hAbove := deformedDyson_upper_rank_tail_le_mean ht x i a
      have hBelow := deformedDyson_lower_rank_tail_of_count h₂ ht x i b rB
        (by dsimp only [rB]; linarith only [hB])
      rw [hRB] at hBelow
      let U : Set (Fin n → ℝ) := {y | a < y i.rev}
      let V : Set (Fin n → ℝ) := {y | y i.rev < b}
      have hSub : {y : Fin n → ℝ | ε < |y i.rev-γ i|} ⊆ U ∪ V := by
        intro y hy
        change ε < |y i.rev-γ i| at hy
        rw [lt_abs] at hy
        rcases hy with h | h
        · left
          change γ i+ε < y i.rev
          linarith
        · right
          change y i.rev < γ i-ε
          linarith
      exact (measure_mono hSub).trans ((measure_union_le U V).trans
        (add_le_add (hAbove.trans (ENNReal.ofReal_le_ofReal hA)) hBelow))
  refine hRank.trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hExp : Real.exp (-(c*L^2)) ≤ Real.exp (-(d*L^2)) := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have hD : (2:ℝ) ≤ d⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hd).mpr (by have := min_le_right c (1/2:ℝ); linarith)
  calc
    _ ≤ 2*Real.exp (-(d*L^2)) := by linarith only [hExp]
    _ ≤ _ := by
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_right hD (Real.exp_nonneg _)

end
end AggarwalHuang

import AggarwalHuang.FreeConvolutionClassicalLocations
import AggarwalHuang.DeformedDysonRankFromCounts
import AggarwalHuang.DysonSemicircleConvolution

/-!
# Nonasymptotic quantile brackets from deformed Dyson count estimates
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Matrix
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem deformedDyson_upper_rank_tail_of_count {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (i : Fin n) (s r : ℝ)
    (hMean : deformedDysonCountMean t x.val s+r ≤ (i.val:ℝ)+1) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ {y | s < y i.rev} ≤
      ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val s-r)) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let F := {y : Fin n → ℝ | r ≤ (1:ℝ)*((gueCountAbove s y : ℝ)-deformedDysonCountMean t x.val s)}
  have hSub : ∀ᵐ y ∂μ, y ∈ {y : Fin n → ℝ | s < y i.rev} → y ∈ F := by
    filter_upwards [ae_mem_strictChamber_dysonMotionMeasure t ⟨x.val,x.property.monotone⟩] with y hy hFail
    have hAnti : Antitone (y ∘ Fin.rev) := fun j k hjk =>
      (show StrictMono y from hy).monotone (Fin.rev_le_rev.mpr hjk)
    have hN : (i.val:ℝ)+1 ≤ (gueCountAbove s (y ∘ Fin.rev) : ℝ) := by
      exact_mod_cast rank_succ_le_gueCountAbove hAnti hFail
    rw [show y ∘ Fin.rev = y ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hN
    change r ≤ 1*((gueCountAbove s y : ℝ)-deformedDysonCountMean t x.val s)
    linarith only [hN,hMean]
  apply (measure_mono_ae hSub).trans
  simpa only [F,one_pow,one_mul] using
    (deformedDysonCount_signed_tail hn ht x s r 1 (Or.inl rfl) (θ := 1) ⟨zero_le_one,le_rfl⟩)

/-- The probability of leaving an arbitrary rank-dependent interval, expressed entirely through
the exact deformed Dyson count means and variances at its two endpoints. -/
theorem deformedDyson_rank_bracket_tail_of_counts {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) (i : Fin n) (a b rPlus rMinus : ℝ)
    (hPlus : deformedDysonCountMean t x.val b+rPlus ≤ (i.val:ℝ)+1)
    (hMinus : (i.val:ℝ)+rMinus ≤ deformedDysonCountMean t x.val a) :
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ {y | y i.rev < a ∨ b < y i.rev} ≤
      ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val b-rPlus))+
      ENNReal.ofReal (Real.exp (deformedDysonCountVariance t x.val a-rMinus)) := by
  rw [show {y : Fin n → ℝ | y i.rev < a ∨ b < y i.rev} = {y | b < y i.rev} ∪ {y | y i.rev < a} by
    ext y; exact or_comm]
  exact (measure_union_le _ _).trans (add_le_add
    (deformedDyson_upper_rank_tail_of_count hn ht x i b rPlus hPlus)
    (deformedDyson_lower_rank_tail_of_count hn ht x i a rMinus hMinus))

/-- A deterministic comparison with the actual semicircle-convolution right tail turns count
concentration into the rank-shifted classical-location brackets in Lemma 4.22. -/
theorem deformedDyson_rank_bracket_tail_of_freeConvolution
    {m : ℕ} (hm : 1 ≤ m) (x : strictChamber (m+1)) {t R : ℝ} (ht : 0 < t)
    (hR : ∀ i, |x.val i| ≤ R) (i : Fin (m+1)) (d : ℕ) {ε M V : ℝ} (hε : 0 ≤ ε)
    (hLowerRank : d ≤ i.val) (hUpperRank : i.val+d < m+1)
    (hCount : ∀ s : ℝ,
      |deformedDysonCountMean t x.val s-criticalCount m*
        (semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ) (dysonEmpiricalLaw_ne_zero x.val)
          (mul_pos ht (criticalCount_pos m))).real (Ici s)| ≤ M)
    (hVar : ∀ s : ℝ, deformedDysonCountVariance t x.val s ≤ V) :
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ) (dysonEmpiricalLaw_ne_zero x.val)
      (mul_pos ht (criticalCount_pos m))
    let γ (j : ℕ) := upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/criticalCount m)
    dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
      {y | y i.rev < γ (i.val+d)-ε ∨ γ (i.val-d)+ε < y i.rev} ≤
      ENNReal.ofReal (2*Real.exp (V+M-(d:ℝ)-1/2)) := by
  intro ν γ
  let μ : Measure ℝ := dysonEmpiricalLaw x.val
  have hμ : μ ≠ 0 := dysonEmpiricalLaw_ne_zero x.val
  have hn := criticalCount_pos m
  have hSupport : ∀ᵐ z : ℝ ∂μ, |z| ≤ R := ae_bound_dysonEmpiricalLaw hR
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ
    (mul_pos ht hn) hSupport
  have hq (j : ℕ) (hj : j < m+1) : ν.real (Ici (γ j)) = ((j:ℝ)+1/2)/criticalCount m := by
    apply semicircleFreeConvolutionMeasure_quantile_tail μ hμ (mul_pos ht hn) hSupport
      (div_pos (by positivity) hn)
    rw [show μ.real univ = 1 by simp [μ]]
    apply (div_lt_one hn).mpr
    change (j:ℝ)+1/2 < (m:ℝ)+1
    have hJ : (j:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
    linarith only [hJ]
  have hLo := hq (i.val-d) (by omega)
  have hHi := hq (i.val+d) hUpperRank
  have hClo := (abs_le.mp (hCount (γ (i.val-d)+ε))).2
  have hChi := (abs_le.mp (hCount (γ (i.val+d)-ε))).1
  have hTailLo : ν.real (Ici (γ (i.val-d)+ε)) ≤ ν.real (Ici (γ (i.val-d))) :=
    measureReal_mono (Ici_subset_Ici.mpr (le_add_of_nonneg_right hε))
  have hTailHi : ν.real (Ici (γ (i.val+d))) ≤ ν.real (Ici (γ (i.val+d)-ε)) :=
    measureReal_mono (Ici_subset_Ici.mpr (sub_le_self _ hε))
  rw [hLo] at hTailLo
  rw [hHi] at hTailHi
  have hMeanLo := mul_le_mul_of_nonneg_left hTailLo hn.le
  have hMeanHi := mul_le_mul_of_nonneg_left hTailHi hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at hMeanLo hMeanHi
  have hiReal : ((i.val-d:ℕ):ℝ) = (i.val:ℝ)-(d:ℝ) := Nat.cast_sub hLowerRank
  have hiAdd : ((i.val+d:ℕ):ℝ) = (i.val:ℝ)+(d:ℝ) := Nat.cast_add _ _
  rw [hiReal] at hMeanLo
  rw [hiAdd] at hMeanHi
  have hP : deformedDysonCountMean t x.val (γ (i.val-d)+ε)+((d:ℝ)+1/2-M) ≤ (i.val:ℝ)+1 := by
    linarith only [hClo,hMeanLo]
  have hN : (i.val:ℝ)+((d:ℝ)+1/2-M) ≤ deformedDysonCountMean t x.val (γ (i.val+d)-ε) := by
    linarith only [hChi,hMeanHi]
  have h := deformedDyson_rank_bracket_tail_of_counts (by omega) ht x i
    (γ (i.val+d)-ε) (γ (i.val-d)+ε) ((d:ℝ)+1/2-M) ((d:ℝ)+1/2-M) hP hN
  refine h.trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hV₁ := Real.exp_le_exp.mpr (sub_le_sub_right (hVar (γ (i.val-d)+ε)) ((d:ℝ)+1/2-M))
  have hV₂ := Real.exp_le_exp.mpr (sub_le_sub_right (hVar (γ (i.val+d)-ε)) ((d:ℝ)+1/2-M))
  have he : V-((d:ℝ)+1/2-M) = V+M-(d:ℝ)-1/2 := by ring
  rw [he] at hV₁ hV₂
  linarith only [hV₁,hV₂]

end
end AggarwalHuang

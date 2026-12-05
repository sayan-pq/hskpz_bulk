module

public import HalfSpaceKPZ.Polymer.AiryEntranceGapRecursion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # A finite-depth upper-tail estimate for the Airy jump-cost drop -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace HalfSpaceKPZ.Polymer

private theorem continuous_airyJumpCost (k : ℕ) (s t : ℝ) :
    Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ lineEnsembleLastPassageJumpCost f 0 k s t) := by
  simp only [lineEnsembleLastPassageJumpCost,zero_add]
  exact (((continuous_eval_const t).comp (continuous_apply 0)).sub
    ((continuous_eval_const s).comp (continuous_apply k))).sub
    ((continuous_lineEnsembleLastPassage 0 k).comp
      (f := fun f : ℕ → C(ℝ,ℝ) ↦ (f,(s,t))) (continuous_id.prodMk continuous_const))

set_option maxHeartbeats 650000 in
/-- The jump-cost drop in the final interval of a regular clock mesh
has tail bounded by the initial gap divided by the number of mesh intervals,
plus the probability that the gap exceeds its chosen truncation. -/
theorem measureReal_airyJumpCost_drop_last_le
    (k m : ℕ) (hm : 0 < m) {h K B : ℝ} (hh : 0 < h) (hK : 0 < K) (hB : 0 ≤ B) :
    let s := -(m:ℝ)*h
    let G (f : ℕ → C(ℝ,ℝ)) (t : ℝ) := lineEnsembleLastPassageJumpCost f 0 k s t
    parabolicAiryRankedPathLaw.real {f | K ≤ G f (-h)-G f 0} ≤
      B/((m:ℝ)*K)+parabolicAiryRankedPathLaw.real {f | B < G f s} := by
  intro s G
  let ν := parabolicAiryRankedPathLaw
  let P := ℕ → C(ℝ,ℝ)
  let t (i : ℕ) := s+(i:ℝ)*h
  let U : Set P := {f | K ≤ G f (-h)-G f 0}
  let V : Set P := {f | B < G f s}
  let E (i : Fin m) : Set P := {f | K ≤ G f (t i.val)-G f (t (i.val+1))}
  have mU : MeasurableSet U :=
    measurableSet_le measurable_const ((continuous_airyJumpCost k s (-h)).sub
      (continuous_airyJumpCost k s 0)).measurable
  have mV : MeasurableSet V := measurableSet_lt measurable_const (continuous_airyJumpCost k s s).measurable
  have mE (i : Fin m) : MeasurableSet (E i) :=
    measurableSet_le measurable_const ((continuous_airyJumpCost k s (t i.val)).sub
      (continuous_airyJumpCost k s (t (i.val+1)))).measurable
  have hs₀ : s ≤ -h := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
    dsimp [s]
    nlinarith only [mul_le_mul_of_nonneg_right h hh.le]
  have hs₁ : s ≤ 0 := hs₀.trans (neg_nonpos.mpr hh.le)
  have ht (i : ℕ) : s ≤ t i := le_add_of_nonneg_right (by positivity)
  have hstep (i : ℕ) : t i ≤ t (i+1) := by
    dsimp [t]
    push_cast
    linarith only [hh]
  have hE (i : Fin m) : ν.real U ≤ ν.real (E i) := by
    let a := t (i.val+1)
    let T := parabolicAiryRankedPathTranslate a
    have ha : a ≤ 0 := by
      have hi : ((i.val+1:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.succ_le_of_lt i.isLt)
      dsimp [a,t,s]
      nlinarith only [mul_le_mul_of_nonneg_right hi hh.le]
    have ha₀ : a+-h = t i.val := by push_cast [a,t]; ring
    have ha₁ : a+0 = t (i.val+1) := add_zero _
    have he : T ⁻¹' U ⊆ E i := by
      intro f hf
      change K ≤ G (T f) (-h)-G (T f) 0 at hf
      unfold G T at hf
      rw [lineEnsembleLastPassageJumpCost_parabolic_translate a f 0 k hs₀,
        lineEnsembleLastPassageJumpCost_parabolic_translate a f 0 k hs₁,ha₀,ha₁] at hf
      exact hf.trans (lineEnsembleLastPassageJumpCost_drop_mono_source f 0 k
        (by linarith only [ha] : a+s ≤ s) (ht i.val) (hstep i.val))
    have hEq : ν.real (T ⁻¹' U) = ν.real U := by
      unfold Measure.real
      rw [← Measure.map_apply (continuous_parabolicAiryRankedPathTranslate a).measurable mU,
        map_parabolicAiryRankedPathLaw_translate a]
    rw [← hEq]
    exact measureReal_mono he
  let I (A : Set P) : P → ℝ := A.indicator (fun _ ↦ 1)
  have int (A : Set P) (mA : MeasurableSet A) : Integrable (I A) ν :=
    (integrable_const _).indicator mA
  have iEq (A : Set P) (mA : MeasurableSet A) : (∫ f, I A f ∂ν) = ν.real A := by
    change (∫ f, A.indicator (fun _ ↦ (1:ℝ)) f ∂ν) = ν.real A
    rw [integral_indicator mA,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  have hI : ∀ᵐ f ∂ν, (∑ i : Fin m, I (E i) f) ≤ B/K+(m:ℝ)*I V f := by
    filter_upwards [ae_parabolicAiryRankedPathLaw_rank_order] with f hf
    by_cases hGood : f ∈ V
    · have hones : ∀ i : Fin m, I (E i) f ≤ 1 := fun i ↦ by
        by_cases he : f ∈ E i <;> simp [I,he]
      calc
        _ ≤ ∑ _ : Fin m, (1:ℝ) := Finset.sum_le_sum fun i _ ↦ hones i
        _ ≤ _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          mul_one,I,indicator_of_mem hGood]; linarith only [div_nonneg hB hK.le]
    · have hle (i : Fin m) : I (E i) f ≤ (G f (t i.val)-G f (t (i.val+1)))/K := by
        by_cases he : f ∈ E i
        · simpa only [I,indicator_of_mem he,one_le_div₀ hK] using (show K ≤ G f (t i.val)-G f (t (i.val+1)) from he)
        · simp only [I,indicator_of_notMem he]
          exact div_nonneg (sub_nonneg.mpr
            (lineEnsembleLastPassageJumpCost_antitone_terminal f 0 k (ht i.val) (hstep i.val))) hK.le
      calc
        _ ≤ ∑ i : Fin m, (G f (t i.val)-G f (t (i.val+1)))/K := Finset.sum_le_sum fun i _ ↦ hle i
        _ = (G f s-G f 0)/K := by
          rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range (fun i ↦ G f (t i)-G f (t (i+1)))]
          have hsum (l : ℕ) : (∑ i ∈ Finset.range l, (G f (t i)-G f (t (i+1)))) =
              G f (t 0)-G f (t l) := by
            induction l with
            | zero => simp
            | succ l ih => rw [Finset.sum_range_succ,ih]; ring
          rw [hsum,show t 0 = s by simp [t],show t m = 0 by dsimp [t,s]; ring]
        _ ≤ _ := by
          have hG := lineEnsembleLastPassageJumpCost_nonnegative f (fun _ ↦ hf _) 0 k hs₁
          have hgap : G f s ≤ B := le_of_not_gt hGood
          simp only [I,indicator_of_notMem hGood,mul_zero,add_zero]
          exact div_le_div_of_nonneg_right (by linarith only [hG,hgap]) hK.le
  have hi := integral_mono_ae
    (integrable_finsetSum _ fun i _ ↦ int (E i) (mE i))
    ((integrable_const _).add ((int V mV).const_mul _)) hI
  change (∫ f, ∑ i : Fin m, I (E i) f ∂ν) ≤ (∫ f, B/K+(m:ℝ)*I V f ∂ν) at hi
  rw [integral_finsetSum _ (fun i _ ↦ int (E i) (mE i)),
    integral_add (integrable_const _) ((int V mV).const_mul _),integral_const,integral_const_mul,
    iEq V mV] at hi
  have hν : ν.real univ = 1 := by simp [Measure.real,measure_univ]
  simp only [hν,smul_eq_mul,one_mul] at hi
  have hEq : (∑ i : Fin m, ∫ f, I (E i) f ∂ν) = ∑ i : Fin m, ν.real (E i) :=
    Finset.sum_congr rfl fun i _ ↦ iEq _ (mE i)
  rw [hEq] at hi
  have hSum : (m:ℝ)*ν.real U ≤ ∑ i : Fin m, ν.real (E i) := by
    calc
      _ = ∑ _ : Fin m, ν.real U := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hE i
  have hM : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h := div_le_div_of_nonneg_right (hSum.trans hi) hM.le
  change ν.real U ≤ B/((m:ℝ)*K)+ν.real V
  convert h using 1 <;> field_simp

private theorem tendsto_measure_airyJumpCost_diagonal_gt_classical
    (s : ℕ → ℝ) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n ↦ parabolicAiryRankedPathLaw
      {f | 3*airyClassicalRankConstant*(((d n+1:ℕ):ℝ)^(2/3:ℝ)) <
        lineEnsembleLastPassageJumpCost f 0 (d n) (s n) (s n)}) atTop (𝓝 0) := by
  let μ := parabolicAiryRankedPathLaw
  let B (k : ℕ) : ℝ := 3*airyClassicalRankConstant*(((k+1:ℕ):ℝ)^(2/3:ℝ))
  let E (k : ℕ) : Set (ℕ → C(ℝ,ℝ)) := {f | B k < f 0 0-f k 0}
  let c := airyClassicalRankConstant
  have hc : 0 < c := airyClassicalRankConstant_pos
  have mE (k : ℕ) : MeasurableSet (E k) := measurableSet_lt measurable_const
    (((continuous_eval_const (0:ℝ)).comp (continuous_apply (0:ℕ))).sub
      ((continuous_eval_const 0).comp (continuous_apply k))).measurable
  have hA : ∀ᵐ f ∂μ, ∀ᶠ k in atTop, f ∉ E k := by
    have hCl := ae_parabolicAiryRankedPathLaw_window_classical_band
      (lo := c/2) (hi := 2*c) (half_pos hc) (by linarith only [hc]) (by linarith only [hc])
    filter_upwards [hCl] with f hf
    have hPow : Tendsto (fun k : ℕ ↦ c*(((k+1:ℕ):ℝ)^(2/3:ℝ))) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop hc
    filter_upwards [hf,hPow.eventually_ge_atTop (f 0 0)] with k hk hUpper
    have hLower := (hk 0 (by simp)).1
    have h : f 0 0-f k 0 ≤ B k := by
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hLower
      unfold B
      linarith only [hLower,hUpper]
    exact not_lt_of_ge h
  have hLim : Tendsto (fun k ↦ μ (E k)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty mE
    filter_upwards [hA] with f hf
    exact hf.mono fun _ hn ↦ iff_of_false hn (notMem_empty f)
  apply (hLim.comp hd).congr
  intro n
  let T := parabolicAiryRankedPathTranslate (s n)
  have hE : T ⁻¹' E (d n) =
      {f | B (d n) < lineEnsembleLastPassageJumpCost f 0 (d n) (s n) (s n)} := by
    ext f
    change B (d n) < T f 0 0-T f (d n) 0 ↔ B (d n) < _
    dsimp only [T]
    rw [parabolicAiryRankedPathTranslate_apply,parabolicAiryRankedPathTranslate_apply,
      lineEnsembleLastPassageJumpCost,zero_add,lineEnsembleLastPassage_self]
    ring_nf
  rw [← hE,← Measure.map_apply (continuous_parabolicAiryRankedPathTranslate _).measurable (mE (d n)),
    map_parabolicAiryRankedPathLaw_translate]
  rfl

/-- Along the square-root characteristic starting clocks of direction
one half, the last unit jump-cost drop is bounded in probability on the
depth-to-the-one-sixth scale. -/
theorem exists_eventually_measureReal_airyJumpCost_squareDepth_le
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      let k := m^2+2*m
      let s := -((m+1:ℕ):ℝ)
      parabolicAiryRankedPathLaw.real
        {f | C*((m+1:ℕ):ℝ)^(1/3:ℝ) ≤
          lineEnsembleLastPassageJumpCost f 0 k s (-1)-
          lineEnsembleLastPassageJumpCost f 0 k s 0} ≤ ε := by
  let c := airyClassicalRankConstant
  have hc : 0 < c := airyClassicalRankConstant_pos
  let C := 6*c/ε
  have hC : 0 < C := div_pos (by positivity) hε
  refine ⟨C,hC,?_⟩
  let k (m : ℕ) := m^2+2*m
  let s (m : ℕ) : ℝ := -((m+1:ℕ):ℝ)
  let B (m : ℕ) : ℝ := 3*c*(((k m+1:ℕ):ℝ)^(2/3:ℝ))
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with b hb
    exact hb.trans (by dsimp [k]; omega)
  let E (m : ℕ) : Set (ℕ → C(ℝ,ℝ)) :=
    {f | B m < lineEnsembleLastPassageJumpCost f 0 (k m) (s m) (s m)}
  have hTail : Tendsto (fun m ↦ parabolicAiryRankedPathLaw (E m)) atTop (𝓝 0) :=
    tendsto_measure_airyJumpCost_diagonal_gt_classical s hk
  have hTR := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hTail
  simp only [Function.comp_def,ENNReal.toReal_zero] at hTR
  filter_upwards [hTR.eventually_lt_const (half_pos hε)] with m hBad
  let M : ℝ := ((m+1:ℕ):ℝ)
  have hM : 0 < M := by unfold M; positivity
  let Q := M^(1/3:ℝ)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hM _
  have hPower : (((k m+1:ℕ):ℝ)^(2/3:ℝ)) = M*Q := by
    have hSq : ((k m+1:ℕ):ℝ) = M^2 := by
      simp only [k,M,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
      ring
    rw [hSq,← Real.rpow_natCast_mul hM.le,show ((2:ℕ):ℝ)*(2/3)=1+1/3 by norm_num,
      Real.rpow_add hM,Real.rpow_one]
  have hFrac : B m/(M*(C*Q)) = ε/2 := by
    unfold B C
    rw [hPower]
    field_simp [hM.ne',hQ.ne',hc.ne',hε.ne']
    ring
  have h₀ := measureReal_airyJumpCost_drop_last_le (k m) (m+1) (Nat.succ_pos m)
    (h := 1) (K := C*Q) (B := B m) zero_lt_one (mul_pos hC hQ) (by
      dsimp only [B]
      rw [hPower]
      positivity)
  have h : parabolicAiryRankedPathLaw.real
      {f | C*Q ≤ lineEnsembleLastPassageJumpCost f 0 (k m) (s m) (-1)-
          lineEnsembleLastPassageJumpCost f 0 (k m) (s m) 0} ≤
      B m/(M*(C*Q)) + parabolicAiryRankedPathLaw.real (E m) := by
    simpa only [mul_one] using h₀
  rw [hFrac] at h
  change parabolicAiryRankedPathLaw.real (E m) < ε/2 at hBad
  exact h.trans (by linarith only [hBad])

end HalfSpaceKPZ.Polymer

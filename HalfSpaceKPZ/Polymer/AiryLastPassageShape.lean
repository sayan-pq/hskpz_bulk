module

public import HalfSpaceKPZ.Polymer.BrownianRectangleCharacteristicClock
public import HalfSpaceKPZ.Polymer.BrownianLastPassageShapeTail
public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageGridError
import HalfSpaceKPZ.Polymer.LineEnsembleRankTilt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # From sparse bridge errors to DOV Theorem 6.3 -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

/-- A positive version of the normalization in DOV Theorem 6.3.
Rank `k` in Lean is line `k+1` in the paper. -/
@[expose] def dov63Rate (d k : ℕ) : ℝ :=
  (((k+1:ℕ):ℝ)^(3/7:ℝ))*(Real.log ((k:ℝ)+2))^d

theorem dov63Rate_pos (d k : ℕ) : 0 < dov63Rate d k := by
  unfold dov63Rate
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (pow_pos (Real.log_pos (by have : 0 ≤ (k:ℝ) := Nat.cast_nonneg k; linarith)) _)

@[expose] def airyLastPassageShapeCenter (x : ℝ) (k : ℕ) : ℝ :=
  2*Real.sqrt (2*x)*Real.sqrt (((k+1:ℕ):ℝ))

/-- The summable deviation statement of DOV Theorem 6.3. -/
@[expose] def AiryLastPassageDOV63 : Prop :=
  ∀ x : ℝ, 0 < x → ∃ d : ℕ, ∀ ε : ℝ, 0 < ε →
    (∑' k : ℕ, parabolicAiryRankedPathLaw {f |
      ε*dov63Rate d k < |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|}) < ∞

private theorem eventually_dov63Rate_le_sqrt (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, dov63Rate d k ≤ ε*Real.sqrt (((k+1:ℕ):ℝ)) := by
  have hK : Tendsto (fun k : ℕ ↦ (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num : 0 < (1/14:ℝ))).comp_tendsto hK).bound
    (show 0 < ε/2 by positivity)
  filter_upwards [h] with k hk
  have h₀ : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hKp : 0 < (((k+1:ℕ):ℝ)) := by positivity
  have hg : (k:ℝ)+2 ≤ 2*(((k+1:ℕ):ℝ)) := by push_cast; linarith
  simp only [Function.comp_apply,Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg (by linarith : 1 ≤ (k:ℝ)+2)) d),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ (k:ℝ)+2) _)] at hk
  have hLog : (Real.log ((k:ℝ)+2))^d ≤ ε*(((k+1:ℕ):ℝ)^(1/14:ℝ)) := by
    calc
      _ ≤ ε/2*((k:ℝ)+2)^(1/14:ℝ) := hk
      _ ≤ ε/2*(2*(((k+1:ℕ):ℝ)))^(1/14:ℝ) := by gcongr
      _ = ε/2*(2:ℝ)^(1/14:ℝ)*(((k+1:ℕ):ℝ)^(1/14:ℝ)) := by rw [Real.mul_rpow (by norm_num) hKp.le]; ring
      _ ≤ _ := by
        have hTwo : (2:ℝ)^(1/14:ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1/14:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
        gcongr
        linarith only [mul_le_mul_of_nonneg_left hTwo (show 0 ≤ ε/2 by positivity)]
  unfold dov63Rate
  calc
    _ ≤ (((k+1:ℕ):ℝ)^(3/7:ℝ))*(ε*(((k+1:ℕ):ℝ)^(1/14:ℝ))) := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow,← show (3/7:ℝ)+(1/14) = 1/2 by norm_num,Real.rpow_add hKp]
      ring

/-- DOV Theorem 6.3 implies the root-rank tail needed for the entrance-clock proof. -/
theorem airyCompactLastPassageShapeTails_of_dov63 (h : AiryLastPassageDOV63) :
    AiryCompactLastPassageShapeTails := by
  intro x hx η hη
  obtain ⟨d,hd⟩ := h x hx
  apply tsum_lt_top_of_eventually_le (fun _ ↦ measure_lt_top _ _) (hd 1 zero_lt_one)
  filter_upwards [eventually_dov63Rate_le_sqrt d (show 0 < η/2 by positivity)] with k hk
  apply measure_mono
  intro f hf
  change 1*dov63Rate d k < |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|
  change η*Real.sqrt (((k+1:ℕ):ℝ)) ≤ _ at hf
  rw [one_mul]
  refine lt_of_le_of_lt hk (lt_of_lt_of_le ?_ hf)
  exact mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.2 (by positivity))

theorem eventually_const_le_log (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C ≤ Real.log ((k:ℝ)+2) :=
  (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).eventually_ge_atTop C

/-- At DOV's choice `γ = 4/21`, the number of boxes along a path has
order `k^(6/7)`, the increment bound has order `k^(-3/7)`, and the
number of active lines per box has a polylogarithmic bound. -/
theorem dov63_sparseGrid_budget (k n m N d e : ℕ) {D C₁ C₂ C₃ : ℝ}
    (hD : 0 ≤ D)
    (hBoxes : ((n+m-1 : ℕ):ℝ) ≤ C₁*(((k+1:ℕ):ℝ)^(6/7:ℝ)))
    (hN : (N:ℝ) ≤ C₂*(Real.log ((k:ℝ)+2))^d)
    (hInc : D ≤ C₃*(((k+1:ℕ):ℝ)^(-(3/7):ℝ))*(Real.log ((k:ℝ)+2))^e) :
    ((n+m-1 : ℕ):ℝ)*N*D ≤ C₁*C₂*C₃*dov63Rate (d+e) k := by
  have hK : 0 < (((k+1:ℕ):ℝ)) := by positivity
  have h₀ : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hOne := (Nat.cast_nonneg (n+m-1) : (0:ℝ) ≤ ((n+m-1:ℕ):ℝ)).trans hBoxes
  have hTwo := (Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℝ)).trans hN
  calc
    _ ≤ (C₁*(((k+1:ℕ):ℝ)^(6/7:ℝ)))*(C₂*(Real.log ((k:ℝ)+2))^d)*
        (C₃*(((k+1:ℕ):ℝ)^(-(3/7):ℝ))*(Real.log ((k:ℝ)+2))^e) := by
      exact mul_le_mul (mul_le_mul hBoxes hN (Nat.cast_nonneg N) hOne) hInc hD (mul_nonneg hOne hTwo)
    _ = _ := by
      unfold dov63Rate
      rw [pow_add,← show (6/7:ℝ)+(-(3/7)) = 3/7 by norm_num,Real.rpow_add hK]
      ring

/-- The summation and comparison in DOV Theorem 6.3. For each rank the
bridge construction is supplied on a probability space with the canonical
Airy marginal. Off events of summable probability it supplies the Brownian
main term, a slope bound, and a sparse grid for the remaining error. -/
theorem airyLastPassageDOV63_fixedTime_of_bridge_bounds {Ω : Type*} [MeasurableSpace Ω]
    {x : ℝ} (hx : 0 < x) (d : ℕ) (C : ℝ)
    (μ : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (A H R X : ℕ → Ω → (ℕ → C(ℝ,ℝ))) (mA : ∀ k, Measurable (A k))
    (hA : ∀ k, (μ k).map (A k) = parabolicAiryRankedPathLaw)
    (bad : ℕ → Set Ω) (hBad : (∑' k, μ k (bad k)) < ∞)
    (hGood : ∀ k ω, ω ∉ bad k →
      (∀ i ∈ Icc 0 k, ∀ t ∈ Icc 0 x, A k ω i t = (H k ω+R k ω+X k ω) i t) ∧
      |lineEnsembleLastPassage (H k ω) 0 k 0 x-airyLastPassageShapeCenter x k| ≤ C*dov63Rate d k ∧
      (∀ j : Fin (k+1), ∀ u ∈ Icc 0 x, ∀ v ∈ Icc 0 x, u ≤ v →
        |R k ω (k-j.val) v-R k ω (k-j.val) u| ≤ (C*dov63Rate d k)*(v-u)) ∧
      Nonempty (LineEnsembleSparseGridBound (X k ω) 0 k 0 x (C*dov63Rate d k))) :
    ∀ ε : ℝ, 0 < ε → (∑' k : ℕ, parabolicAiryRankedPathLaw {f |
      ε*dov63Rate (d+1) k < |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|}) < ∞ := by
  intro ε hε
  apply tsum_lt_top_of_eventually_le (fun _ ↦ measure_lt_top _ _) hBad
  filter_upwards [eventually_const_le_log (C*(x+2)/ε)] with k hk
  let E : Set Paths := {f | ε*dov63Rate (d+1) k <
    |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|}
  have hCont : Continuous (fun f : Paths ↦ lineEnsembleLastPassage f 0 k 0 x) :=
    (continuous_lineEnsembleLastPassage 0 k).comp (continuous_id.prodMk (continuous_const (y := (0,x))))
  have mE : MeasurableSet E :=
    (isOpen_lt continuous_const ((hCont.sub continuous_const).abs)).measurableSet
  change parabolicAiryRankedPathLaw E ≤ _
  rw [← hA k, Measure.map_apply (mA k) mE]
  apply measure_mono
  intro ω hω
  by_contra hNot
  obtain ⟨hEq,hMain,hSlope,⟨hGrid⟩⟩ := hGood k ω hNot
  have hError := abs_lineEnsembleLastPassage_bridge_error (H := H k ω) hx.le hSlope hGrid
  have hTriangle : |lineEnsembleLastPassage (A k ω) 0 k 0 x-airyLastPassageShapeCenter x k| ≤
      C*dov63Rate d k*(x+2) := by
    rw [lineEnsembleLastPassage_congr_active_ranks _ _ 0 k hx.le (by simpa only [zero_add] using hEq)]
    calc
      _ ≤ |lineEnsembleLastPassage (H k ω+R k ω+X k ω) 0 k 0 x -
          lineEnsembleLastPassage (H k ω) 0 k 0 x| +
          |lineEnsembleLastPassage (H k ω) 0 k 0 x-airyLastPassageShapeCenter x k| := by
        let a := lineEnsembleLastPassage (H k ω+R k ω+X k ω) 0 k 0 x
        let b := lineEnsembleLastPassage (H k ω) 0 k 0 x
        let c := airyLastPassageShapeCenter x k
        change |a-c| ≤ |a-b|+|b-c|
        rw [show a-c = (a-b)+(b-c) by ring]
        exact abs_add_le _ _
      _ ≤ _ := by linarith only [hMain,hError]
  have hRate : dov63Rate (d+1) k = dov63Rate d k*Real.log ((k:ℝ)+2) := by
    simp only [dov63Rate,pow_succ,mul_assoc]
  have hLarge := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hk) (dov63Rate_pos d k).le
  change ε*dov63Rate (d+1) k <
    |lineEnsembleLastPassage (A k ω) 0 k 0 x-airyLastPassageShapeCenter x k| at hω
  rw [hRate] at hω
  nlinarith only [hLarge,hTriangle,hω]

/-- The Brownian term in the bridge comparison follows from its marginal
law, so only the decomposition and the two bridge errors are supplied.
Variance two on `[0,x]` corresponds to variance one on `[0,2*x]`. -/
theorem airyLastPassageDOV63_fixedTime_of_bridge_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {x : ℝ} (hx : 0 < x) (d : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (μ : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (A H R X : ℕ → Ω → (ℕ → C(ℝ,ℝ))) (mA : ∀ k, Measurable (A k))
    (hA : ∀ k, (μ k).map (A k) = parabolicAiryRankedPathLaw)
    (mH : ∀ k, Measurable (fun ω ↦ lineEnsembleLastPassage (H k ω) 0 k 0 x))
    (hH : ∀ k, (μ k).map (fun ω ↦ lineEnsembleLastPassage (H k ω) 0 k 0 x) =
      brownianMelonDriverLaw.map (fun p ↦ lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 (2*x)))
    (bad : ℕ → Set Ω) (hBad : (∑' k, μ k (bad k)) < ∞)
    (hGood : ∀ k ω, ω ∉ bad k →
      (∀ i ∈ Icc 0 k, ∀ t ∈ Icc 0 x, A k ω i t = (H k ω+R k ω+X k ω) i t) ∧
      (∀ j : Fin (k+1), ∀ u ∈ Icc 0 x, ∀ v ∈ Icc 0 x, u ≤ v →
        |R k ω (k-j.val) v-R k ω (k-j.val) u| ≤ (C*dov63Rate d k)*(v-u)) ∧
      Nonempty (LineEnsembleSparseGridBound (X k ω) 0 k 0 x (C*dov63Rate d k))) :
    ∀ ε : ℝ, 0 < ε → (∑' k : ℕ, parabolicAiryRankedPathLaw {f |
      ε*dov63Rate (d+1) k < |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|}) < ∞ := by
  let W (k : ℕ) : Set ℝ := {a | C*dov63Rate d k < |a-airyLastPassageShapeCenter x k|}
  let F (k : ℕ) : Set Ω := (fun ω ↦ lineEnsembleLastPassage (H k ω) 0 k 0 x) ⁻¹' W k
  have mW (k : ℕ) : MeasurableSet (W k) :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  let T : ℝ≥0 := ⟨2*x,by positivity⟩
  have ht : 0 < T := by exact_mod_cast (show 0 < 2*x by positivity)
  have hTail := brownianLastPassage_shape_tsum_lt_top ht (ε := 1) zero_lt_one
  have hF : (∑' k, μ k (F k)) < ∞ := by
    apply tsum_lt_top_of_eventually_le (fun _ ↦ measure_lt_top _ _) hTail
    filter_upwards [eventually_const_le_log 1] with k hk
    change μ k ((fun ω ↦ lineEnsembleLastPassage (H k ω) 0 k 0 x) ⁻¹' W k) ≤ _
    rw [← Measure.map_apply (mH k) (mW k),hH k,
      Measure.map_apply (measurable_brownianMelonDriverLastPassage k 0 (2*x)) (mW k)]
    apply measure_mono
    intro p hp
    have hk' : (((k+1:ℕ):ℝ)^(3/7:ℝ)) ≤ C*dov63Rate d k := by
      have hD := (dov63Rate_pos d k).le
      refine le_trans ?_ (le_mul_of_one_le_left hD hC)
      unfold dov63Rate
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk)
    change 1*(((k+1:ℕ):ℝ)^(3/7:ℝ)) <
      |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 (2*x)-airyLastPassageShapeCenter x k|
    rw [one_mul]
    exact hk'.trans_lt (show C*dov63Rate d k <
        |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 (2*x)-airyLastPassageShapeCenter x k| from hp)
  have hUnion : (∑' k, μ k (bad k ∪ F k)) < ∞ := by
    refine (tsum_le_tsum (fun k ↦ measure_union_le (bad k) (F k))).trans_lt ?_
    rw [tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hBad,hF⟩
  apply airyLastPassageDOV63_fixedTime_of_bridge_bounds hx d C μ A H R X mA hA _ hUnion
  intro k ω hω
  rw [mem_union,not_or] at hω
  obtain ⟨hEq,hR,hX⟩ := hGood k ω hω.1
  exact ⟨hEq,le_of_not_gt hω.2,hR,hX⟩

end HalfSpaceKPZ.Polymer

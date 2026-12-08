import AggarwalHuang.BridgeCountConcentration
import AggarwalHuang.DeformedDysonRankFromCounts

/-!
# Rank concentration from the actual bridge count generating function
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem bridge_upper_rank_tail_of_count {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (i : Fin n) (s r : ℝ)
    (hMean : (heatPairCountCompression t u x y s).trace+r ≤ (i.val:ℝ)+1)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩ {z | s < z i.rev} ≤
      ENNReal.ofReal (Real.exp (θ^2*(heatPairCountCompression t u x y s).trace-θ*r)) := by
  let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
  let F := {z : Fin n → ℝ | r ≤ (1:ℝ)*((gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace)}
  have hSub : ∀ᵐ z ∂μ,z ∈ {z : Fin n → ℝ | s < z i.rev} → z ∈ F := by
    filter_upwards [dysonBridgeMarginalMeasure_strict_ae t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩] with z hz hFail
    have hAnti : Antitone (z ∘ Fin.rev) := fun j k hjk =>
      (show StrictMono z from hz).monotone (Fin.rev_le_rev.mpr hjk)
    have hN : (i.val:ℝ)+1 ≤ (gueCountAbove s (z ∘ Fin.rev):ℝ) := by
      exact_mod_cast rank_succ_le_gueCountAbove hAnti hFail
    rw [show z ∘ Fin.rev=z ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hN
    change r ≤ 1*((gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace)
    linarith only [hN,hMean]
  exact (measure_mono_ae hSub).trans (bridgeCount_signed_tail hn ht hu hx hy s r 1 (Or.inl rfl) hθ)

theorem bridge_lower_rank_tail_of_count {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (i : Fin n) (s r : ℝ)
    (hMean : (i.val:ℝ)+r ≤ (heatPairCountCompression t u x y s).trace)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩ {z | z i.rev < s} ≤
      ENNReal.ofReal (Real.exp (θ^2*(heatPairCountCompression t u x y s).trace-θ*r)) := by
  let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
  let F := {z : Fin n → ℝ | r ≤ (-1:ℝ)*((gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace)}
  have hSub : ∀ᵐ z ∂μ,z ∈ {z : Fin n → ℝ | z i.rev < s} → z ∈ F := by
    filter_upwards [dysonBridgeMarginalMeasure_strict_ae t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩] with z hz hFail
    have hAnti : Antitone (z ∘ Fin.rev) := fun j k hjk =>
      (show StrictMono z from hz).monotone (Fin.rev_le_rev.mpr hjk)
    have hN : (gueCountAbove s (z ∘ Fin.rev):ℝ) ≤ (i.val:ℝ) := by
      exact_mod_cast gueCountAbove_le_rank hAnti (s := s) (i := i) (show z i.rev ≤ s from hFail.le)
    rw [show z ∘ Fin.rev=z ∘ Fin.revPerm from rfl,gueCountAbove_reindex] at hN
    change r ≤ -1*((gueCountAbove s z:ℝ)-(heatPairCountCompression t u x y s).trace)
    linarith only [hN,hMean]
  exact (measure_mono_ae hSub).trans (bridgeCount_signed_tail hn ht hu hx hy s r (-1) (Or.inr rfl) hθ)

/-- Two true count-mean comparisons give the bridge rank bracket with
free tilting parameters on both sides. -/
theorem bridge_rank_bracket_tail_of_counts
    {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (i : Fin n)
    (a b rPlus rMinus : ℝ)
    (hPlus : (heatPairCountCompression t u x y b).trace+rPlus ≤ (i.val:ℝ)+1)
    (hMinus : (i.val:ℝ)+rMinus ≤ (heatPairCountCompression t u x y a).trace)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Icc (0:ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0:ℝ) 1) :
    dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩ {z | z i.rev < a ∨ b < z i.rev} ≤
      ENNReal.ofReal (Real.exp (θ₁^2*(heatPairCountCompression t u x y b).trace-θ₁*rPlus))+
      ENNReal.ofReal (Real.exp (θ₂^2*(heatPairCountCompression t u x y a).trace-θ₂*rMinus)) := by
  rw [show {z : Fin n → ℝ | z i.rev < a ∨ b < z i.rev}={z | b < z i.rev} ∪ {z | z i.rev < a} by ext z; exact or_comm]
  exact (measure_union_le _ _).trans (add_le_add
    (bridge_upper_rank_tail_of_count hn ht hu hx hy i b rPlus hPlus hθ₁)
    (bridge_lower_rank_tail_of_count hn ht hu hx hy i a rMinus hMinus hθ₂))

/-- Count-mean control at a deterministic quantile profile yields its
rank-shifted bridge brackets with an explicit Gaussian probability. -/
theorem bridge_rank_bracket_of_quantile_mean_control
    {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (γ : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hMean : ∀ j < n,|(heatPairCountCompression t u x y (γ j)).trace-((j:ℝ)+1/2)| ≤ E)
    (i : Fin n) (d : ℕ) (hLower : d ≤ i.val) (hUpper : i.val+d < n)
    (hD : E ≤ (d:ℝ)+1/2) :
    dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
      {z | z i.rev < γ (i.val+d) ∨ γ (i.val-d) < z i.rev} ≤
      ENNReal.ofReal (2*Real.exp (-((d:ℝ)+1/2-E)^2/(4*((i.val:ℝ)+(d:ℝ)+1+E)))) := by
  let V := (i.val:ℝ)+(d:ℝ)+1+E
  let r := (d:ℝ)+1/2-E
  let θ := r/(2*V)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; linarith only [hD]
  have hRL : r ≤ 2*V := by
    dsimp only [r,V]
    linarith only [hE,Nat.cast_nonneg (α := ℝ) i.val,Nat.cast_nonneg (α := ℝ) d]
  have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hr (by positivity),
    (div_le_one (by positivity : 0 < 2*V)).mpr hRL⟩
  have hMinus := abs_le.mp (hMean (i.val+d) hUpper)
  have hPlus := abs_le.mp (hMean (i.val-d) (by omega))
  rw [Nat.cast_sub hLower] at hPlus
  rw [Nat.cast_add] at hMinus
  have hP : (heatPairCountCompression t u x y (γ (i.val-d))).trace+r ≤ (i.val:ℝ)+1 := by
    dsimp only [r]
    linarith only [hPlus.2]
  have hM : (i.val:ℝ)+r ≤ (heatPairCountCompression t u x y (γ (i.val+d))).trace := by
    dsimp only [r]
    linarith only [hMinus.1]
  have hEq : θ^2*V-θ*r= -r^2/(4*V) := by
    dsimp only [θ]
    field_simp
    <;> ring
  have hBound (j : ℕ) (hJ : (heatPairCountCompression t u x y (γ j)).trace ≤ V) :
      θ^2*(heatPairCountCompression t u x y (γ j)).trace-θ*r ≤ -r^2/(4*V) := by
    have h := mul_le_mul_of_nonneg_left hJ (sq_nonneg θ)
    linarith only [h,hEq]
  have hPb : (heatPairCountCompression t u x y (γ (i.val-d))).trace ≤ V := by
    dsimp only [V]
    linarith only [hPlus.2,Nat.cast_nonneg (α := ℝ) d]
  have hMb : (heatPairCountCompression t u x y (γ (i.val+d))).trace ≤ V := by
    dsimp only [V]
    linarith only [hMinus.2]
  have h := bridge_rank_bracket_tail_of_counts hn ht hu hx hy i _ _ r r hP hM hθ hθ
  refine h.trans ((add_le_add
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hBound _ hPb)))
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hBound _ hMb)))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  dsimp only [r,V]
  ring

end
end AggarwalHuang

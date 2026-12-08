import AggarwalHuang.DysonDescentGraphSourceRank
import AggarwalHuang.DysonRightCountSourceResidues

/-! # Actual noncentral graph poles and the balanced source sum

At a source away from the graph's real endpoint, its side is locally constant.
The actual graph transform therefore has the left or right Gaussian-Lagrange
residue on that neighborhood.  The balanced central coefficient is the average
of those two branches.  Its unweighted sum is the count-mean error; no squared
arm weight is replaced or estimated here.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2400000

private theorem tendsto_source_mul_simple_residue_sum
    {A : Type*} {l : Filter A} {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (a : Fin n → ℂ) (i : Fin n) (W : A → ℂ)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) (hAway : ∀ᶠ q in l,W q ≠ (x i:ℂ)) :
    Tendsto (fun q => (W q-(x i:ℂ))*(∑ j,a j/(W q-(x j:ℂ)))) l (𝓝 (a i)) := by
  classical
  have hEach (j : Fin n) : Tendsto (fun q => (W q-(x i:ℂ))*(a j/(W q-(x j:ℂ)))) l
      (𝓝 (if j=i then a i else 0)) := by
    by_cases he : j=i
    · subst j
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [hAway] with q hq
      field_simp [sub_ne_zero.mpr hq]
    · rw [if_neg he]
      have hNZ : (x i:ℂ)-(x j:ℂ) ≠ 0 := sub_ne_zero.mpr (by
        intro h
        exact he (hx.injective (Complex.ofReal_injective h)).symm)
      have hC : ContinuousAt (fun w : ℂ => (w-(x i:ℂ))*(a j/(w-(x j:ℂ)))) (x i:ℂ) :=
        (continuousAt_id.sub continuousAt_const).mul
          (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hNZ)
      simpa only [Function.comp_def,sub_self,zero_mul] using hC.tendsto.comp hEnd
  have hSum := tendsto_finsetSum Finset.univ (fun j _ => hEach j)
  simpa only [←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hSum

theorem tendsto_source_mul_graphCount_left_residue
    {A : Type*} {l : Filter A} {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (hx : StrictMono x) {t : ℝ} (ht : 0 < t) (E c : ℝ)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hV : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hSource : ∀ i,x i < c) (i : Fin n) (W : A → ℂ)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) (hNonreal : ∀ᶠ q in l,(W q).im ≠ 0)
    (hLeft : ∀ᶠ q in l,(W q).re < (G.path (W q).im).re) :
    Tendsto (fun q => (W q-(x i:ℂ))*dysonGraphCountIntegrand x t E G (W q)) l
      (𝓝 (dysonCountSourceResidue x t E c i)) := by
  let R := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c)
  have hRC : ContinuousAt R (x i:ℂ) :=
    ((differentiableOn_dysonCountSourceNewtonRemainder x ht E c hSource) (x i:ℂ)
      (hSource i)).differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (hSource i)) |>.continuousAt
  have hNum : Tendsto (fun q => W q-(x i:ℂ)) l (𝓝 0) := by
    simpa only [sub_self] using hEnd.sub_const (x i:ℂ)
  have hR : Tendsto (fun q => (W q-(x i:ℂ))*R (W q)) l (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using hNum.mul (hRC.tendsto.comp hEnd)
  have hAway : ∀ᶠ q in l,W q ≠ (x i:ℂ) := hNonreal.mono fun q hq he =>
    hq (by rw [he];exact Complex.ofReal_im _)
  have hS := tendsto_source_mul_simple_residue_sum x hx (dysonCountSourceResidue x t E c) i W hEnd hAway
  have hT := hR.add hS
  simp only [zero_add] at hT
  apply hT.congr'
  have hRe : ∀ᶠ q in l,(W q).re < c :=
    (Complex.continuous_re.continuousAt.tendsto.comp hEnd).eventually (gt_mem_nhds (hSource i))
  filter_upwards [hRe,hNonreal,hLeft] with q hq hN hL
  rw [dyson_left_graphCount_eq_sourceNewtonRemainder_add_simpleResidues x hx ht E c G hB hV hM hL hq hN]
  ring

theorem tendsto_source_mul_graphCount_right_residue
    {A : Type*} {l : Filter A} {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (hx : StrictMono x) {t : ℝ} (ht : 0 < t) (E c : ℝ)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hV : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hSource : ∀ i,x i < c) (i : Fin n) (W : A → ℂ)
    (hEnd : Tendsto W l (𝓝 (x i:ℂ))) (hNonreal : ∀ᶠ q in l,(W q).im ≠ 0)
    (hRight : ∀ᶠ q in l,(G.path (W q).im).re < (W q).re) :
    Tendsto (fun q => (W q-(x i:ℂ))*dysonGraphCountIntegrand x t E G (W q)) l
      (𝓝 (dysonCountSourceResidue x t E c i-(2*Real.pi*I:ℂ))) := by
  let R := dysonCountRightAnalyticRemainder x t E c
  have hRC : ContinuousAt R (x i:ℂ) :=
    ((differentiableOn_dysonCountRightAnalyticRemainder x ht E c hSource) (x i:ℂ)
      (hSource i)).differentiableAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (hSource i)) |>.continuousAt
  have hNum : Tendsto (fun q => W q-(x i:ℂ)) l (𝓝 0) := by
    simpa only [sub_self] using hEnd.sub_const (x i:ℂ)
  have hR : Tendsto (fun q => (W q-(x i:ℂ))*R (W q)) l (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using hNum.mul (hRC.tendsto.comp hEnd)
  have hAway : ∀ᶠ q in l,W q ≠ (x i:ℂ) := hNonreal.mono fun q hq he =>
    hq (by rw [he];exact Complex.ofReal_im _)
  have hS := tendsto_source_mul_simple_residue_sum x hx (dysonCountRightSourceResidue x t E c) i W hEnd hAway
  have hT := hR.add hS
  simp only [zero_add,dysonCountRightSourceResidue] at hT
  apply hT.congr'
  have hRe : ∀ᶠ q in l,(W q).re < c :=
    (Complex.continuous_re.continuousAt.tendsto.comp hEnd).eventually (gt_mem_nhds (hSource i))
  filter_upwards [hRe,hNonreal,hRight] with q hq hN hR
  rw [dyson_right_graphCount_eq_analyticRemainder_add_simpleResidues x hx ht E c G hB hV hM hR hq hN]
  simp only [R,dysonCountRightSourceResidue]
  ring

theorem tendsto_source_mul_graphCount_noncentral_residue
    {A : Type*} {l : Filter A} {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (hx : StrictMono x) {t : ℝ} (ht : 0 < t) (E c : ℝ)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hV : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hSource : ∀ i,x i < c) (node i : Fin n) (hNode : G.path 0=(x node:ℂ)) (hi : i ≠ node)
    (W : A → ℂ) (hEnd : Tendsto W l (𝓝 (x i:ℂ)))
    (hNonreal : ∀ᶠ q in l,(W q).im ≠ 0) :
    Tendsto (fun q => (W q-(x i:ℂ))*dysonGraphCountIntegrand x t E G (W q)) l
      (𝓝 (dysonCountSourceResidue x t E c i-
        if x node < x i then (2*Real.pi*I:ℂ) else 0)) := by
  have hGEnd : Tendsto (fun q => (G.path (W q).im).re) l (𝓝 (x node)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (G.continuous_path.continuousAt.tendsto.comp (Complex.continuous_im.continuousAt.tendsto.comp hEnd))
    simpa only [Function.comp_def,Complex.ofReal_im,hNode,Complex.ofReal_re] using h
  have hWEnd := Complex.continuous_re.continuousAt.tendsto.comp hEnd
  by_cases hRight : x node < x i
  · rw [if_pos hRight]
    apply tendsto_source_mul_graphCount_right_residue x hx ht E c G hB hV hM hSource i W hEnd hNonreal
    have hD : Tendsto (fun q => (W q).re-(G.path (W q).im).re) l (𝓝 (x i-x node)) := by
      simpa only [Complex.ofReal_re,Function.comp_apply] using hWEnd.sub hGEnd
    exact (hD.eventually (lt_mem_nhds (sub_pos.mpr hRight))).mono (fun q hq => sub_pos.mp hq)
  · rw [if_neg hRight,sub_zero]
    have hLeft : x i < x node := lt_of_le_of_ne (le_of_not_gt hRight) (fun he => hi (hx.injective he))
    apply tendsto_source_mul_graphCount_left_residue x hx ht E c G hB hV hM hSource i W hEnd hNonreal
    have hD : Tendsto (fun q => (G.path (W q).im).re-(W q).re) l (𝓝 (x node-x i)) := by
      simpa only [Complex.ofReal_re,Function.comp_apply] using hGEnd.sub hWEnd
    exact (hD.eventually (lt_mem_nhds (sub_pos.mpr hLeft))).mono (fun q hq => sub_pos.mp hq)

/-- The central value is the arithmetic average of the true two branch residues. -/
def dysonGraphBalancedSourceResidue {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ)
    (node i : Fin n) : ℂ :=
  dysonCountSourceResidue x t E c i-
    (if x node < x i then (2*Real.pi*I:ℂ) else 0)-
    (if i=node then (Real.pi*I:ℂ) else 0)

theorem sum_dysonGraphBalancedSourceResidue_eq_mean_sub_source_count
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c)
    (hInside : ∀ i,|x i| < r) (E : ℝ) (node : Fin n) :
    (∑ i,dysonGraphBalancedSourceResidue x t E c node i)=
      (2*Real.pi*I:ℂ)*((deformedDysonCountMean t x E:ℂ)-(gueCountAbove (x node) x:ℂ)-1/2) := by
  classical
  have hCount : (∑ i : Fin n,if x node < x i then (2*Real.pi*I:ℂ) else 0)=
      (2*Real.pi*I:ℂ)*(gueCountAbove (x node) x:ℂ) := by
    simp only [gueCountAbove,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  simp only [dysonGraphBalancedSourceResidue,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,hCount,sum_dysonCountSourceResidue_eq_countMean x ht hr hc hx hInside E]
  ring

namespace DysonDescentGraphPhaseData

theorem balanced_source_sum_eq_mean_half_phase_error {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹} (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2) {r c : ℝ} (hr : 0 < r) (hc : r < c)
    (hInside : ∀ i,|x i| < r) :
    ∃ node : Fin (m+1),D.graph.path 0=(x node:ℂ) ∧ node.val=m-k ∧
      (∑ i,dysonGraphBalancedSourceResidue x t (dysonGraphEdge t x u v) c node i)=
        (2*Real.pi*I:ℂ)*((deformedDysonCountMean t x (dysonGraphEdge t x u v):ℂ)-(k:ℂ)-1/2) := by
  obtain ⟨node,hNode,hIndex,hCount⟩ := D.source_index_of_phase_band hx k hBand
  exact ⟨node,hNode,hIndex,by
    rw [sum_dysonGraphBalancedSourceResidue_eq_mean_sub_source_count x hx ht hr hc hInside,hCount]⟩

end DysonDescentGraphPhaseData
end
end AggarwalHuang

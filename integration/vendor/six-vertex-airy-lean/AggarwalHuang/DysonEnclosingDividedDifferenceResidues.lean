import AggarwalHuang.DysonGraphActualSourceResidues
import AggarwalHuang.DysonSourceWeightedSelfPair
import AggarwalHuang.DysonHolomorphicDividedDifferencePair
import AggarwalHuang.CompactLeftHalfPlaneBall

/-! # Closed native self-pairs convert every pole to its unweighted residue

The genuine enclosing-contour simple-pole identity suffices.  No Jordan or
boundary principal-value assertion is used.  This identifies a closed object;
the separate open left-minus-right self-pair comparison is not asserted.
-/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2800000

def nativeEnclosingDividedDifferenceSelfPair {a b : ℝ}
    (Γ : DysonEnclosingContour a b) (H : ℂ → ℂ) : ℂ :=
  nativeDividedDifferencePair Γ.lower Γ.lower H-nativeDividedDifferencePair Γ.lower Γ.upper H-
    nativeDividedDifferencePair Γ.upper Γ.lower H+nativeDividedDifferencePair Γ.upper Γ.upper H

private theorem enclosing_source_avoids {a b s : ℝ} (Γ : DysonEnclosingContour a b)
    (hs : s ∈ Ioo a b) :
    (s:ℂ) ∉ Γ.lower.path '' Icc a b ∧ (s:ℂ) ∉ Γ.upper.path '' Icc a b := by
  constructor
  · rintro ⟨q,hq,he⟩
    rcases hq.1.eq_or_lt with rfl|hL
    · rw [Γ.lower_start] at he
      exact hs.1.ne (Complex.ofReal_injective he)
    rcases hq.2.eq_or_lt with rfl|hR
    · rw [Γ.lower_end] at he
      exact hs.2.ne (Complex.ofReal_injective he).symm
    have hI := congrArg Complex.im he
    exact (Γ.lower_im_neg q ⟨hL,hR⟩).ne (by simpa only [Complex.ofReal_im] using hI)
  · rintro ⟨q,hq,he⟩
    rcases hq.1.eq_or_lt with rfl|hL
    · rw [Γ.upper_start] at he
      exact hs.1.ne (Complex.ofReal_injective he)
    rcases hq.2.eq_or_lt with rfl|hR
    · rw [Γ.upper_end] at he
      exact hs.2.ne (Complex.ofReal_injective he).symm
    have hI := congrArg Complex.im he
    exact (Γ.upper_im_pos q ⟨hL,hR⟩).ne' (by simpa only [Complex.ofReal_im] using hI)

theorem nativeEnclosingDividedDifferenceSelfPair_simplePole {a b s : ℝ}
    (Γ : DysonEnclosingContour a b) (hs : s ∈ Ioo a b) (A : ℂ) :
    nativeEnclosingDividedDifferenceSelfPair Γ (fun z => A/(z-(s:ℂ)))=
      -(2*Real.pi*I:ℂ)^2*A := by
  have hab := hs.1.le.trans hs.2.le
  obtain ⟨hL,hU⟩ := enclosing_source_avoids Γ hs
  unfold nativeEnclosingDividedDifferenceSelfPair
  rw [nativeDividedDifferencePair_simplePole hab hab Γ.lower Γ.lower A (s:ℂ) hL hL,
    nativeDividedDifferencePair_simplePole hab hab Γ.lower Γ.upper A (s:ℂ) hL hU,
    nativeDividedDifferencePair_simplePole hab hab Γ.upper Γ.lower A (s:ℂ) hU hL,
    nativeDividedDifferencePair_simplePole hab hab Γ.upper Γ.upper A (s:ℂ) hU hU]
  have hIndex := Γ.integral_simplePole_inside hs
  change Γ.lower.integral (fun z => (z-(s:ℂ))⁻¹)-Γ.upper.integral (fun z => (z-(s:ℂ))⁻¹)=_ at hIndex
  calc
    _ = -A*(Γ.lower.integral (fun z => (z-(s:ℂ))⁻¹)-Γ.upper.integral (fun z => (z-(s:ℂ))⁻¹))^2 := by ring
    _ = _ := by rw [hIndex];ring

theorem nativeEnclosingDividedDifferenceSelfPair_eq_zero_of_left_holomorphic
    {a b c : ℝ} (hab : a ≤ b) (Γ : DysonEnclosingContour a b) (hbc : b < c)
    (R : ℂ → ℂ) (hR : DifferentiableOn ℂ R {z : ℂ | z.re < c}) :
    nativeEnclosingDividedDifferenceSelfPair Γ R=0 := by
  let K := Γ.lower.path '' Icc a b ∪ Γ.upper.path '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn Γ.lower.continuousOn_path).union
    (isCompact_Icc.image_of_continuousOn Γ.upper.continuousOn_path)
  have hLeft : ∀ z ∈ K,z.re < c := by
    rintro z (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)
    · exact (Γ.lower_re_le q hq).trans_lt hbc
    · exact (Γ.upper_re_le q hq).trans_lt hbc
  obtain ⟨r,-,hBall,hBallLeft⟩ := AggarwalHuang.IsCompact.exists_left_halfPlane_ball hK hLeft
  have hRD := hR.mono hBallLeft
  have hLB : Γ.lower.path '' Icc a b ⊆ ball ((c-r:ℝ):ℂ) r := fun z hz => hBall (Or.inl hz)
  have hUB : Γ.upper.path '' Icc a b ⊆ ball ((c-r:ℝ):ℂ) r := fun z hz => hBall (Or.inr hz)
  have hL := nativeDividedDifferencePair_eq_of_same_endpoints_on_ball hab hab hab hab
    Γ.lower Γ.lower Γ.upper Γ.lower hRD hLB hLB hUB hLB
    (Γ.lower_start.trans Γ.upper_start.symm) (Γ.lower_end.trans Γ.upper_end.symm) rfl rfl
  have hU := nativeDividedDifferencePair_eq_of_same_endpoints_on_ball hab hab hab hab
    Γ.lower Γ.upper Γ.upper Γ.upper hRD hLB hUB hUB hUB
    (Γ.lower_start.trans Γ.upper_start.symm) (Γ.lower_end.trans Γ.upper_end.symm) rfl rfl
  unfold nativeEnclosingDividedDifferenceSelfPair
  rw [hL,hU]
  ring

theorem nativeEnclosingDividedDifferenceSelfPair_analytic_add_source_poles
    {n : ℕ} (x : Fin n → ℝ) {a b c : ℝ} (hab : a ≤ b)
    (Γ : DysonEnclosingContour a b) (hbc : b < c) (hInside : ∀ i,x i ∈ Ioo a b)
    (R : ℂ → ℂ) (hR : DifferentiableOn ℂ R {z : ℂ | z.re < c}) (A : Fin n → ℂ) :
    nativeEnclosingDividedDifferenceSelfPair Γ (fun z => R z+∑ i,A i/(z-(x i:ℂ)))=
      -(2*Real.pi*I:ℂ)^2*(∑ i,A i) := by
  classical
  let S := {z : ℂ | z.re < c ∧ ∀ i : Fin n,z ≠ (x i:ℂ)}
  have hS : IsOpen S := (isOpen_lt Complex.continuous_re continuous_const).inter
    (by simpa only [Set.iInter_setOf,id_eq] using
      (isOpen_iInter_of_finite (fun i : Fin n =>
        isOpen_ne_fun continuous_id (continuous_const : Continuous (fun _ : ℂ => (x i:ℂ))))))
  have hFi (i : Fin n) : DifferentiableOn ℂ (fun z => A i/(z-(x i:ℂ))) S := by
    intro z hz
    exact ((differentiableAt_const _).div (differentiableAt_id.sub_const (x i:ℂ))
      (sub_ne_zero.mpr (hz.2 i))).differentiableWithinAt
  have hSum : DifferentiableOn ℂ (fun z => ∑ i,A i/(z-(x i:ℂ))) S :=
    DifferentiableOn.fun_sum (fun i _ => hFi i)
  have hRM : DifferentiableOn ℂ R S := hR.mono (fun _ hz => hz.1)
  have hL : Γ.lower.path '' Icc a b ⊆ S := by
    rintro z hz
    refine ⟨?_,?_⟩
    · obtain ⟨q,hq,rfl⟩ := hz
      exact (Γ.lower_re_le q hq).trans_lt hbc
    · intro i he
      exact (enclosing_source_avoids Γ (hInside i)).1 (he ▸ hz)
  have hU : Γ.upper.path '' Icc a b ⊆ S := by
    rintro z hz
    refine ⟨?_,?_⟩
    · obtain ⟨q,hq,rfl⟩ := hz
      exact (Γ.upper_re_le q hq).trans_lt hbc
    · intro i he
      exact (enclosing_source_avoids Γ (hInside i)).2 (he ▸ hz)
  have hSplit : nativeEnclosingDividedDifferenceSelfPair Γ (fun z => R z+∑ i,A i/(z-(x i:ℂ)))=
      nativeEnclosingDividedDifferenceSelfPair Γ R+
        ∑ i,nativeEnclosingDividedDifferenceSelfPair Γ (fun z => A i/(z-(x i:ℂ))) := by
    unfold nativeEnclosingDividedDifferenceSelfPair
    rw [nativeDividedDifferencePair_add_on_open hab hab Γ.lower Γ.lower hS hRM hSum hL hL,
      nativeDividedDifferencePair_add_on_open hab hab Γ.lower Γ.upper hS hRM hSum hL hU,
      nativeDividedDifferencePair_add_on_open hab hab Γ.upper Γ.lower hS hRM hSum hU hL,
      nativeDividedDifferencePair_add_on_open hab hab Γ.upper Γ.upper hS hRM hSum hU hU]
    rw [nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hab Γ.lower Γ.lower _ hS (fun i _ => hFi i) hL hL,
      nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hab Γ.lower Γ.upper _ hS (fun i _ => hFi i) hL hU,
      nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hab Γ.upper Γ.lower _ hS (fun i _ => hFi i) hU hL,
      nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hab Γ.upper Γ.upper _ hS (fun i _ => hFi i) hU hU]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  rw [hSplit,nativeEnclosingDividedDifferenceSelfPair_eq_zero_of_left_holomorphic hab Γ hbc R hR,zero_add]
  simp_rw [nativeEnclosingDividedDifferenceSelfPair_simplePole Γ (hInside _) ]
  rw [Finset.mul_sum]

def dysonBalancedSourceContinuation {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ)
    (node : Fin n) (z : ℂ) : ℂ :=
  finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) z+
    ∑ i,dysonGraphBalancedSourceResidue x t E c node i/(z-(x i:ℂ))

theorem dyson_balanced_source_closed_self_pair_eq_countMean_error
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t r c a b : ℝ} (ht : 0 < t) (hr : 0 < r) (hrc : r < c)
    (hRadius : ∀ i,|x i| < r) (E : ℝ) (node : Fin n)
    (hab : a ≤ b) (Γ : DysonEnclosingContour a b) (hbc : b < c)
    (hInside : ∀ i,x i ∈ Ioo a b) :
    nativeEnclosingDividedDifferenceSelfPair Γ (dysonBalancedSourceContinuation x t E c node)=
      (8*Real.pi^3*I:ℂ)*((deformedDysonCountMean t x E:ℂ)-(gueCountAbove (x node) x:ℂ)-1/2) := by
  have hSource (i : Fin n) : x i < c := (hInside i).2.trans hbc
  unfold dysonBalancedSourceContinuation
  rw [nativeEnclosingDividedDifferenceSelfPair_analytic_add_source_poles x hab Γ hbc hInside _
    (differentiableOn_dysonCountSourceNewtonRemainder x ht E c hSource),
    sum_dysonGraphBalancedSourceResidue_eq_mean_sub_source_count x hx ht hr hrc hRadius E node]
  simp only [mul_pow,Complex.I_sq]
  ring

namespace DysonDescentGraphPhaseData

theorem balanced_closed_self_pair_eq_half_phase_error {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹} (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2) {r c a b : ℝ} (hr : 0 < r) (hrc : r < c)
    (hRadius : ∀ i,|x i| < r) (hab : a ≤ b) (Γ : DysonEnclosingContour a b)
    (hbc : b < c) (hInside : ∀ i,x i ∈ Ioo a b) :
    ∃ node : Fin (m+1),D.graph.path 0=(x node:ℂ) ∧ node.val=m-k ∧
      nativeEnclosingDividedDifferenceSelfPair Γ
        (dysonBalancedSourceContinuation x t (dysonGraphEdge t x u v) c node)=
        (8*Real.pi^3*I:ℂ)*((deformedDysonCountMean t x (dysonGraphEdge t x u v):ℂ)-(k:ℂ)-1/2) := by
  obtain ⟨node,hNode,hIndex,hCount⟩ := D.source_index_of_phase_band hx k hBand
  exact ⟨node,hNode,hIndex,by
    rw [dyson_balanced_source_closed_self_pair_eq_countMean_error x hx ht hr hrc hRadius _ node hab Γ hbc hInside,hCount]⟩

end DysonDescentGraphPhaseData

end
end AggarwalHuang

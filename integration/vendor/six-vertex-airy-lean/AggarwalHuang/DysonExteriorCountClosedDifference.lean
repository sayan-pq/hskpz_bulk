import AggarwalHuang.DysonEnclosingDividedDifferenceResidues

/-! # The raw exterior count difference has exactly the difference of count means as its closed residue sum -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2800000

theorem dyson_exterior_count_eq_newton_remainder_add_source_residues
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    (t E c : ℝ) {z : ℂ} (hAvoid : ∀ i,z ≠ (x i:ℂ)) :
    I*dysonVerticalCountKernel x t E c z=
      finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) z+
        ∑ i,dysonCountSourceResidue x t E c i/(z-(x i:ℂ)) := by
  rw [dysonVerticalCountKernel_eq_holomorphicNumerator_div_sourcePolynomial,
    ←finiteNodeDenominator_dysonCountSourceNodes]
  have hNo : ∀ a ∈ dysonCountSourceNodes x,z ≠ a := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hAvoid i
  rw [finiteNode_newton_pole_decomposition _ _ hNo]
  congr 1
  exact finiteNodeNewtonPolePart_ofFn_eq_sum_simplePoles (fun i => (x i:ℂ))
    (fun i j h => hx.injective (Complex.ofReal_injective h)) _ hAvoid

theorem dyson_exterior_count_closed_difference_eq_countMean_difference
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t r c a b : ℝ} (ht : 0 < t) (hr : 0 < r) (hrc : r < c)
    (hRadius : ∀ i,|x i| < r) (E₁ E₂ : ℝ)
    (hab : a ≤ b) (Γ : DysonEnclosingContour a b) (hbc : b < c)
    (hInside : ∀ i,x i ∈ Ioo a b) :
    nativeEnclosingDividedDifferenceSelfPair Γ
      (fun z => I*dysonVerticalCountKernel x t E₁ c z-I*dysonVerticalCountKernel x t E₂ c z)=
      (8*Real.pi^3*I:ℂ)*((deformedDysonCountMean t x E₁:ℂ)-(deformedDysonCountMean t x E₂:ℂ)) := by
  let R := fun z =>
    finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E₁ c) z-
      finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E₂ c) z
  let A := fun i => dysonCountSourceResidue x t E₁ c i-dysonCountSourceResidue x t E₂ c i
  let H := fun z => I*dysonVerticalCountKernel x t E₁ c z-I*dysonVerticalCountKernel x t E₂ c z
  let F := fun z => R z+∑ i,A i/(z-(x i:ℂ))
  have hNear (z : ℂ) (hz : ∀ i,z ≠ (x i:ℂ)) : H =ᶠ[𝓝 z] F := by
    have hOpen : IsOpen {w : ℂ | ∀ i : Fin n,w ≠ (x i:ℂ)} := by
      simpa only [Set.iInter_setOf,id_eq] using
        isOpen_iInter_of_finite (fun i : Fin n => isOpen_ne_fun continuous_id
          (continuous_const : Continuous (fun _ : ℂ => (x i:ℂ))))
    filter_upwards [hOpen.mem_nhds hz] with w hw
    dsimp only [H,F,R,A]
    rw [dyson_exterior_count_eq_newton_remainder_add_source_residues x hx t E₁ c hw,
      dyson_exterior_count_eq_newton_remainder_add_source_residues x hx t E₂ c hw]
    simp only [sub_div,Finset.sum_sub_distrib]
    ring
  have hAvoid (e : Bool) (z : ℂ)
      (hz : z ∈ (if e then Γ.lower else Γ.upper).path '' Icc a b) (i : Fin n) : z ≠ (x i:ℂ) := by
    obtain ⟨q,hq,rfl⟩ := hz
    cases e
    · change Γ.upper.path q ≠ (x i:ℂ)
      rcases hq.1.eq_or_lt with rfl|hLo
      · rw [Γ.upper_start]
        exact_mod_cast (hInside i).1.ne
      rcases hq.2.eq_or_lt with rfl|hHi
      · rw [Γ.upper_end]
        exact_mod_cast (hInside i).2.ne'
      intro he
      have hIm := congrArg Complex.im he
      exact (Γ.upper_im_pos q ⟨hLo,hHi⟩).ne' (by simpa only [Complex.ofReal_im] using hIm)
    · change Γ.lower.path q ≠ (x i:ℂ)
      rcases hq.1.eq_or_lt with rfl|hLo
      · rw [Γ.lower_start]
        exact_mod_cast (hInside i).1.ne
      rcases hq.2.eq_or_lt with rfl|hHi
      · rw [Γ.lower_end]
        exact_mod_cast (hInside i).2.ne'
      intro he
      have hIm := congrArg Complex.im he
      exact (Γ.lower_im_neg q ⟨hLo,hHi⟩).ne (by simpa only [Complex.ofReal_im] using hIm)
  have hPair (e f : Bool) : nativeDividedDifferencePair
      (if e then Γ.lower else Γ.upper) (if f then Γ.lower else Γ.upper) H=
      nativeDividedDifferencePair (if e then Γ.lower else Γ.upper) (if f then Γ.lower else Γ.upper) F := by
    apply nativeDividedDifferencePair_congr_on_paths hab hab _ _
    intro z hz w hw
    exact dslope_congr_of_eventuallyEq (hNear z (hAvoid e z hz)) (hNear w (hAvoid f w hw))
  have hClosed : nativeEnclosingDividedDifferenceSelfPair Γ H=nativeEnclosingDividedDifferenceSelfPair Γ F := by
    unfold nativeEnclosingDividedDifferenceSelfPair
    have h11 := hPair true true
    have h10 := hPair true false
    have h01 := hPair false true
    have h00 := hPair false false
    simp only [Bool.false_eq_true,if_false,if_true] at h11 h10 h01 h00
    rw [h11,h10,h01,h00]
  have hSource (i : Fin n) : x i < c := (hInside i).2.trans hbc
  have hR : DifferentiableOn ℂ R {z : ℂ | z.re < c} :=
    (differentiableOn_dysonCountSourceNewtonRemainder x ht E₁ c hSource).sub
      (differentiableOn_dysonCountSourceNewtonRemainder x ht E₂ c hSource)
  change nativeEnclosingDividedDifferenceSelfPair Γ H=_
  rw [hClosed,nativeEnclosingDividedDifferenceSelfPair_analytic_add_source_poles x hab Γ hbc hInside R hR A]
  simp only [A,Finset.sum_sub_distrib]
  rw [sum_dysonCountSourceResidue_eq_countMean x ht hr hrc hx hRadius E₁,
    sum_dysonCountSourceResidue_eq_countMean x ht hr hrc hx hRadius E₂]
  simp only [mul_pow,Complex.I_sq]
  ring

end
end AggarwalHuang

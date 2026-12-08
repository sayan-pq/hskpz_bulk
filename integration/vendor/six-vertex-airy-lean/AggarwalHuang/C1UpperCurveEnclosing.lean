import AggarwalHuang.DysonAffineVerticalArc
import AggarwalHuang.DysonNativeCappedEnclosing

/-!
# Closing a smooth upper curve by its actual vertical caps
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1400000

theorem exists_dyson_enclosing_from_c1_upper_core_with_paths (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (hUpper : ∀ r,0 < (S r).im)
    {a b : ℝ} (hab : a ≤ b) (hEnds : (S a).re < (S b).re)
    (hBound : ∀ r ∈ Icc a b,(S r).re ≤ (S b).re) :
    let A := (S a).re
    let B := (S b).re
    let pA := (S a).im
    let pB := (S b).im
    ∃ Γ : DysonEnclosingContour A B,Γ.lower=Γ.upper.conjugate ∧
      ∃ c d : ℝ,A < c ∧ c < d ∧ d < B ∧
      (∀ q ∈ Icc A c,Γ.upper.path q=verticalLinePoint A (affineIntervalParameter 0 pA A c q)) ∧
      (∀ q ∈ Icc c d,Γ.upper.path q=S (affineIntervalParameter a b c d q)) ∧
      (∀ q ∈ Icc d B,Γ.upper.path q=verticalLinePoint B (affineIntervalParameter pB 0 d B q)) ∧
      ∀ f : ℂ → ℂ,ContinuousOn f
        (verticalLinePoint A '' Icc 0 pA ∪ S '' Icc a b ∪ verticalLinePoint B '' Icc 0 pB) →
      Γ.upper.integral f=((VerticalGraph.vertical A).arc 0 pA).integral f+
        (c1DysonContourArc S hDiff hDeriv a b).integral f-
          ((VerticalGraph.vertical B).arc 0 pB).integral f := by
  intro A B pA pB
  have hpA : 0 < pA := hUpper a
  have hpB : 0 < pB := hUpper b
  have hAB : A < B := hEnds
  let c := (2*A+B)/3
  let d := (A+2*B)/3
  have hAc : A < c := by dsimp only [c];linarith only [hAB]
  have hcd : c < d := by dsimp only [c,d];linarith only [hAB]
  have hdB : d < B := by dsimp only [d];linarith only [hAB]
  let L := affineVerticalDysonContourArc A 0 pA A c hAc
  let M := orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd
  let R := affineVerticalDysonContourArc B pB 0 d B hdB
  have hLM : L.path c=M.path c := by
    simp only [L,M,affineVerticalDysonContourArc_path,orientedAffineDysonContourArc_path,
      affineIntervalParameter_right 0 pA A c hAc.ne,affineIntervalParameter_left]
    exact Complex.re_add_im (S a)
  have hMR : M.path d=R.path d := by
    simp only [M,R,affineVerticalDysonContourArc_path,orientedAffineDysonContourArc_path,
      affineIntervalParameter_right a b c d hcd.ne,affineIntervalParameter_left]
    exact (Complex.re_add_im (S b)).symm
  have hMStart : HasDerivWithinAt M.path (M.velocity c) (Ioi c) c :=
    (hasDerivAt_orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd ⟨le_rfl,hcd.le⟩).hasDerivWithinAt
  have hRStart : HasDerivWithinAt R.path (R.velocity d) (Ioi d) d :=
    (hasDerivAt_affineVerticalDysonContourArc B pB 0 d B hdB ⟨le_rfl,hdB.le⟩).hasDerivWithinAt
  have hLStart : L.path A=(A:ℂ) := by
    simp only [L,affineVerticalDysonContourArc_path,affineIntervalParameter_left,verticalLinePoint,
      Complex.ofReal_zero,zero_mul,add_zero]
  have hREnd : R.path B=(B:ℂ) := by
    simp only [R,affineVerticalDysonContourArc_path,affineIntervalParameter_right pB 0 d B hdB.ne,
      verticalLinePoint,Complex.ofReal_zero,zero_mul,add_zero]
  have hLUpper (q : ℝ) (hq : q ∈ Ioc A c) : 0 < (L.path q).im := by
    simp only [L,affineVerticalDysonContourArc_path,verticalLinePoint_im,affineIntervalParameter,
      sub_zero,zero_add]
    exact div_pos (mul_pos hpA (sub_pos.mpr hq.1)) (sub_pos.mpr hAc)
  have hMUpper (q : ℝ) (_hq : q ∈ Icc c d) : 0 < (M.path q).im := hUpper _
  have hRUpper (q : ℝ) (hq : q ∈ Ico d B) : 0 < (R.path q).im := by
    simp only [R,affineVerticalDysonContourArc_path,verticalLinePoint_im]
    have hEq : affineIntervalParameter pB 0 d B q=pB*(B-q)/(B-d) := by
      unfold affineIntervalParameter
      field_simp [(sub_pos.mpr hdB).ne']
      ring
    rw [hEq]
    exact div_pos (mul_pos hpB (sub_pos.mpr hq.2)) (sub_pos.mpr hdB)
  have hLRight (q : ℝ) (_hq : q ∈ Icc A c) : (L.path q).re ≤ B := by
    simpa only [L,affineVerticalDysonContourArc_path,verticalLinePoint_re] using hAB.le
  have hMRight (q : ℝ) (hq : q ∈ Icc c d) : (M.path q).re ≤ B := by
    have hMap := affineIntervalParameter_mapsTo hab hcd hq
    exact hBound _ hMap
  have hRRight (q : ℝ) (_hq : q ∈ Icc d B) : (R.path q).re ≤ B := by
    simp only [R,affineVerticalDysonContourArc_path,verticalLinePoint_re,le_refl]
  obtain ⟨Γ,hLower,hLPath,hMPath,hRPath,hIntegral⟩ :=
    exists_dyson_enclosing_from_three_native_arcs hAc.le hcd.le hdB.le L M R hLM hMR hMStart hRStart
      hLStart hREnd hLUpper hMUpper hRUpper hLRight hMRight hRRight
  refine ⟨Γ,hLower,c,d,hAc,hcd,hdB,hLPath,hMPath,hRPath,?_⟩
  intro f hf
  have hLI : L.path '' Icc A c ⊆ verticalLinePoint A '' Icc 0 pA := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨affineIntervalParameter 0 pA A c q,affineIntervalParameter_mapsTo hpA.le hAc hq,rfl⟩
  have hMI : M.path '' Icc c d ⊆ S '' Icc a b := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨affineIntervalParameter a b c d q,affineIntervalParameter_mapsTo hab hcd hq,rfl⟩
  have hRI : R.path '' Icc d B ⊆ verticalLinePoint B '' Icc 0 pB := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨affineIntervalParameter pB 0 d B q,?_,rfl⟩
    simpa only [uIcc_of_ge hpB.le] using affineIntervalParameter_mapsTo_uIcc (a := pB) (b := 0) hdB hq
  have hfNative : ContinuousOn f (L.path '' Icc A c ∪ M.path '' Icc c d ∪ R.path '' Icc d B) := by
    apply hf.mono
    intro z hz
    rcases hz with (hz|hz)|hz
    · exact Or.inl (Or.inl (hLI hz))
    · exact Or.inl (Or.inr (hMI hz))
    · exact Or.inr (hRI hz)
  have hfL : ContinuousOn f (verticalLinePoint A '' Icc 0 pA) := hf.mono (fun _ hz => Or.inl (Or.inl hz))
  have hfM : ContinuousOn f (S '' Icc a b) := hf.mono (fun _ hz => Or.inl (Or.inr hz))
  have hfR : ContinuousOn f (verticalLinePoint B '' Icc 0 pB) := hf.mono (fun _ hz => Or.inr hz)
  have hLIntegral : L.integral f=((VerticalGraph.vertical A).arc 0 pA).integral f :=
    affineVerticalDysonContourArc_integral A 0 pA A c hAc
      (by simpa only [uIcc_of_le hpA.le] using hfL)
  have hMIntegral : M.integral f=(c1DysonContourArc S hDiff hDeriv a b).integral f :=
    orientedAffineDysonContourArc_integral S hDiff hDeriv a b c d hcd
      (by simpa only [uIcc_of_le hab] using hfM)
  have hRIntegral : R.integral f= -((VerticalGraph.vertical B).arc 0 pB).integral f := by
    have h := affineVerticalDysonContourArc_integral B pB 0 d B hdB
      (by simpa only [uIcc_of_ge hpB.le] using hfR)
    apply h.trans
    exact intervalIntegral.integral_symm 0 pB
  rw [hIntegral f hfNative,hLIntegral,hMIntegral,hRIntegral,sub_eq_add_neg]

theorem exists_dyson_enclosing_from_c1_upper_core (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (hUpper : ∀ r,0 < (S r).im)
    {a b : ℝ} (hab : a ≤ b) (hEnds : (S a).re < (S b).re)
    (hBound : ∀ r ∈ Icc a b,(S r).re ≤ (S b).re) :
    let A := (S a).re
    let B := (S b).re
    let pA := (S a).im
    let pB := (S b).im
    ∃ Γ : DysonEnclosingContour A B,Γ.lower=Γ.upper.conjugate ∧
      ∀ f : ℂ → ℂ,ContinuousOn f
        (verticalLinePoint A '' Icc 0 pA ∪ S '' Icc a b ∪ verticalLinePoint B '' Icc 0 pB) →
      Γ.upper.integral f=((VerticalGraph.vertical A).arc 0 pA).integral f+
        (c1DysonContourArc S hDiff hDeriv a b).integral f-
          ((VerticalGraph.vertical B).arc 0 pB).integral f := by
  obtain ⟨Γ,hLower,c,d,hAc,hcd,hdB,hLPath,hMPath,hRPath,hIntegral⟩ :=
    exists_dyson_enclosing_from_c1_upper_core_with_paths S hDiff hDeriv hUpper hab hEnds hBound
  exact ⟨Γ,hLower,hIntegral⟩

end

end AggarwalHuang

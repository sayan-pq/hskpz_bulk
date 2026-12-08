import AggarwalHuang.SmallSupportDysonDensity
import AggarwalHuang.RecenteringOnScale

/-!
# Classical particle locations for the normalized small-support density
-/

namespace AggarwalHuang

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The square-root density bounds, which are deterministic, give the
classical gap of order `(j+1)^(2/3)-(i+1)^(2/3)` after the paper's
`n^(2/3)` spatial rescaling. -/
theorem exists_onScale_quantiles_of_edgeDensity {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b : ℝ} (hLE : L ≤ E) (ha : 0 < a) (hb : 0 < b)
    (hBounds : ∀ y ∈ Icc L E, a*Real.sqrt (E-y) ≤ f y ∧ f y ≤ b*Real.sqrt (E-y))
    (hMass : 1/2 < ∫ y in L..E, f y) (n : ℕ) (hn : 0 < n) :
    ∃ γ : Fin n → ℝ,
      (∀ i : Fin n, i.val < n/2 → γ i ∈ Icc L E ∧
        (∫ y in γ i..E, f y) = ((i.val:ℝ)+1)/n) ∧
      (∀ i j : Fin n, i < j → j.val < n/2 →
        onScaleTime n^2*(γ i-γ j) ≤
          (3*((2/3:ℝ)*b)^(1/3:ℝ)/(2*a))*(onScaleRankHeight j-onScaleRankHeight i)) := by
  classical
  let F (y : ℝ) := ∫ z in y..E, f z
  have hC : Continuous F := continuous_iff_continuousAt.mpr fun y =>
    (intervalIntegral.integral_hasDerivAt_left
      (hf.intervalIntegrable (μ := volume) y E)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt
  have hAnti : AntitoneOn F (Icc L E) := by
    intro u hu v hv huv
    have hS := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) u v) (hf.intervalIntegrable (μ := volume) v E)
    have hNon : 0 ≤ ∫ z in u..v, f z :=
      intervalIntegral.integral_nonneg huv fun z hz =>
        (mul_nonneg ha.le (Real.sqrt_nonneg _)).trans (hBounds z ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩).1
    change F v ≤ F u
    change (∫ z in u..v, f z)+F v=F u at hS
    linarith
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hRank (i : Fin n) (hi : i.val < n/2) : ((i.val:ℝ)+1)/n ≤ 1/2 := by
    have hI : ((i.val:ℝ)+1) ≤ (n/2:ℕ) := by exact_mod_cast (show i.val+1 ≤ n/2 by omega)
    exact (div_le_iff₀ hN).mpr (by
      have h := (Nat.cast_div_le (m := n) (n := 2) (α := ℝ))
      norm_num at h
      linarith [hI,h])
  have hExists (i : Fin n) (hi : i.val < n/2) :
      ∃ y ∈ Icc L E, F y = ((i.val:ℝ)+1)/n := by
    apply intermediate_value_Icc' hLE hC.continuousOn
    refine ⟨?_, (hRank i hi).trans hMass.le⟩
    simp only [F,intervalIntegral.integral_same]
    positivity
  let γ (i : Fin n) := if hi : i.val < n/2 then (hExists i hi).choose else L
  have hLoc (i : Fin n) (hi : i.val < n/2) :
      γ i ∈ Icc L E ∧ F (γ i) = ((i.val:ℝ)+1)/n := by
    simpa only [γ,dif_pos hi] using (hExists i hi).choose_spec
  refine ⟨γ,hLoc,?_⟩
  intro i j hij hj
  have hi : i.val < n/2 := (Fin.lt_def.mp hij).trans hj
  have hI := hLoc i hi
  have hJ := hLoc j hj
  have hOrder : γ j ≤ γ i := by
    by_contra! h
    have hV := hAnti hI.1 hJ.1 h.le
    rw [hI.2,hJ.2,div_le_div_iff_of_pos_right hN] at hV
    have hL : (i.val:ℝ) < j.val := by exact_mod_cast (Fin.lt_def.mp hij)
    linarith
  have hP : 0 < ((i.val:ℝ)+1)/n := by positivity
  have hGap := gap_le_of_squareRootDensity hf ha hb hBounds hJ.1.1 hOrder hI.1.2 hP hI.2 hJ.2
  have hScale : 0 ≤ onScaleTime n^2 := sq_nonneg _
  apply (mul_le_mul_of_nonneg_left hGap hScale).trans_eq
  rw [Real.div_rpow (by positivity : 0 ≤ (j.val:ℝ)+1) hN.le,
    Real.div_rpow (by positivity : 0 ≤ (i.val:ℝ)+1) hN.le,onScaleTime_sq,onScaleRankHeight,onScaleRankHeight]
  have hPow : (n:ℝ)^(2/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  field_simp [hPow]

/-- A continuous comparison density and classical locations exist
uniformly over all of the paper's small rescaled initial data. -/
theorem exists_smallSupport_dysonClassicalLocations :
    ∃ R > (1:ℝ), ∀ (m : ℕ) (x : Fin (m+1) → ℝ), (∀ i, |x i| ≤ (1/100:ℝ)) →
      ∃ (a b : ℝ) (v f : ℝ → ℝ) (γ : Fin (m+1) → ℝ),
        let ξ (u : ℝ) := dysonGraphEdge (criticalCount m)⁻¹ x u (v u)
        let L := ξ (-(3/4:ℝ))
        let E := ξ b
        Continuous v ∧ v a = 0 ∧ v b = 0 ∧ Continuous f ∧
        (∀ u ∈ Icc (-(3/4:ℝ)) b, f (ξ u) = v u/Real.pi) ∧
        (∀ i : Fin (m+1), i.val < (m+1)/2 →
          γ i ∈ Icc L E ∧ (∫ y in γ i..E, f y)=((i.val:ℝ)+1)/criticalCount m) ∧
        (∀ i j : Fin (m+1), i < j → j.val < (m+1)/2 →
          onScaleTime (m+1)^2*(γ i-γ j) ≤ R*(onScaleRankHeight j-onScaleRankHeight i)) := by
  let A : ℝ := 1/(Real.sqrt 30*Real.pi)
  let B : ℝ := Real.sqrt 3/Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let C := 3*((2/3:ℝ)*B)^(1/3:ℝ)/(2*A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1+C,by linarith,?_⟩
  intro m x hx
  obtain ⟨a,b,v,ha,hb,hX,_,hRight,hv,hva,hvb,hMid⟩ := exists_smallSupport_dysonHeightGraph x hx
  have hR : dysonHeightMass x b 0=criticalCount m := (dysonHeightMass_zero x b).trans hRight
  obtain ⟨f,hf,hEq,hBounds,hMass⟩ :=
    exists_smallSupport_dysonDensity_of_heightGraph hx ha.2 hb hv hvb hMid hR
  let ξ (s : ℝ) := dysonGraphEdge (criticalCount m)⁻¹ x s (v s)
  let L := ξ (-(3/4:ℝ))
  let E := ξ b
  have hLE : L ≤ E := by
    have hAnti := strictMonoOn_dysonGraphEdge_along x (inv_pos.mpr (criticalCount_pos m)) hX hv (by
      intro r hr
      simpa only [inv_inv] using hMid r hr)
    exact hAnti.monotoneOn (show -(3/4:ℝ) ∈ Icc a b from ⟨by linarith [ha.2],by linarith [hb.1]⟩)
      (show b ∈ Icc a b from ⟨by linarith [ha.2,hb.1],le_rfl⟩) (by linarith [hb.1])
  obtain ⟨γ,hLoc,hGap⟩ := exists_onScale_quantiles_of_edgeDensity hf hLE hA hB hBounds hMass
    (m+1) (by omega)
  refine ⟨a,b,v,f,γ,hv,hva,hvb,hf,hEq,?_ ,?_⟩
  · intro i hi
    simpa only [L, E, ξ, criticalCount, Nat.cast_add, Nat.cast_one] using hLoc i hi
  · intro i j hij hj
    have hMon : onScaleRankHeight i ≤ onScaleRankHeight j := by
      unfold onScaleRankHeight
      apply Real.rpow_le_rpow (by positivity)
      exact add_le_add_left (Nat.cast_le.mpr (Fin.le_def.mp hij.le)) _
      norm_num
    exact (hGap i j hij hj).trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 1+C)
      (sub_nonneg.mpr hMon))

end
end AggarwalHuang

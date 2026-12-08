import AggarwalHuang.SmallSupportDysonBulkCountMean
import AggarwalHuang.SmallSupportDysonOuterCountMean
import AggarwalHuang.SmallSupportDysonEdgeGeometry
import AggarwalHuang.EmpiricalConvolutionReflection

/-!
# Actual small-source count-mean approximation at every threshold

The bulk contour estimate and the two reflected edge estimates cover
the actual support.  Microscopic outer-tail caps handle every remaining
threshold.  The constant is independent of the number of particles.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem dysonCountMean_freeConvolution_error_reflect {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) (s : ℝ) :
    let N := criticalCount m
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    let νref := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero (reflectDysonSource x)) hτ
    |deformedDysonCountMean N⁻¹ (reflectDysonSource x) (-s)-N*νref.real (Ioi (-s))| =
      |deformedDysonCountMean N⁻¹ x s-N*ν.real (Ioi s)| := by
  intro N hτ ν νref
  have hMean := deformedDysonCountMean_reflectDysonSource (by omega : 1 ≤ m+1)
    (inv_pos.mpr (criticalCount_pos m)) (⟨x,hx⟩ : strictChamber (m+1)) (-s)
  have hTail := empirical_semicircleFreeConvolutionMeasure_reflected_tail x hτ (-s)
  simp only [neg_neg] at hMean hTail
  dsimp only [ν,νref]
  simp_rw [semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici]
  change |deformedDysonCountMean N⁻¹ (reflectDysonSource x) (-s)-
    N*(semicircleFreeConvolutionMeasure (dysonEmpiricalLaw (reflectDysonSource x) : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero (reflectDysonSource x)) hτ).real (Ici (-s))| = _
  rw [hMean,hTail]
  calc
    _ = |-(deformedDysonCountMean N⁻¹ x s-N*ν.real (Ici s))| := by
      apply congrArg abs
      dsimp only [N,criticalCount,ν]
      push_cast
      ring
    _ = _ := abs_neg _

theorem smallSupport_dysonCountMean_error_left_outer_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a s : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hMass : dysonHeightMass x a 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768)
    (hs : s ≤ dysonGraphEdge (criticalCount m)⁻¹ x a 0+30*(criticalCount m)^(-(2/3:ℝ))) :
    let N := criticalCount m
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    |deformedDysonCountMean N⁻¹ x s-N*ν.real (Ioi s)| ≤ 3000000000+(30:ℝ)^(3/2:ℝ) := by
  intro N hτ ν
  have ha' : -a ∈ Icc (99/100:ℝ) (101/100:ℝ) :=
    ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
  have hMass' : dysonHeightMass (reflectDysonSource x) (-a) 0=criticalCount m := by
    rw [dysonHeightMass_reflectDysonSource]
    exact hMass
  have hs' : dysonGraphEdge N⁻¹ (reflectDysonSource x) (-a) 0-30*N^(-(2/3:ℝ)) ≤ -s := by
    rw [dysonGraphEdge_reflectDysonSource]
    linarith only [hs]
  have hBound := smallSupport_dysonCountMean_error_right_outer_le (strictMono_reflectDysonSource hxStrict)
    (abs_reflectDysonSource_le hx) ha' hMass' hSmall hs'
  dsimp only at hBound
  rw [dysonCountMean_freeConvolution_error_reflect hxStrict s] at hBound
  exact hBound

theorem smallSupport_dysonCountMean_error_nearEdge_of_saddle_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ))
    {u v : ℝ} (hv : 0 < v) (hvSmall : v < 1/16)
    (hMass : dysonHeightMass x u v=criticalCount m) (hNv : 1 ≤ criticalCount m*v^3) :
    let N := criticalCount m
    let y := dysonGraphEdge N⁻¹ x u v
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    |deformedDysonCountMean N⁻¹ x y-N*ν.real (Ioi y)| ≤ 3000000000 := by
  intro N y hτ ν
  by_cases hu : 0 ≤ u
  · exact abs_smallSupport_dysonCountMean_sub_freeMass_le hxStrict hx hu hv hvSmall hMass hNv
  · have hu' : 0 ≤ -u := by linarith only [hu]
    have hMass' : dysonHeightMass (reflectDysonSource x) (-u) v=criticalCount m := by
      rw [dysonHeightMass_reflectDysonSource]
      exact hMass
    have hBound := abs_smallSupport_dysonCountMean_sub_freeMass_le
      (strictMono_reflectDysonSource hxStrict) (abs_reflectDysonSource_le hx) hu' hv hvSmall hMass' hNv
    dsimp only at hBound
    rw [dysonGraphEdge_reflectDysonSource,dysonCountMean_freeConvolution_error_reflect hxStrict y] at hBound
    exact hBound

theorem exists_smallSupport_dysonCountMean_error_bound :
    ∃ (K : ℕ) (C : ℝ),2 ≤ K ∧ 0 < C ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ {x : Fin (m+1) → ℝ},StrictMono x → (∀ i,|x i| ≤ (1/100:ℝ)) → ∀ s : ℝ,
        let N := criticalCount m
        let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
        let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
          (dysonEmpiricalLaw_ne_zero x) hτ
        |deformedDysonCountMean N⁻¹ x s-N*ν.real (Ioi s)| ≤ C := by
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp eventually_microscopic_edgeCutoff_small
  let K := max K₀ 2
  let C := 3000000000+(30:ℝ)^(3/2:ℝ)+bulkDysonCountConstant (1/16)
  have hBulkPos : 0 < bulkDysonCountConstant (1/16) := bulkDysonCountConstant_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨K,C,le_max_right _ _,hC,?_⟩
  intro m hm x hxStrict hx s N hτ ν
  obtain ⟨hTwo,hSmall⟩ := hK₀ (m+1) ((le_max_left _ _).trans hm)
  have hN : 0 < N := criticalCount_pos m
  have hNGe : 2 ≤ N := by
    change 2 ≤ criticalCount m
    dsimp only [criticalCount]
    exact_mod_cast hTwo
  have hSmall' : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768 := by
    simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hSmall
  let δ := 30*N^(-(2/3:ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨El,Er,hEdges⟩ := exists_smallSupportDysonEdgeGeometry x hx
  by_cases hRight : Er-δ ≤ s
  · obtain ⟨b,hb,hMass,hEdge⟩ := hEdges.right_root
    have hBound := smallSupport_dysonCountMean_error_right_outer_le hxStrict hx hb hMass hSmall'
      (s:=s) (by rw [hEdge]; exact hRight)
    exact hBound.trans (by dsimp only [C]; linarith only [hBulkPos])
  by_cases hLeft : s ≤ El+δ
  · obtain ⟨a,ha,hMass,hEdge⟩ := hEdges.left_root
    have hBound := smallSupport_dysonCountMean_error_left_outer_le hxStrict hx ha hMass hSmall'
      (s:=s) (by rw [hEdge]; exact hLeft)
    exact hBound.trans (by dsimp only [C]; linarith only [hBulkPos])
  have hInside : s ∈ Ioo El Er := ⟨by linarith only [hδ,hLeft],by linarith only [hδ,hRight]⟩
  obtain ⟨u,v,hv,hMass,hY,hHeight⟩ := hEdges.saddle s hInside
  have hDepth : δ ≤ min (s-El) (Er-s) := le_min (by linarith only [hLeft]) (by linarith only [hRight])
  have hNv := dysonSaddle_microscopic_of_depth hN hv hDepth hHeight
  by_cases hvSmall : v < 1/16
  · have hBound := smallSupport_dysonCountMean_error_nearEdge_of_saddle_le hxStrict hx hv hvSmall hMass hNv
    dsimp only at hBound
    rw [hY] at hBound
    exact hBound.trans (by
      dsimp only [C]
      have hPower : 0 ≤ (30:ℝ)^(3/2:ℝ) := by positivity
      linarith only [hPower,hBulkPos])
  · have hBound := abs_smallSupport_dysonCountMean_sub_freeMass_bulk_le hxStrict hx hNGe
      (by norm_num : (0:ℝ) < 1/16) (le_of_not_gt hvSmall) hMass
    dsimp only at hBound
    rw [hY] at hBound
    exact hBound.trans (by
      dsimp only [C]
      have hPower : 0 ≤ (30:ℝ)^(3/2:ℝ) := by positivity
      linarith only [hPower])

end
end AggarwalHuang

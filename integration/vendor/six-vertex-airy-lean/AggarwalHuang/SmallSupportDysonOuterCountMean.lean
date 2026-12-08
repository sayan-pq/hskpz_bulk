import AggarwalHuang.SmallSupportDysonOuterVariance

/-!
# True count-mean error beyond the right microscopic cutoff

Both the actual count mean and the free-convolution tail are bounded
by the proved microscopic edge cap.  Monotonicity covers every larger
threshold, including the exterior of the limiting spectrum.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem dysonSaddle_microscopic_of_depth {N v d : ℝ} (hN : 0 < N) (hv : 0 < v)
    (hDepth : 30*N^(-(2/3:ℝ)) ≤ d) (hHeight : d/30 ≤ v^2) :
    1 ≤ N*v^3 := by
  let δ := 30*N^(-(2/3:ℝ))
  have hδ := microscopic_edgeCutoff_rpow hN
  change 0 < δ ∧ N*(δ/30)^(3/2:ℝ)=1 ∧ N*δ^(3/2:ℝ)=(30:ℝ)^(3/2:ℝ) at hδ
  have hLower : δ/30 ≤ v^2 := (div_le_div_of_nonneg_right hDepth (by norm_num)).trans hHeight
  have hPower : (δ/30)^(3/2:ℝ) ≤ v^3 := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ δ/30) hLower (by norm_num : (0:ℝ) ≤ 3/2)
    have hCube : (v^2)^(3/2:ℝ)=v^3 := by
      rw [←Real.rpow_two,←Real.rpow_mul hv.le]
      norm_num [Real.rpow_natCast]
    rwa [hCube] at h
  rw [←hδ.2.1]
  exact mul_le_mul_of_nonneg_left hPower hN.le

theorem smallSupport_dysonCountMean_error_right_outer_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b s : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768)
    (hs : dysonGraphEdge (criticalCount m)⁻¹ x b 0-30*(criticalCount m)^(-(2/3:ℝ)) ≤ s) :
    let N := criticalCount m
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    |deformedDysonCountMean N⁻¹ x s-N*ν.real (Ioi s)| ≤ 3000000000+(30:ℝ)^(3/2:ℝ) := by
  intro N hτ ν
  have hN : 0 < N := criticalCount_pos m
  have ht : 0 < N⁻¹ := inv_pos.mpr hN
  let δ := 30*N^(-(2/3:ℝ))
  let E := dysonGraphEdge N⁻¹ x b 0
  obtain ⟨hδ,_,hMassScale⟩ := microscopic_edgeCutoff_rpow hN
  change 0 < δ at hδ
  change N*δ^(3/2:ℝ)=(30:ℝ)^(3/2:ℝ) at hMassScale
  have hS : E-δ ≤ s := hs
  have hMeanNonneg : 0 ≤ deformedDysonCountMean N⁻¹ x s := by
    rw [←integral_gueCountAbove_eq_deformedDysonCountMean (by omega : 1 ≤ m+1) ht
      (⟨x,hxStrict⟩ : strictChamber (m+1)) s]
    exact integral_nonneg fun y => Nat.cast_nonneg _
  have hMean := (antitone_deformedDysonCountMean (by omega : 1 ≤ m+1) ht
    (⟨x,hxStrict⟩ : strictChamber (m+1)) hS).trans
      (smallSupport_dysonCountMean_microscopic_edgeCutoff_le hxStrict hx hb hMass hSmall)
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x) hτ (ae_bound_dysonEmpiricalLaw hx)
  have hTail := smallSupport_freeConvolution_tail_edgeCutoff_le hx hb hMass hδ hSmall
  change ν.real (Ioi (E-δ)) ≤ δ^(3/2:ℝ) at hTail
  have hTailS : ν.real (Ioi s) ≤ δ^(3/2:ℝ) :=
    (measureReal_mono (Ioi_subset_Ioi hS)).trans hTail
  have hTarget : N*ν.real (Ioi s) ≤ (30:ℝ)^(3/2:ℝ) := by
    exact (mul_le_mul_of_nonneg_left hTailS hN.le).trans_eq hMassScale
  have hTargetNonneg : 0 ≤ N*ν.real (Ioi s) := mul_nonneg hN.le measureReal_nonneg
  rw [abs_le]
  exact ⟨by linarith only [hMeanNonneg,hTarget],by linarith only [hMean,hTargetNonneg]⟩

end
end AggarwalHuang

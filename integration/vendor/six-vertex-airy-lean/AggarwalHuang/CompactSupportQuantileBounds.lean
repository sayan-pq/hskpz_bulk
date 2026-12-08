import AggarwalHuang.TallRectangleEmpirical

/-!
# Quantile bounds from a compact support interval
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Every positive in-range upper-tail quantile belongs to a closed
interval carrying all the mass. Atoms and gaps are allowed. -/
theorem upperTailQuantile_mem_Icc_of_measure_support
    {ν : Measure ℝ} {a b r : ℝ} (hSupport : ν (Icc a b)ᶜ=0)
    (hr : 0 < r) (hMass : r ≤ ν.real univ) :
    upperTailQuantile (fun s => ν.real (Ici s)) r ∈ Icc a b := by
  have hLevels := upperTailQuantile_levels_of_compact_support hSupport hr hMass
  have hTail : ν (Ici a)=ν univ := measure_of_measure_compl_eq_zero
    (measure_mono_null (compl_subset_compl.mpr (show Icc a b ⊆ Ici a from fun _ h => h.1)) hSupport)
  constructor
  · apply le_csSup hLevels.2
    change r ≤ ν.real (Ici a)
    simpa only [measureReal_def,hTail] using hMass
  · apply csSup_le hLevels.1
    intro z hz
    by_contra! hBad
    have hSub : Ici z ⊆ (Icc a b)ᶜ :=
      fun w hw hwb => (hBad.trans_le hw).not_ge hwb.2
    have hZero : ν (Ici z)=0 := measure_mono_null hSub hSupport
    change r ≤ ν.real (Ici z) at hz
    rw [measureReal_def,hZero,ENNReal.toReal_zero] at hz
    exact hr.not_ge hz

end
end AggarwalHuang

import AggarwalHuang.ClosingStripRegions

/-! # Removing auxiliary strip bounds once actual contour geometry discharges them -/
namespace AggarwalHuang
open Complex Set
noncomputable section

def realClosingStrip (left : Bool) (L : ℝ) : Set ℂ :=
  if left then {z | z.re ≤ -L} else {z | L ≤ z.re}

theorem realClosingStrip_abs_re_ge {left : Bool} {L : ℝ} {z : ℂ}
    (hz : z ∈ realClosingStrip left L) : L ≤ |z.re| := by
  cases left
  · exact hz.trans (le_abs_self _)
  · change z.re ≤ -L at hz
    exact (show L ≤ -z.re by linarith only [hz]).trans (neg_le_abs _)

theorem closingStrip_mem_iff_realClosingStrip (left : Bool) {L X cR cL : ℝ} {z : ℂ}
    (hX : |z.re| ≤ X) (hR : z.re ≤ cR) (hL : cL < z.re)
    (hThin : z ∈ realClosingStrip left L → |z.im| ≤ 1) :
    z ∈ (if left then leftClosingStrip L X cR cL else rightClosingStrip L X cR cL) ↔
      z ∈ realClosingStrip left L := by
  cases left
  · exact ⟨fun h => h.1,fun h => ⟨h,(le_abs_self _).trans hX,hR,hL,hThin h⟩⟩
  · exact ⟨fun h => h.2.1,fun h => ⟨(abs_le.mp hX).1,h,hR,hL,hThin h⟩⟩

theorem closingStrip_product_indicator_eq_realClosingStrip (left : Bool)
    {L X cR cL : ℝ} (K : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ)
    (hX₁ : |z₁.re| ≤ X) (hX₂ : |z₂.re| ≤ X)
    (hR₁ : z₁.re ≤ cR) (hR₂ : z₂.re ≤ cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hThin₁ : z₁ ∈ realClosingStrip left L → |z₁.im| ≤ 1)
    (hThin₂ : z₂ ∈ realClosingStrip left L → |z₂.im| ≤ 1) :
    let S := if left then leftClosingStrip L X cR cL else rightClosingStrip L X cR cL
    (S ×ˢ S).indicator K (z₁,z₂)=
      (realClosingStrip left L ×ˢ realClosingStrip left L).indicator K (z₁,z₂) := by
  intro S
  have h₁ := closingStrip_mem_iff_realClosingStrip left hX₁ hR₁ hL₁ hThin₁
  have h₂ := closingStrip_mem_iff_realClosingStrip left hX₂ hR₂ hL₂ hThin₂
  have hMem : (z₁,z₂) ∈ S ×ˢ S ↔ (z₁,z₂) ∈ realClosingStrip left L ×ˢ realClosingStrip left L :=
    and_congr h₁ h₂
  by_cases h : (z₁,z₂) ∈ S ×ˢ S
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hMem.mp h)]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun hR => h (hMem.mpr hR))]

end
end AggarwalHuang

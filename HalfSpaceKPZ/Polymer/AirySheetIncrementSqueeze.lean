module

public import HalfSpaceKPZ.Polymer.AirySheetLastPassage

/-! # Identification of sheet increments from two source slopes -/

public section

open Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A comparison with finite last passage at nearby slopes identifies a
limit with the Airy-sheet row increment. The approximation can use any
depth-dependent threshold in the scale of the comparison and an
arbitrarily small additive error. -/
theorem tendsto_airySheetIncrement_of_rational_slope_brackets
    {ι : Type*} {L : Filter ι} {X : ι → ℝ} {f : ℕ → C(ℝ,ℝ)}
    {A : C(ℝ × ℝ,ℝ)} (hA : IsAirySheetLastPassagePair f A)
    {x : ℝ} (hx : 0 < x) (y z : ℚ)
    (hBrackets : ∀ a b : ℚ, 0 < a → (a:ℝ) < x → x < (b:ℝ) → ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop, ∀ᶠ i in L,
        airySheetLastPassageIncrement f a y z k-η ≤ X i ∧
        X i ≤ airySheetLastPassageIncrement f b y z k+η) :
    Tendsto X L (𝓝 (A (x,z)-A (x,y))) := by
  let g (s : ℝ) := A (s,z)-A (s,y)
  have hg : Continuous g :=
    (A.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (A.continuous.comp (continuous_id.prodMk continuous_const))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hHalf : 0 < ε/2 := half_pos hε
  obtain ⟨δ,hδ,hMod⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε/2) hHalf
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn
    (show max (0:ℝ) (x-δ) < x from max_lt hx (by linarith))
  obtain ⟨b,hbx,hb⟩ := exists_rat_btwn (show x < x+δ by linarith)
  have ha₀ : 0 < a := by exact_mod_cast (le_max_left (0:ℝ) (x-δ)).trans_lt ha
  have hb₀ : 0 < b := by exact_mod_cast hx.trans hbx
  have hFarA : dist (a:ℝ) x < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hax)]
    linarith [(le_max_right (0:ℝ) (x-δ)).trans_lt ha]
  have hFarB : dist (b:ℝ) x < δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hbx)]
    linarith
  have hCloseA := hMod hFarA
  have hCloseB := hMod hFarB
  obtain ⟨k,hka,hkb,hSand⟩ := ((hA.2 ⟨a,ha₀⟩ y z).and
    ((hA.2 ⟨b,hb₀⟩ y z).and (hBrackets a b ha₀ hax hbx (ε/2) hHalf))).exists
  filter_upwards [hSand] with i hi
  rw [hka,hkb] at hi
  rw [Real.dist_eq] at hCloseA hCloseB ⊢
  exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp hCloseA).1,hi.1],
    by linarith only [(abs_lt.mp hCloseB).2,hi.2]⟩

end HalfSpaceKPZ.Polymer

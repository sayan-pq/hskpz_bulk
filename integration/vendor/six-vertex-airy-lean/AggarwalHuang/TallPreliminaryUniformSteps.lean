import AggarwalHuang.TallPreliminaryRoundedSequence

/-!
# Simultaneous local estimates at every rounded aspect in the iteration
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

set_option exponentiation.threshold 64 in
set_option maxRecDepth 2000 in
/-- All finitely many eventual estimates can be used simultaneously
at the actual aspect ratios, uniformly over the positive integer k. -/
theorem eventually_tallPreliminary_all_actualAspects {M : ℕ} (hM : M ≤ 258)
    {α β : ℝ} (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M)
    (P : Fin (M+1) → ℝ → Prop) (hP : ∀ j, ∀ᶠ A : ℝ in atTop, P j A) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, 0 < k → ∀ j : Fin (M+1),
      P j (tallPreliminaryAspectSequence k L α β j.val) := by
  have hAll : ∀ᶠ A : ℝ in atTop, ∀ j : Fin (M+1), P j A := Filter.eventually_all.mpr hP
  obtain ⟨A₀,hA₀⟩ := eventually_atTop.mp hAll
  have hPower (n : ℤ) : 0 < (2:ℝ)^n := zpow_pos zero_lt_two n
  have hζ := hPower (-(250:ℤ))
  filter_upwards [(tendsto_rpow_atTop hζ).eventually_ge_atTop A₀,
    eventually_ge_atTop (1:ℝ)] with L hLarge hL
  intro k hk j
  exact hA₀ _ (hLarge.trans
    (tallPreliminaryAspectSequence_universal_lower hk hL hM hTerminal j.val (by omega))) j

end
end AggarwalHuang

import SixVertexJams.BridgeSeparation
import SixVertexJams.BrownianInterpolation
import Mathlib.Topology.UniformSpace.HeineCantor

namespace SixVertexJams.RowBridge

open Set Filter
open Brownian
open scoped Topology

noncomputable section

/-- Strict separation of finitely many continuous curves gives a uniform
positive margin on the unit interval. -/
theorem exists_uniform_separation_gap {m : ℕ} (g : Fin (m + 1) → UnitPath)
    (lower upper : UnitPath)
    (hg : ∀ (j : Fin m) (t : UnitTime), g j.succ t < g j.castSucc t)
    (hLower : ∀ t : UnitTime, lower t < g (Fin.last m) t)
    (hUpper : ∀ t : UnitTime, g 0 t < upper t) :
    ∃ gap > 0,
      (∀ (j : Fin m) (t : UnitTime), g j.succ t + 3 * gap ≤ g j.castSucc t) ∧
      (∀ t : UnitTime, lower t + 3 * gap ≤ g (Fin.last m) t) ∧
      (∀ t : UnitTime, g 0 t + 3 * gap ≤ upper t) := by
  classical
  haveI : Nonempty UnitTime := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩
  let G (j : Option (Option (Fin m))) (t : UnitTime) : ℝ :=
    match j with
    | none => upper t - g 0 t
    | some none => g (Fin.last m) t - lower t
    | some (some k) => g k.castSucc t - g k.succ t
  have hG (j : Option (Option (Fin m))) : Continuous (G j) := by
    cases j with
    | none => exact upper.continuous.sub (g _).continuous
    | some j =>
      cases j with
      | none => exact (g _).continuous.sub lower.continuous
      | some k => exact (g k.castSucc).continuous.sub (g k.succ).continuous
  have hPos (j : Option (Option (Fin m))) (t : UnitTime) : 0 < G j t := by
    cases j with
    | none => exact sub_pos.mpr (hUpper t)
    | some j =>
      cases j with
      | none => exact sub_pos.mpr (hLower t)
      | some k => exact sub_pos.mpr (hg k t)
  have hMin (j : Option (Option (Fin m))) : ∃ d > 0, ∀ t, d ≤ G j t := by
    obtain ⟨t, ht, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hG j).continuousOn
    exact ⟨G j t, hPos j t, fun u => h (mem_univ u)⟩
  choose d hd hD using hMin
  let b := Finset.univ.inf' Finset.univ_nonempty d
  have hb : 0 < b := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ => hd j)
  have hbG (j : Option (Option (Fin m))) (t : UnitTime) : b ≤ G j t :=
    (Finset.inf'_le d (Finset.mem_univ j)).trans (hD j t)
  refine ⟨b / 3, by positivity, ?_, ?_, ?_⟩
  · intro j t
    have hh : b ≤ g j.castSucc t - g j.succ t := hbG (some (some j)) t
    linarith only [hh]
  · intro t
    have hh : b ≤ g (Fin.last m) t - lower t := hbG (some none) t
    linarith only [hh]
  · intro t
    have hh : b ≤ upper t - g 0 t := hbG none t
    linarith only [hh]

/-- Along a vanishing mesh, uniform approximation of separated continuous
curves eventually makes every discrete interaction equal to one. -/
theorem eventually_interactionWeight_one_of_uniform_separation
    {ι : Type*} {L : Filter ι} {m : ℕ} {n B : ι → ℕ}
    (W : Weights) (o : ι → ℤ) (D : ∀ i, Data m (n i) (B i)) (x : ∀ i, Array m (n i) (B i))
    (grid : ∀ i, Fin (n i + 1) → UnitTime)
    (a v R : ι → ℝ) (g : Fin (m + 1) → UnitPath) (lower upper : UnitPath)
    {gap : ℝ} (hgap : 0 < gap)
    (hR : ∀ᶠ i in L, 0 < R i) (hTrend : ∀ᶠ i in L, v i < R i * gap)
    (hMesh : ∀ δ > 0, ∀ᶠ i in L, ∀ t : Fin (n i), dist (grid i t.succ) (grid i t.castSucc) < δ)
    (hPaths : ∀ (j : Fin m) (t : UnitTime), g j.succ t + 3 * gap ≤ g j.castSucc t)
    (hLower : ∀ t : UnitTime, lower t + 3 * gap ≤ g (Fin.last m) t)
    (hUpper : ∀ t : UnitTime, g 0 t + 3 * gap ≤ upper t)
    (hApprox : ∀ ε > 0, ∀ᶠ i in L, ∀ (j : Fin (m + 1)) (t : Fin (n i + 1)),
      |rescaleColumn (a i) (v i) (R i) t (column (o i) (x i (j, t))) - g j (grid i t)| ≤ ε)
    (hApproxLower : ∀ ε > 0, ∀ᶠ i in L, (D i).lower ≠ Wall.absent (n i) → ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (v i) (R i) t ((D i).lower.height t) - lower (grid i t)| ≤ ε)
    (hApproxUpper : ∀ ε > 0, ∀ᶠ i in L, (D i).upper ≠ Wall.absent (n i) → ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (v i) (R i) t ((D i).upper.height t) - upper (grid i t)| ≤ ε) :
    ∀ᶠ i in L, interactionWeight W (o i) (D i) (x i) = 1 := by
  have hUniform (f : UnitPath) :
      ∀ᶠ i in L, ∀ t : Fin (n i), |f (grid i t.succ) - f (grid i t.castSucc)| ≤ gap / 2 := by
    obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (gap / 2) (half_pos hgap)
    filter_upwards [hMesh δ hδ] with i hi t
    simpa only [Real.dist_eq] using (hClose (hi t)).le
  have hMoveG : ∀ᶠ i in L, ∀ j : Fin (m + 1), ∀ t : Fin (n i),
      |g j (grid i t.succ) - g j (grid i t.castSucc)| ≤ gap / 2 :=
    Filter.eventually_all.mpr fun j => hUniform (g j)
  have hε : 0 < gap / 4 := by positivity
  filter_upwards [hR, hTrend, hApprox (gap / 4) hε, hApproxLower (gap / 4) hε,
    hApproxUpper (gap / 4) hε, hMoveG, hUniform lower] with i hRi hTi hXi hLi hUi hGi hFi
  apply interactionWeight_eq_one_of_strictGaps
  apply strictInteractionGaps_of_scaled_margins (o i) (D i) (x i) (a := a i) hRi hgap hTi
  · intro j t
    linarith only [(abs_le.mp (hXi j.succ t)).2, (abs_le.mp (hXi j.castSucc t)).1,
      hPaths j (grid i t), hgap]
  · intro h t
    linarith only [(abs_le.mp (hLi h t)).2, (abs_le.mp (hXi (Fin.last m) t)).1,
      hLower (grid i t), hgap]
  · intro h t
    linarith only [(abs_le.mp (hXi 0 t)).2, (abs_le.mp (hUi h t)).1, hUpper (grid i t), hgap]
  · intro j t
    linarith only [(abs_le.mp (hXi j t.succ)).2, (abs_le.mp (hXi j t.castSucc)).1,
      (abs_le.mp (hGi j t)).2]
  · intro h t
    linarith only [(abs_le.mp (hLi h t.succ)).2, (abs_le.mp (hLi h t.castSucc)).1,
      (abs_le.mp (hFi t)).2]

/-- A strict crossing of continuously limiting profiles persists at sampled
lattice rows once the prescribed time can be approximated by the mesh. -/
theorem eventually_sample_crossing_of_continuous_crossing
    {ι : Type*} {L : Filter ι} {n : ι → ℕ}
    (grid : ∀ i, Fin (n i + 1) → UnitTime) (y z : ∀ i, Fin (n i + 1) → ℝ)
    (f g : UnitPath) (t₀ : UnitTime) (hCross : f t₀ < g t₀)
    (hDense : ∀ δ > 0, ∀ᶠ i in L, ∃ t, dist (grid i t) t₀ < δ)
    (hy : ∀ ε > 0, ∀ᶠ i in L, ∀ t, |y i t - f (grid i t)| ≤ ε)
    (hz : ∀ ε > 0, ∀ᶠ i in L, ∀ t, |z i t - g (grid i t)| ≤ ε) :
    ∀ᶠ i in L, ∃ t, y i t < z i t := by
  let e := (g t₀ - f t₀) / 4
  have he : 0 < e := div_pos (sub_pos.mpr hCross) (by norm_num)
  have hc : ContinuousAt (fun t : UnitTime => g t - f t) t₀ := (g.continuous.sub f.continuous).continuousAt
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp hc e he
  filter_upwards [hDense δ hδ, hy e he, hz e he] with i hd hf hg
  obtain ⟨t, ht⟩ := hd
  have h := hClose ht
  rw [Real.dist_eq] at h
  change |g (grid i t) - f (grid i t) - (g t₀ - f t₀)| < e at h
  refine ⟨t, ?_⟩
  have h₀ : g t₀ - f t₀ = 4 * e := by dsimp only [e]; ring
  linarith only [(abs_lt.mp h).1, (abs_le.mp (hf t)).2, (abs_le.mp (hg t)).1, h₀, he]

end

end SixVertexJams.RowBridge

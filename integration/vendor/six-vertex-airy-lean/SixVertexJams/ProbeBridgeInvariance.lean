import SixVertexJams.ProbeBridgeApproxLaw
import SixVertexJams.ProbeBridgeTerminalBound

/-!
# Functional central limit theorem for scalar probe bridges
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology ENNReal

noncomputable section

private theorem tendsto_scaledScalarBridgeLaw_of_two_le (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n d : ℕ → ℕ) (hlam : ∀ j, 0 < lam j) (hn : ∀ j, 2 ≤ n j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hN : Tendsto n atTop atTop) {b : ℝ}
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (n j) (d j)) atTop (𝓝 b)) :
    Tendsto (fun j => scaledScalarBridgeLaw W (hlam j) (n := n j) (by have := hn j; omega) (d j))
      atTop (𝓝 (brownianBridgeLaw b)) := by
  let E := LevyProkhorov.probabilityMeasureHomeomorph (Ω := UnitPath)
  let F (j : ℕ) := scaledScalarBridgeLaw W (hlam j) (n := n j) (by have := hn j; omega) (d j)
  suffices h : Tendsto (fun j => E (F j)) atTop (𝓝 (E (brownianBridgeLaw b))) by
    have h' := E.symm.continuous.continuousAt.tendsto.comp h
    simpa only [F, Function.comp_def, Homeomorph.symm_apply_apply] using! h'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hC, c, hc, hError⟩ := eventually_probeBridgeCompletion_error W hK hPos lam hlam hLam n d hN hB
  let r (k : ℕ) : ℝ := ((k : ℝ) + 3)⁻¹
  have hr (k : ℕ) : r k ∈ Ioo 0 (1 / 2) := by
    have h₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    change 0 < ((k : ℝ) + 3)⁻¹ ∧ ((k : ℝ) + 3)⁻¹ < 1 / 2
    exact ⟨inv_pos.mpr (by positivity), by
      rw [← one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h₀]⟩
  let a (k : ℕ) : Ioo (0 : ℝ) 1 := ⟨1 - r k, by
    have h := hr k
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩
  have hK3 : Tendsto (fun k : ℕ => (k : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  have hR₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hK3
  have hA₁ : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using hR₀.const_sub 1
  have hBrown := E.continuous.continuousAt.tendsto.comp (tendsto_completedBrownianBridgeLaw hA₁ b)
  have hExp : Tendsto (fun k => C * Real.exp (-c * δ ^ 2 / r k)) atTop (𝓝 0) := by
    have hScale : 0 < c * δ ^ 2 := mul_pos hc (pow_pos hδ _)
    have hD := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hK3.const_mul_atTop hScale)).const_mul C
    rw [mul_zero] at hD
    refine hD.congr fun k => ?_
    change C * Real.exp (-(c * δ ^ 2 * ((k : ℝ) + 3))) = C * Real.exp (-c * δ ^ 2 / r k)
    refine congrArg (fun u : ℝ => C * Real.exp u) ?_
    rw [show r k = ((k : ℝ) + 3)⁻¹ by rfl, div_inv_eq_mul]
    ring
  obtain ⟨k, hkExp, hkBrown⟩ := ((hExp.eventually_lt_const hδ).and ((Metric.tendsto_nhds.mp hBrown) δ hδ)).exists
  let l (j : ℕ) := bridgeCut (a k) (n j)
  let m (j : ℕ) := n j - l j
  have hL0 (j : ℕ) : 0 < l j := bridgeCut_pos _ _
  have hLn (j : ℕ) : l j < n j := bridgeCut_lt (a k).property (hn j)
  have hM0 (j : ℕ) : 0 < m j := Nat.sub_pos_of_lt (hLn j)
  have hAdd (j : ℕ) : l j + m j = n j := Nat.add_sub_of_le (hLn j).le
  have hN' (j : ℕ) : 0 < l j + m j := (hL0 j).trans_le (Nat.le_add_right _ _)
  have hFrac (j : ℕ) : (l j : ℝ) / ((l j + m j : ℕ) : ℝ) ∈ Ioo 0 1 := by
    rw [hAdd j]
    exact bridgeCut_frac_mem (a k).property (hn j)
  have hA : Tendsto (fun j => (l j : ℝ) / (n j : ℝ)) atTop (𝓝 (a k : ℝ)) :=
    tendsto_bridgeCut_frac (a k).property.1.le n hN
  have hM : Tendsto (fun j => (m j : ℝ) / (n j : ℝ)) atTop (𝓝 (r k)) := by
    have heq : 1 - (a k : ℝ) = r k := by dsimp [a]; ring
    have h := hA.const_sub 1
    rw [heq] at h
    refine h.congr fun j => ?_
    have h₀ : ((n j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by have := hn j; omega : n j ≠ 0)
    field_simp [h₀]
    have hEq : (l j : ℝ) + (m j : ℝ) = (n j : ℝ) := by exact_mod_cast hAdd j
    linarith only [hEq]
  have hL : Tendsto l atTop atTop := tendsto_lengths_of_frac hN (a k).property.1 hA
  have hMT : Tendsto m atTop atTop := tendsto_lengths_of_frac hN (hr k).1 hM
  have hA' : Tendsto (fun j => (l j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 (a k : ℝ)) :=
    hA.congr (fun j => by rw [hAdd j])
  have hB' : Tendsto (fun j => standardizedEndpoint W (lam j) (l j + m j) (d j)) atTop (𝓝 b) :=
    hB.congr (fun j => by rw [hAdd j])
  let F' (j : ℕ) := completedProbeBridgeLaw W (hlam j) (hN' j) (d j) (hFrac j)
  have hC' : Tendsto F' atTop (𝓝 (completedBrownianBridgeLaw (a k) b)) :=
    tendsto_completedProbeBridgeLaw W hK hPos lam l m d hlam hN' hL0 hFrac hLam hL hMT (a k) hA' hB'
  have hC'' := E.continuous.continuousAt.tendsto.comp hC'
  filter_upwards [hError l m hAdd hL0 hM0 hFrac (hr k) hM δ hδ,
    (Metric.tendsto_nhds.mp hC'') δ hδ] with j hjError hjC
  have hF (j : ℕ) : F j = scaledScalarBridgeLaw W (hlam j) (hN' j) (d j) := by
    unfold F
    congr 1
    exact (hAdd j).symm
  have hjD : dist (E (F j)) (E (F' j)) ≤ δ := by
    let μ := scalarBridgeMeasure W (hlam j) (l j + m j) (d j)
    letI : IsProbabilityMeasure μ := scalarBridgeMeasure_isProbability W (hlam j) (hN' j) (d j)
    let f (x : Fin (l j + m j) → ℕ) := scaledProbePath W (lam j) x
    let g (x : Fin (l j + m j) → ℕ) :=
      completePrefix ((l j : ℝ) / ((l j + m j : ℕ) : ℝ))
        (standardizedEndpoint W (lam j) (l j + m j) (d j))
        (brownianPrefixPath _ (hFrac j).1.le (hFrac j).2.le (scaledProbePath W (lam j) x))
    let A : Set (Fin (l j + m j) → ℕ) := {x | δ < dist (f x) (g x)}
    have hProb : μ A ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
      exact ENNReal.ofReal_le_ofReal (hjError.trans hkExp.le)
    have hc := probabilityMeasure_levyProkhorovDist_map_le μ (measurable_of_countable f)
      (measurable_of_countable g) hδ.le hProb
    rw [hF j]
    change levyProkhorovDist (μ.map f) (F' j).toMeasure ≤ δ
    rw [show (F' j).toMeasure = μ.map g from completedProbeBridgeLaw_toMeasure W _ _ _ _]
    exact hc
  have h1 := dist_triangle (E (F j)) (E (F' j)) (E (brownianBridgeLaw b))
  have h2 := dist_triangle (E (F' j)) (E (completedBrownianBridgeLaw (a k) b)) (E (brownianBridgeLaw b))
  change dist (E (F' j)) (E (completedBrownianBridgeLaw (a k) b)) < δ at hjC
  change dist (E (completedBrownianBridgeLaw (a k) b)) (E (brownianBridgeLaw b)) < δ at hkBrown
  linarith only [h1, h2, hjD, hjC, hkBrown, show δ = ε / 4 from rfl, hε]

/-- An exact centered probe bridge, with convergent standardized endpoint,
converges uniformly in law to the Brownian bridge with that endpoint. -/
theorem tendsto_scaledScalarBridgeLaw (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n d : ℕ → ℕ) (hlam : ∀ j, 0 < lam j) (hn : ∀ j, 0 < n j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hN : Tendsto n atTop atTop) {b : ℝ}
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (n j) (d j)) atTop (𝓝 b)) :
    Tendsto (fun j => scaledScalarBridgeLaw W (hlam j) (hn j) (d j))
      atTop (𝓝 (brownianBridgeLaw b)) := by
  let n' (j : ℕ) := max (n j) 2
  have h : ∀ᶠ j in atTop, n j = n' j := by
    filter_upwards [hN.eventually_ge_atTop 2] with j hj
    exact (max_eq_left hj).symm
  have hN' := hN.congr' h
  have hB' : Tendsto (fun j => standardizedEndpoint W (lam j) (n' j) (d j)) atTop (𝓝 b) := by
    apply hB.congr'
    filter_upwards [h] with j hj
    rw [← hj]
  apply (tendsto_scaledScalarBridgeLaw_of_two_le W hK hPos lam n' d hlam (fun _ => le_max_right _ _) hLam hN' hB').congr'
  filter_upwards [h] with j hj
  congr 1
  exact hj.symm

end

end SixVertexJams.Probe

import AHPortCompat
import SixVertexJams.ProbeJitterDensity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak convergence of a standardized block of probe increments

The uniform local limit identifies the density obtained by filling each lattice
cell. These densities converge in integral norm, and filling the cells has a
vanishing effect on the Lévy--Prokhorov distance.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

noncomputable section

/-- The standard deviation of a block of (n) increments. -/
def probeBlockScale (W : Weights) (lam : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (rowVariance ((W.c / W.b) ^ 2) lam) * Real.sqrt (n : ℝ)

def probeBlockMeasure (W : Weights) (lam : ℝ) (n : ℕ) : Measure ℝ :=
  latticeMeasure (probeBlockScale W lam n) ((n : ℝ) * stepMean W lam) (endpointMass W lam n)

def probeBlockLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨probeBlockMeasure W lam n,
    latticeMeasure_isProbability _ _ (endpointMass_nonneg W hlam n) (hasSum_endpointMass W hlam n)⟩

def probeBlockDensity (W : Weights) (lam : ℝ) (n : ℕ) : ℝ → ℝ :=
  latticeDensity (probeBlockScale W lam n) ((n : ℝ) * stepMean W lam) (endpointMass W lam n)

def standardNormalLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

private theorem latticePoint_probeBlock (W : Weights) (lam : ℝ) (n d : ℕ) :
    latticePoint (probeBlockScale W lam n) ((n : ℝ) * stepMean W lam) d = standardizedEndpoint W lam n d := by
  rw [latticePoint, standardizedEndpoint, div_div, probeBlockScale, mul_comm (Real.sqrt (n : ℝ))]

private theorem probeBlockScale_mul_endpointMass (W : Weights) (lam : ℝ) (n d : ℕ) :
    probeBlockScale W lam n * endpointMass W lam n d = standardizedEndpointMass W lam n d := by
  rw [probeBlockScale, standardizedEndpointMass, mul_assoc]

private theorem gaussianDensity_one_eq_pdf : gaussianDensity 1 = gaussianPDFReal 0 1 := by
  funext x
  simp [gaussianDensity, gaussianPDFReal, div_eq_mul_inv, mul_comm]

theorem exists_stepMean_lower (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0) :
    ∃ v > 0, ∀ l ∈ K, v ≤ stepMean W l := by
  by_cases hNE : K.Nonempty
  · have hC : ContinuousOn (stepMean W) K := fun l hl =>
      (hasDerivAt_stepMean W (hPos hl)).continuousAt.continuousWithinAt
    obtain ⟨l, hl, hm⟩ := hK.exists_isMinOn hNE hC
    exact ⟨_, rowSlope_pos (pow_pos (div_pos W.c_pos W.b_pos) _) (hPos hl), fun _ ht => hm ht⟩
  · exact ⟨1, one_pos, fun l hl => (hNE ⟨l, hl⟩).elim⟩

private theorem tendsto_latticeDensity_of_convergent_cells {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ᶠ j in atTop, Integrable (F j) ∧ (∀ x, 0 ≤ F j x) ∧ (∫ x, F j x) = 1)
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : (∫ x, g x) = 1)
    (hCon : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (g x))) :
    Tendsto (fun j => ∫ x, |F j x - g x|) atTop (𝓝 0) := by
  let f (j : ℕ) (x : ℝ) := min (F j x) (g x)
  have hC : ∀ᶠ j in atTop, AEStronglyMeasurable (f j) volume :=
    hF.mono fun j hj => ((hj.1.inf hg : Integrable (f j))).aestronglyMeasurable
  have hB : ∀ᶠ j in atTop, ∀ᵐ x ∂volume, ‖f j x‖ ≤ g x := hF.mono fun j hj => ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (le_min (hj.2.1 x) (hg0 x))]
    exact min_le_right _ _
  have hL : ∀ᵐ x ∂volume, Tendsto (fun j => f j x) atTop (𝓝 (g x)) := ae_of_all _ fun x => by
    have h0 : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) := tendsto_const_nhds
    simpa only [min_self, f] using (hCon x).min h0
  have h := tendsto_integral_filter_of_dominated_convergence g hC hB hg hL
  rw [hg1] at h
  have hT := (h.const_mul 2).const_sub (2 : ℝ)
  rw [mul_one, sub_self] at hT
  refine hT.congr' (hF.mono fun j hj => ?_)
  have hI : Integrable (f j) := hj.1.inf hg
  have hIdent (x : ℝ) : |F j x - g x| = F j x + g x - 2 * min (F j x) (g x) := by
    rcases le_total (F j x) (g x) with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), min_eq_left hx]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hx), min_eq_right hx]
      ring
  simp_rw [hIdent]
  change 2 - 2 * (∫ x, f j x) = ∫ x, (F j + g) x - 2 * f j x
  rw [integral_sub (hj.1.add hg) (hI.const_mul _)]
  change 2 - 2 * (∫ x, f j x) = (∫ x, F j x + g x) - ∫ x, 2 * f j x
  rw [integral_add hj.1 hg, integral_const_mul, hj.2.2, hg1]
  norm_num

theorem tendsto_probeBlockDensity_L1 (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n : ℕ → ℕ) (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => ∫ x, |probeBlockDensity W (lam j) (n j) x - gaussianPDFReal 0 1 x|) atTop (𝓝 0) := by
  obtain ⟨m, hm, M, hM, hV⟩ := exists_variance_bounds W hK hPos
  obtain ⟨v, hv, hMean⟩ := exists_stepMean_lower W hK hPos
  let ν (j : ℕ) := rowVariance ((W.c / W.b) ^ 2) (lam j)
  let s (j : ℕ) := Real.sqrt (n j : ℝ)
  let ρ (j : ℕ) := probeBlockScale W (lam j) (n j)
  let a (j : ℕ) := (n j : ℝ) * stepMean W (lam j)
  let F (j : ℕ) := probeBlockDensity W (lam j) (n j)
  have hS : Tendsto s atTop atTop := tendsto_sqrt_nat_atTop.comp hn
  have hρ : Tendsto ρ atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (hS.const_mul_atTop (Real.sqrt_pos.mpr hm))
    filter_upwards [hLam] with j hj
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hV _ hj).1) (Real.sqrt_nonneg _)
  have hρ0 : ∀ᶠ j in atTop, 0 < ρ j := hρ.eventually_gt_atTop 0
  have hWidth : Tendsto (fun j => (ρ j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hρ
  have hF : ∀ᶠ j in atTop, Integrable (F j) ∧ (∀ x, 0 ≤ F j x) ∧ (∫ x, F j x) = 1 := by
    filter_upwards [hLam, hρ0] with j hj hjρ
    have hP := endpointMass_nonneg W (hPos hj) (n j)
    have hSum := hasSum_endpointMass W (hPos hj) (n j)
    exact ⟨integrable_latticeDensity hjρ hP hSum, latticeDensity_nonneg hjρ hP, integral_latticeDensity hjρ hP hSum⟩
  apply tendsto_latticeDensity_of_convergent_cells hF (integrable_gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  intro x
  let d (j : ℕ) := ⌊ρ j * x + a j⌋₊
  let b (j : ℕ) := latticePoint (ρ j) (a j) (d j)
  have hGrid : ∀ᶠ j in atTop, x ∈ latticeCell (ρ j) (a j) (d j) := by
    filter_upwards [hLam, hρ0, hS.eventually_ge_atTop (Real.sqrt M * |x| / v)] with j hj hjρ hjS
    have hmj : m ≤ ν j := (hV _ hj).1
    have hMj : ν j ≤ M := (hV _ hj).2
    have hA : (n j : ℝ) * v ≤ a j := mul_le_mul_of_nonneg_left (hMean _ hj) (Nat.cast_nonneg _)
    have hX : -(Real.sqrt M * |x|) ≤ Real.sqrt (ν j) * x := by
      have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le x) (Real.sqrt_nonneg (ν j))
      have h₂ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMj) (abs_nonneg x)
      nlinarith only [h₁, h₂]
    have hJ := (div_le_iff₀ hv).mp hjS
    have hB : 0 ≤ s j * (Real.sqrt (ν j) * x + v * s j) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hX, hJ])
    have he : ρ j * x + (n j : ℝ) * v = s j * (Real.sqrt (ν j) * x + v * s j) := by
      have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n j))
      change s j ^ 2 = (n j : ℝ) at h
      change Real.sqrt (ν j) * s j * x + (n j : ℝ) * v = _
      rw [← h]
      ring
    exact latticeCell_floor hjρ ((he ▸ hB).trans (add_le_add_right hA _))
  have hb : Tendsto b atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hGrid, hWidth.eventually_lt_const hε] with j hj hL
    have hlo : b j ≤ x := hj.1
    have hhi := sub_lt_sub_right hj.2 (b j)
    rw [show latticePoint (ρ j) (a j) (d j + 1) - b j = (ρ j)⁻¹ from latticeCell_width _] at hhi
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact hhi.trans hL
  have hD : Continuous (gaussianDensity 1) := by unfold gaussianDensity; fun_prop
  have hE : Tendsto (fun j => F j x - gaussianDensity 1 (b j)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := endpointMass_uniform_standardized_localLimit W hK hPos hε
    filter_upwards [hGrid, hLam, hρ0, hn.eventually_ge_atTop N] with j hj hjK hjρ hjN
    rw [Real.dist_eq, sub_zero, show F j x = standardizedEndpointMass W (lam j) (n j) (d j) from
      (latticeDensity_of_mem hjρ (endpointMass W (lam j) (n j)) hj).trans (probeBlockScale_mul_endpointMass W (lam j) (n j) (d j)),
      show b j = standardizedEndpoint W (lam j) (n j) (d j) from latticePoint_probeBlock W (lam j) (n j) (d j)]
    exact hN _ hjN _ hjK _
  rw [← gaussianDensity_one_eq_pdf]
  have h := hE.add (hD.continuousAt.tendsto.comp hb)
  rw [zero_add] at h
  exact h.congr fun j => sub_add_cancel (F j x) _

/-- The standardized block law is the pushforward of the actual independent increment law. -/
theorem probeBlockMeasure_eq_map (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    probeBlockMeasure W lam n = (probeProductMeasure W hlam n).map
      (fun x : Fin n → ℕ => standardizedEndpoint W lam n (∑ i, x i)) := by
  let s (x : Fin n → ℕ) : ℕ := ∑ i, x i
  let f := standardizedEndpoint W lam n
  let μ := (probeProductMeasure W hlam n).map s
  have hs : Measurable s := measurable_of_countable _
  have hf : Measurable f := measurable_of_countable _
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hs.aemeasurable
  have hAtom (j : ℕ) : μ {j} = ENNReal.ofReal (endpointMass W lam n j) := by
    have h := probeProductMeasure_sum_eq_endpointMass W hlam n j
    have h' : μ.real {j} = endpointMass W lam n j := by
      dsimp only [Measure.real, μ]
      rw [Measure.map_apply hs (measurableSet_singleton j)]
      exact h
    rw [← h', Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {j})]
  rw [show (fun x : Fin n → ℕ => standardizedEndpoint W lam n (∑ i, x i)) = f ∘ s from rfl,
    ← Measure.map_map hf hs]
  change probeBlockMeasure W lam n = μ.map f
  conv_rhs => rw [← Measure.sum_smul_dirac μ, Measure.map_sum hf.aemeasurable]
  unfold probeBlockMeasure latticeMeasure
  congr 1
  funext j
  rw [hAtom, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, latticePoint_probeBlock]

/-- Scalar central limit theorem, uniform along all sequences of compact positive tilts. -/
theorem tendsto_probeBlockLaw (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n : ℕ → ℕ) (hlam : ∀ j, 0 < lam j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => probeBlockLaw W (hlam j) (n j)) atTop (𝓝 standardNormalLaw) := by
  let E := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  suffices h : Tendsto (fun j => E (probeBlockLaw W (hlam j) (n j))) atTop (𝓝 (E standardNormalLaw)) by
    have h' := (E.symm.continuous.continuousAt (x := E standardNormalLaw)).tendsto.comp h
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using! h'
  obtain ⟨m, hm, M, hM, hB⟩ := exists_variance_bounds W hK hPos
  let ρ (j : ℕ) := probeBlockScale W (lam j) (n j)
  have hρ : Tendsto ρ atTop atTop := by
    have hs := (tendsto_sqrt_nat_atTop.comp hn).const_mul_atTop (Real.sqrt_pos.mpr hm)
    apply tendsto_atTop_mono' _ ?_ hs
    filter_upwards [hLam] with j hj
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB _ hj).1) (Real.sqrt_nonneg _)
  have hWidth := tendsto_inv_atTop_zero.comp hρ
  have hDensity := tendsto_probeBlockDensity_L1 W hK hPos lam n hLam hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hHalf := half_pos hε
  filter_upwards [hρ.eventually_gt_atTop 0, hWidth.eventually_lt_const hHalf,
    hDensity.eventually_lt_const hHalf] with j hjρ hjW hjD
  let f := probeBlockDensity W (lam j) (n j)
  let g := gaussianPDFReal 0 1
  let μ := probeBlockMeasure W (lam j) (n j)
  let ν := gaussianReal 0 1
  have hP := endpointMass_nonneg W (hlam j) (n j)
  have hSum := hasSum_endpointMass W (hlam j) (n j)
  letI : IsProbabilityMeasure μ := latticeMeasure_isProbability _ _ hP hSum
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  change levyProkhorovDist μ ν < ε
  apply lt_of_le_of_lt (b := ε / 2) _ (half_lt_self hε)
  apply levyProkhorovDist_le_of_forall_le μ ν hHalf.le
  intro δ B hδ hB'
  let A := Metric.thickening δ B
  have hf : Integrable f := integrable_latticeDensity hjρ hP hSum
  have hg : Integrable g := integrable_gaussianPDFReal 0 1
  have hf0 : ∀ x, 0 ≤ f x := latticeDensity_nonneg hjρ hP
  have hDiff : Integrable (fun x => |f x - g x|) := (hf.sub hg).abs
  have hIntA : (∫ x in A, f x) ≤ (∫ x in A, g x) + (∫ x, |f x - g x|) := by
    have hI := integral_mono (μ := volume.restrict A) hf.restrict (hg.restrict.add hDiff.restrict)
      (fun x => by
        change f x ≤ g x + |f x - g x|
        linarith only [le_abs_self (f x - g x)])
    change (∫ x in A, f x) ≤ ∫ x in A, g x + |f x - g x| at hI
    rw [integral_add hg.restrict hDiff.restrict] at hI
    exact hI.trans (add_le_add_right (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun x => abs_nonneg (f x - g x)) hDiff) _)
  have hUpper : μ B ≤ ∫⁻ x in A, ENNReal.ofReal (f x) :=
    latticeMeasure_le_lintegral_thickening hjρ (hjW.trans hδ) hP hB'
  rw [← ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_of_all _ hf0)] at hUpper
  refine hUpper.trans ?_
  have hν : ν A = ENNReal.ofReal (∫ x in A, g x) := gaussianReal_apply_eq_integral 0 one_ne_zero A
  rw [hν, ← ENNReal.ofReal_add (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))
    (hHalf.le.trans hδ.le)]
  exact ENNReal.ofReal_le_ofReal (hIntA.trans (add_le_add_right (hjD.trans hδ).le _))

end

end SixVertexJams.Probe

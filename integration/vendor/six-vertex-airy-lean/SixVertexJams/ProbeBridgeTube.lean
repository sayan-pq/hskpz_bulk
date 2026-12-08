import SixVertexJams.ProbeBridgeUniform
import SixVertexJams.BrownianTubeUniform

namespace SixVertexJams.Probe

open Set MeasureTheory Brownian
open scoped ENNReal NNReal

noncomputable section

/-- Uniform tube bound for interpolated scalar lattice bridges with tilt in a
positive compact set and standardized endpoints in a bounded interval. -/
theorem exists_uniform_shiftedScalarBridge_tube (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) (M L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (lam : ℝ) (hLam : lam ∈ K)
      (hn : 0 < n) (d : ℕ) (x : ℝ), |x| ≤ (M : ℝ) →
      |x + standardizedEndpoint W lam n d| ≤ (M : ℝ) →
      ∀ f : UnitPath, LipschitzWith L f → f unitTimeZero = x →
      f unitTimeOne = x + standardizedEndpoint W lam n d →
      q ≤ (shiftedScalarBridgeLaw W (hPos hLam) hn d x).toMeasure.real (Metric.ball f ε) := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨q₀, hq₀, hBrownian⟩ :=
    brownianUnitBridgeFromTo_lipschitz_tube_uniform M L hε₂
  let p : ℝ≥0∞ := min q₀ 1
  have hp : 0 < p := lt_min hq₀ zero_lt_one
  have hpTop : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let q : ℝ := p.toReal / 2
  have hq : 0 < q := half_pos (ENNReal.toReal_pos hp.ne' hpTop)
  let δ := min (ε / 2) q
  have hδ : 0 < δ := lt_min hε₂ hq
  let B : Set (ℝ × ℝ) := Icc (-(M : ℝ)) (M : ℝ) ×ˢ Icc (-(M : ℝ)) (M : ℝ)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N, hN⟩ := uniform_shiftedScalarBridgeLaw W hK hPos hB hδ
  refine ⟨q, hq, N, ?_⟩
  intro n hnN lam hLam hn d x hx hy f hf h0 h1
  let y := x + standardizedEndpoint W lam n d
  let μ := (shiftedScalarBridgeLaw W (hPos hLam) hn d x).toMeasure
  let ν := (brownianBridgeFromToLaw x y).toMeasure
  have hxy : (x, y) ∈ B := ⟨abs_le.mp hx, abs_le.mp hy⟩
  have hLP : levyProkhorovDist μ ν < δ := hN n hnN lam hLam hn d x hxy
  have hLP' : levyProkhorovEDist μ ν < ENNReal.ofReal δ := by
    have h := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hLP
    simpa only [levyProkhorovDist, ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top μ ν)] using h
  have hBound := right_measure_le_of_levyProkhorovEDist_lt hLP'
    (Metric.isOpen_ball : IsOpen (Metric.ball f (ε / 2))).measurableSet
  rw [ENNReal.toReal_ofReal hδ.le] at hBound
  have hSub : Metric.thickening δ (Metric.ball f (ε / 2)) ⊆ Metric.ball f ε :=
    (Metric.thickening_ball f δ (ε / 2)).trans
      (Metric.ball_subset_ball (by have h : δ ≤ ε / 2 := min_le_left _ _; linarith))
  have hLower : p ≤ ν (Metric.ball f (ε / 2)) :=
    (min_le_left _ _).trans (hBrownian x y hx hy f hf h0 h1)
  have hFinal : p ≤ μ (Metric.ball f ε) + ENNReal.ofReal δ :=
    hLower.trans (hBound.trans (add_le_add_left (measure_mono hSub) _))
  have hReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, ENNReal.ofReal_ne_top⟩) hFinal
  rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at hReal
  have hδq : δ ≤ q := min_le_right _ _
  change q ≤ (μ (Metric.ball f ε)).toReal
  dsimp only [q] at hδq ⊢
  linarith only [hReal, hδq]

end

end SixVertexJams.Probe

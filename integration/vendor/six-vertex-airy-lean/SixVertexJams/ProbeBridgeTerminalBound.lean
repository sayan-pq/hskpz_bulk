import SixVertexJams.ProbeBridgeTerminal

/-!
# Exponentially small completion error as the cutoff tends to one
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Brownian
open scoped Topology ENNReal

noncomputable section

private theorem div_endpointMass_le (W : Weights) {lam : ℝ}
    (hlam : 0 < lam) {l n : ℕ} (hl : 0 < l) (hn : 0 < n) (d : ℕ)
    (hL : (n : ℝ) ≤ 2 * (l : ℝ)) {T V G : ℝ}
    (hT : 0 < T) (hV : 0 < V) (hG : 0 < G)
    (hν : rowVariance ((W.c / W.b) ^ 2) lam ≤ V)
    (hM : G ≤ standardizedEndpointMass W lam n d) :
    T / Real.sqrt (l : ℝ) / endpointMass W lam n d ≤
      (T * Real.sqrt V * Real.sqrt 2) / G := by
  let ν := rowVariance ((W.c / W.b) ^ 2) lam
  let p := endpointMass W lam n d
  have hp : 0 < p := endpointMass_pos W hlam hn d
  have hν₀ : 0 < Real.sqrt ν := Real.sqrt_pos.mpr
    (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hlam)
  have hl₀ : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hl)
  have hn₀ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hR : Real.sqrt (n : ℝ) / Real.sqrt (l : ℝ) ≤ Real.sqrt 2 := by
    apply (div_le_iff₀ hl₀).mpr
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact Real.sqrt_le_sqrt hL
  change T / Real.sqrt (l : ℝ) / p ≤ _
  calc
    _ = T * Real.sqrt ν * (Real.sqrt (n : ℝ) / Real.sqrt (l : ℝ)) /
        standardizedEndpointMass W lam n d := by
      unfold standardizedEndpointMass
      change _ = T * Real.sqrt ν * (Real.sqrt (n : ℝ) / Real.sqrt (l : ℝ)) /
        (Real.sqrt ν * (Real.sqrt (n : ℝ) * p))
      field_simp [hp.ne', hν₀.ne', hl₀.ne', hn₀.ne']
    _ ≤ (T * Real.sqrt V * Real.sqrt 2) / standardizedEndpointMass W lam n d := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hν) hT.le) hR
          (div_nonneg hn₀.le hl₀.le) (by positivity)) (hG.le.trans hM)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hG hM

/-- For cutoffs whose limiting suffix length is (r), the completion error
has a bound of order `exp(-c δ²/r)`, with constants independent of (r<1/2). -/
theorem eventually_probeBridgeCompletion_error (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (hlam : ∀ j, 0 < lam j) (hLam : ∀ᶠ j in atTop, lam j ∈ K)
    (n d : ℕ → ℕ) (hN : Tendsto n atTop atTop) {b : ℝ}
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (n j) (d j)) atTop (𝓝 b)) :
    ∃ C > 0, ∃ c > 0, ∀ (l m : ℕ → ℕ)
      (_hAdd : ∀ j, l j + m j = n j) (_hl : ∀ j, 0 < l j) (_hm : ∀ j, 0 < m j)
      (hFrac : ∀ j, (l j : ℝ) / ((l j + m j : ℕ) : ℝ) ∈ Ioo 0 1)
      {r : ℝ}, r ∈ Ioo 0 (1 / 2) →
      Tendsto (fun j => (m j : ℝ) / (n j : ℝ)) atTop (𝓝 r) →
      ∀ δ > 0, ∀ᶠ j in atTop,
      (scalarBridgeMeasure W (hlam j) (l j + m j) (d j)).real
        {x | δ < dist (scaledProbePath W (lam j) x)
          (completePrefix ((l j : ℝ) / ((l j + m j : ℕ) : ℝ))
            (standardizedEndpoint W (lam j) (l j + m j) (d j))
            (brownianPrefixPath _ (hFrac j).1.le (hFrac j).2.le (scaledProbePath W (lam j) x)))} ≤
      C * Real.exp (-c * δ ^ 2 / r) := by
  obtain ⟨T, hT, hUpper⟩ := exists_endpointMass_upper W hK hPos
  obtain ⟨v, hv, V, hV, hVar⟩ := exists_variance_bounds W hK hPos
  obtain ⟨q, hq, hTail⟩ := exists_productMeasure_chordDeviation_tail W hK hPos
  let G := gaussianDensity 1 b / 2
  have hG : 0 < G := div_pos (gaussianDensity_pos one_pos _) (by norm_num)
  have hGM : ∀ᶠ j in atTop, G < standardizedEndpointMass W (lam j) (n j) (d j) :=
    (tendsto_standardizedEndpointMass W hK hPos lam n d hLam hN hB) (Ioi_mem_nhds (half_lt_self (gaussianDensity_pos one_pos b)))
  let C := T * Real.sqrt V * Real.sqrt 2 / G
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2 * C, by positivity, q * v / 8, by positivity, ?_⟩
  intro l m hAdd hl hm hFrac r hr hR δ hδ
  have hr₀ : 0 < r := hr.1
  have hR2 : r < 2 * r := by rw [two_mul]; exact lt_add_of_pos_right r hr₀
  have hα : ∀ᶠ j in atTop, (m j : ℝ) / (n j : ℝ) < min (1 / 2) (2 * r) :=
    hR (Iio_mem_nhds (lt_min hr.2 hR2))
  have hρ := (tendsto_probeScale_atTop W hK hPos lam n hLam hN).const_mul_atTop (show 0 < δ / 2 by positivity)
  have hLarge := hρ.eventually_ge_atTop (δ ^ 2 * v / (8 * r))
  filter_upwards [hLam, hGM, hα, hLarge] with j hj hG' hα' hLarge'
  let ν := rowVariance ((W.c / W.b) ^ 2) (lam j)
  let ρ := probeBlockScale W (lam j) (l j + m j)
  let U := δ / 2 * ρ
  have hν : 0 < ν := hv.trans_le (hVar _ hj).1
  have hn : 0 < l j + m j := by have := hl j; omega
  have hl₀ : 0 < Real.sqrt (l j : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hl j)
  have hn₀ : 0 < ((l j + m j : ℕ) : ℝ) := by exact_mod_cast hn
  have hm₀ : 0 < (m j : ℝ) := by exact_mod_cast hm j
  have hρ₀ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr hν) (Real.sqrt_pos.mpr hn₀)
  have hU : 0 ≤ U := (mul_pos (by positivity) hρ₀).le
  rw [← hAdd j] at hG' hα' hLarge'
  have hHalf : ((l j + m j : ℕ) : ℝ) ≤ 2 * (l j : ℝ) := by
    have hLo := (div_lt_iff₀ hn₀).mp (hα'.trans_le (min_le_left _ _))
    rw [Nat.cast_add] at *
    linarith only [hLo]
  have hRatio := div_endpointMass_le W (hlam j) (hl j) hn (d j) hHalf hT hV hG (hVar _ hj).2 hG'.le
  have hUpper' (e : ℕ) : endpointMass W (lam j) (l j) e ≤ T / Real.sqrt (l j : ℝ) :=
    (le_div_iff₀ hl₀).mpr (by simpa only [mul_comm] using hUpper _ hj (l j) e)
  have hErr := scalarBridge_completion_error_le W (hlam j) (hl j) (hm j) (d j)
    (div_nonneg hT.le hl₀.le) hUpper' hU
  have hCut : 2 * (U / ρ) = δ := by unfold U; field_simp [hρ₀.ne']
  change (scalarBridgeMeasure W (hlam j) (l j + m j) (d j)).real _ ≤ _
  rw [← hCut]
  refine hErr.trans ?_
  have hMin : δ ^ 2 * v / (8 * r) ≤ min (U ^ 2 / (m j : ℝ)) U := by
    apply le_min _ hLarge'
    have hFrac' : (2 * r)⁻¹ ≤ ((l j + m j : ℕ) : ℝ) / (m j : ℝ) := by
      have h := hα'.trans_le (min_le_right _ _)
      rw [← inv_div]
      exact (inv_le_inv₀ (by positivity) (div_pos hm₀ hn₀)).mpr h.le
    have he : U ^ 2 / (m j : ℝ) = (δ ^ 2 * ν / 4) * (((l j + m j : ℕ) : ℝ) / (m j : ℝ)) := by
      change (δ / 2 * (Real.sqrt ν * Real.sqrt ((l j + m j : ℕ) : ℝ))) ^ 2 / (m j : ℝ) = _
      rw [mul_pow, mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt hn₀.le]
      ring
    rw [he, show δ ^ 2 * v / (8 * r) = (δ ^ 2 * v / 4) * (2 * r)⁻¹ by ring]
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hVar _ hj).1 (sq_nonneg δ)) (by norm_num)) hFrac' (by positivity) (by positivity)
  have hWalk := hTail _ hj (hm j) U hU
  refine (mul_le_mul hRatio hWalk measureReal_nonneg hC.le).trans ?_
  change C * (2 * Real.exp _) ≤ 2 * C * Real.exp _
  rw [← mul_assoc, mul_comm C 2, hCut]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity : 0 ≤ 2 * C)
  have hE := mul_le_mul_of_nonneg_left hMin hq.le
  calc
    _ ≤ -(q * (δ ^ 2 * v / (8 * r))) := by linarith only [hE]
    _ = _ := by ring

end

end SixVertexJams.Probe

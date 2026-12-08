import AHPortCompat
import AggarwalHuang.IntegralFourFunctions
import SixVertexJams.FourFunctions
import SixVertexJams.IndependentBridgeMesh

/-!
# Height comparison at a finite Brownian bridge mesh

The Gaussian transition weights satisfy the ordered minor inequality.
Pointwise minima and maxima preserve the ordered mesh constraints when
both endpoints and both walls are raised. The integral four-functions
inequality gives stochastic height comparison on the finite mesh.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.RowBridge
open scoped BigOperators ENNReal

noncomputable section

theorem heatDensity_totallyPositive2 {s : ℝ} (hs : 0 < s) :
    TotallyPositive2 (fun x y => heatDensity s (y-x)) := by
  intro a c b d hac hbd
  have h := mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hbd)
  have hE : -(d-a)^2 / (2*s) + -(b-c)^2 / (2*s) ≤
      -(b-a)^2 / (2*s) + -(d-c)^2 / (2*s) := by
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right (by positivity : 0 < 2*s)]
    nlinarith only [h]
  simp only [heatDensity]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ ((Real.sqrt (2 * Real.pi * s))⁻¹),
    ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)

private theorem meshWithEndpoints_inf {m : ℕ} (a a' b b' : ℝ) (ha : a ≤ a') (hb : b ≤ b')
    (x y : Fin m → ℝ) (i : Fin (m+2)) :
    meshWithEndpoints a b (x ⊓ y) i =
      min (meshWithEndpoints a b x i) (meshWithEndpoints a' b' y i) := by
  cases i using Fin.lastCases with
  | last => simp [min_eq_left hb]
  | cast i =>
    cases i using Fin.cases with
    | zero =>
      rw [show (0 : Fin (m+1)).castSucc = 0 from Fin.ext rfl]
      simp [min_eq_left ha]
    | succ i =>
      simp only [meshWithEndpoints_interior, Pi.inf_apply]

private theorem meshWithEndpoints_sup {m : ℕ} (a a' b b' : ℝ) (ha : a ≤ a') (hb : b ≤ b')
    (x y : Fin m → ℝ) (i : Fin (m+2)) :
    meshWithEndpoints a' b' (x ⊔ y) i =
      max (meshWithEndpoints a b x i) (meshWithEndpoints a' b' y i) := by
  cases i using Fin.lastCases with
  | last => simp [max_eq_right hb]
  | cast i =>
    cases i using Fin.cases with
    | zero =>
      rw [show (0 : Fin (m+1)).castSucc = 0 from Fin.ext rfl]
      simp [max_eq_right ha]
    | succ i =>
      simp only [meshWithEndpoints_interior, Pi.sup_apply]

private def bridgeMeshHeatWeight {m n : ℕ} (a b : Fin n → ℝ) (z : Fin m → Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin (m+1),
    let t := meshWithEndpoints (a i) (b i) (fun k => z k i)
    heatDensity (1/(m+1 : ℝ)) (t j.succ - t j.castSucc)

private def meshEndpointNormalizer {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ∏ i, heatDensity 1 (b i - a i)

private theorem meshEndpointNormalizer_pos {n : ℕ} (a b : Fin n → ℝ) :
    0 < meshEndpointNormalizer a b :=
  Finset.prod_pos fun _ _ => heatDensity_pos zero_lt_one _

private theorem independentBridgeMeshDensity_eq {m n : ℕ} (a b : Fin n → ℝ) (z : Fin m → Fin n → ℝ) :
    independentBridgeMeshDensity a b z = bridgeMeshHeatWeight a b z / meshEndpointNormalizer a b := by
  rw [independentBridgeMeshDensity, bridgeMeshHeatWeight, meshEndpointNormalizer, ← Finset.prod_div_distrib]
  simp only [bridgeMeshPositionDensity, Nat.cast_add, Nat.cast_one]

private theorem bridgeMeshHeatWeight_lattice {m n : ℕ} {a a' b b' : Fin n → ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (x y : Fin m → Fin n → ℝ) :
    bridgeMeshHeatWeight a b x * bridgeMeshHeatWeight a' b' y ≤
      bridgeMeshHeatWeight a b (x ⊓ y) * bridgeMeshHeatWeight a' b' (x ⊔ y) := by
  unfold bridgeMeshHeatWeight
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.prod_nonneg fun j _ => mul_nonneg (heatDensity_pos (by positivity) _).le
      (heatDensity_pos (by positivity) _).le
  · intro i _
    apply Finset.prod_le_prod₀
    · intro j _
      exact mul_nonneg (heatDensity_pos (by positivity) _).le (heatDensity_pos (by positivity) _).le
    · intro j _
      let u := meshWithEndpoints (a i) (b i) (fun k => x k i)
      let v := meshWithEndpoints (a' i) (b' i) (fun k => y k i)
      have hInf (k : Fin (m+2)) :
          meshWithEndpoints (a i) (b i) (fun j => (x ⊓ y) j i) k = min (u k) (v k) :=
        meshWithEndpoints_inf _ _ _ _ (ha i) (hb i) _ _ _
      have hSup (k : Fin (m+2)) :
          meshWithEndpoints (a' i) (b' i) (fun j => (x ⊔ y) j i) k = max (u k) (v k) :=
        meshWithEndpoints_sup _ _ _ _ (ha i) (hb i) _ _ _
      rw [hInf, hInf, hSup, hSup]
      exact totallyPositive2_lattice (heatDensity_totallyPositive2 (by positivity))
        (u j.castSucc) (u j.succ) (v j.castSucc) (v j.succ)

private theorem independentBridgeMeshDensity_lattice {m n : ℕ} {a a' b b' : Fin n → ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (x y : Fin m → Fin n → ℝ) :
    independentBridgeMeshDensity a b x * independentBridgeMeshDensity a' b' y ≤
      independentBridgeMeshDensity a b (x ⊓ y) * independentBridgeMeshDensity a' b' (x ⊔ y) := by
  simp only [independentBridgeMeshDensity_eq, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (bridgeMeshHeatWeight_lattice ha hb x y)
    (mul_nonneg (meshEndpointNormalizer_pos _ _).le (meshEndpointNormalizer_pos _ _).le)

/-- A time mesh of decreasing paths strictly between its lower and upper walls.
Infinite heights are allowed for absent walls. -/
def meshWallEvent {m n : ℕ} (l u : Fin m → EReal) : Set (Fin m → Fin n → ℝ) :=
  {z | ∀ t, StrictAnti (z t) ∧ ∀ i, l t < (z t i : EReal) ∧ (z t i : EReal) < u t}

theorem measurableSet_meshWallEvent {m n : ℕ} (l u : Fin m → EReal) :
    MeasurableSet (meshWallEvent (n := n) l u) := by
  have hEval (t : Fin m) (i : Fin n) : Measurable (fun z : Fin m → Fin n → ℝ => z t i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply t)
  have hC (t : Fin m) (i : Fin n) :
      Measurable (fun z : Fin m → Fin n → ℝ => (z t i : EReal)) :=
    continuous_coe_real_ereal.measurable.comp (hEval t i)
  have hE : meshWallEvent (n := n) l u =
      ⋂ t, (⋂ i, ⋂ j, ⋂ (_ : i < j), {z | z t j < z t i}) ∩
      (⋂ i, {z | l t < (z t i : EReal)} ∩ {z | (z t i : EReal) < u t}) := by
    ext z
    simp [meshWallEvent, StrictAnti]
  rw [hE]
  exact MeasurableSet.iInter fun t =>
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hEval t j) (hEval t i)).inter
      (MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (hC t i)).inter
        (measurableSet_lt (hC t i) measurable_const))

theorem meshWallEvent_inf_sup {m n : ℕ} {l l' u u' : Fin m → EReal}
    (hl : l ≤ l') (hu : u ≤ u') {x y : Fin m → Fin n → ℝ}
    (hx : x ∈ meshWallEvent l u) (hy : y ∈ meshWallEvent l' u') :
    x ⊓ y ∈ meshWallEvent l u ∧ x ⊔ y ∈ meshWallEvent l' u' := by
  constructor
  · intro t
    exact ⟨fun i j h => min_lt_min ((hx t).1 h) ((hy t).1 h), fun i => by
      change l t < ((min (x t i) (y t i) : ℝ) : EReal) ∧
        ((min (x t i) (y t i) : ℝ) : EReal) < u t
      rw [show ((min (x t i) (y t i) : ℝ) : EReal) = min (x t i : EReal) (y t i : EReal) from
        Monotone.map_min (fun _ _ h => EReal.coe_le_coe_iff.mpr h)]
      exact ⟨lt_min ((hx t).2 i).1 ((hl t).trans_lt ((hy t).2 i).1),
        (min_le_left _ _).trans_lt ((hx t).2 i).2⟩⟩
  · intro t
    exact ⟨fun i j h => max_lt_max ((hx t).1 h) ((hy t).1 h), fun i => by
      change l' t < ((max (x t i) (y t i) : ℝ) : EReal) ∧
        ((max (x t i) (y t i) : ℝ) : EReal) < u' t
      rw [show ((max (x t i) (y t i) : ℝ) : EReal) = max (x t i : EReal) (y t i : EReal) from
        Monotone.map_max (fun _ _ h => EReal.coe_le_coe_iff.mpr h)]
      exact ⟨((hy t).2 i).1.trans_le (le_max_right _ _),
        max_lt (((hx t).2 i).2.trans_le (hu t)) ((hy t).2 i).2⟩⟩

private theorem heatDensity_le_const {s : ℝ} (hs : 0 < s) (x : ℝ) :
    heatDensity s x ≤ (Real.sqrt (2*Real.pi*s))⁻¹ := by
  unfold heatDensity
  have he : Real.exp (-x^2/(2*s)) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact mul_le_of_le_one_right (by positivity) he

private theorem independentBridgeMeshDensity_nonneg {m n : ℕ} (a b : Fin n → ℝ)
    (z : Fin m → Fin n → ℝ) : 0 ≤ independentBridgeMeshDensity a b z :=
  Finset.prod_nonneg fun _ _ => bridgeMeshPositionDensity_nonneg _ _ _

private theorem independentBridgeMeshDensity_le {m n : ℕ} (a b : Fin n → ℝ) (z : Fin m → Fin n → ℝ) :
    independentBridgeMeshDensity a b z ≤
      ((Real.sqrt (2*Real.pi*(1/(m+1 : ℝ))))⁻¹)^((m+1)*n) / meshEndpointNormalizer a b := by
  rw [independentBridgeMeshDensity_eq]
  apply div_le_div_of_nonneg_right _ (meshEndpointNormalizer_pos _ _).le
  unfold bridgeMeshHeatWeight
  let C := (Real.sqrt (2*Real.pi*(1/(m+1 : ℝ))))⁻¹
  calc
    _ ≤ ∏ _ : Fin n, ∏ _ : Fin (m+1), C := by
      apply Finset.prod_le_prod₀
      · intro _ _
        exact Finset.prod_nonneg fun _ _ => (heatDensity_pos (by positivity) _).le
      · intro _ _
        exact Finset.prod_le_prod₀ (fun _ _ => (heatDensity_pos (by positivity) _).le)
          (fun _ _ => heatDensity_le_const (by positivity) _)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, C]

private theorem integrable_independentBridgeMeshDensity {m n : ℕ} (hm : 0 < m) (a b : Fin n → ℝ) :
    Integrable (@independentBridgeMeshDensity n m a b) := by
  refine ⟨(measurable_independentBridgeMeshDensity a b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (independentBridgeMeshDensity_nonneg a b))]
  rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
    ← independentBridgeMeshPositions_law hm]
  haveI : IsProbabilityMeasure ((independentUnitBridges a b).map (independentBridgeMeshPositions m)) :=
    Measure.isProbabilityMeasure_map (measurable_independentBridgeMeshPositions m).aemeasurable
  simp

/-- The ordered mesh densities obey the integral Holley comparison for
constraints closed under minima and maxima across the two sets. -/
theorem bridgeMesh_expectation_compare_of_inf_sup {m n : ℕ} (hm : 0 < m)
    {a a' b b' : Fin n → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    {W W' : Set (Fin m → Fin n → ℝ)} (hW : MeasurableSet W) (hW' : MeasurableSet W')
    (hWS : ∀ ⦃x y⦄, x ∈ W → y ∈ W' → x ⊓ y ∈ W ∧ x ⊔ y ∈ W')
    (f g : (Fin m → Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x y, f x ≤ g (x ⊔ y))
    (hfI : ∀ z, f z ∈ Icc 0 1) (hgI : ∀ z, g z ∈ Icc 0 1) :
    (∫ z in W, f z * independentBridgeMeshDensity a b z) *
      (∫ z in W', independentBridgeMeshDensity a' b' z) ≤
    (∫ z in W, independentBridgeMeshDensity a b z) *
      (∫ z in W', g z * independentBridgeMeshDensity a' b' z) := by
  classical
  let p := independentBridgeMeshDensity (m := m) a b
  let q := independentBridgeMeshDensity (m := m) a' b'
  let p' := W.indicator p
  let q' := W'.indicator q
  have hp := (measurable_independentBridgeMeshDensity (m := m) a b).indicator hW
  have hq := (measurable_independentBridgeMeshDensity (m := m) a' b').indicator hW'
  have hpi := (integrable_independentBridgeMeshDensity hm a b).indicator hW
  have hqi := (integrable_independentBridgeMeshDensity hm a' b').indicator hW'
  let C (x y : Fin n → ℝ) :=
    ((Real.sqrt (2*Real.pi*(1/(m+1 : ℝ))))⁻¹)^((m+1)*n) / meshEndpointNormalizer x y
  let M := max 0 (max (C a b) (C a' b'))
  have hM : 0 ≤ M := le_max_left _ _
  have hpI : ∀ z, p' z ∈ Icc 0 M := by
    intro z
    by_cases hz : z ∈ W
    · rw [show p' z = p z from indicator_of_mem hz _]
      exact ⟨independentBridgeMeshDensity_nonneg _ _ _,
        (independentBridgeMeshDensity_le _ _ _).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · simpa [p', hz] using hM
  have hqI : ∀ z, q' z ∈ Icc 0 M := by
    intro z
    by_cases hz : z ∈ W'
    · rw [show q' z = q z from indicator_of_mem hz _]
      exact ⟨independentBridgeMeshDensity_nonneg _ _ _,
        (independentBridgeMeshDensity_le _ _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · simpa [q', hz] using hM
  have hIp (z : Fin m → Fin n → ℝ) : f z * p' z ∈ Icc 0 M :=
    ⟨mul_nonneg (hfI z).1 (hpI z).1, (mul_le_of_le_one_left (hpI z).1 (hfI z).2).trans (hpI z).2⟩
  have hIq (z : Fin m → Fin n → ℝ) : g z * q' z ∈ Icc 0 M :=
    ⟨mul_nonneg (hgI z).1 (hqI z).1, (mul_le_of_le_one_left (hqI z).1 (hgI z).2).trans (hqI z).2⟩
  have hmul (f : (Fin m → Fin n → ℝ) → ℝ) (hf : Measurable f)
      (hfI : ∀ z, f z ∈ Icc 0 1) (r : (Fin m → Fin n → ℝ) → ℝ) (hr : Measurable r) (hri : Integrable r)
      (hr0 : ∀ z, 0 ≤ r z) : Integrable (fun z => f z * r z) := by
    apply hri.mono' (hf.mul hr).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfI z).1 (hr0 z))]
      exact mul_le_of_le_one_left (hr0 z) (hfI z).2
  have h := integral_four_functions_volume_array (fun z => f z * p' z) q' p' (fun z => g z * q' z)
    (hf.mul hp) hq hp (hg.mul hq) (hmul f hf hfI _ hp hpi fun z => (hpI z).1) hqi hpi
    (hmul g hg hgI _ hq hqi fun z => (hqI z).1) hIp hqI hpI hIq
  have h' := h (by
    intro x y
    by_cases hx : x ∈ W
    · by_cases hy : y ∈ W'
      · obtain ⟨hmin,hmax⟩ : x ⊓ y ∈ W ∧ x ⊔ y ∈ W' := hWS hx hy
        simp only [p', q', indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmin,
          indicator_of_mem hmax]
        rw [mul_assoc, mul_left_comm (p (x ⊓ y)) _]
        exact mul_le_mul (hfg x y) (independentBridgeMeshDensity_lattice ha hb x y)
          (mul_nonneg (independentBridgeMeshDensity_nonneg _ _ _) (independentBridgeMeshDensity_nonneg _ _ _))
          (hgI _).1
      · simp only [q', indicator_of_notMem hy, mul_zero]
        exact mul_nonneg (hpI _).1 (hIq _).1
    · simp only [p', indicator_of_notMem hx, mul_zero, zero_mul]
      exact mul_nonneg (hpI _).1 (hIq _).1)
  change (∫ z, f z * W.indicator p z) * (∫ z, W'.indicator q z) ≤
    (∫ z, W.indicator p z) * (∫ z, g z * W'.indicator q z) at h'
  have h₁ : MeasurableSet W := hW
  have h₂ : MeasurableSet W' := hW'
  have hindicator (f : (Fin m → Fin n → ℝ) → ℝ) (U : Set (Fin m → Fin n → ℝ)) (r : (Fin m → Fin n → ℝ) → ℝ)
      (z : Fin m → Fin n → ℝ) : f z * U.indicator r z = U.indicator (fun y => f y * r y) z := by
    by_cases h : z ∈ U <;> simp [h]
  simp_rw [hindicator] at h'
  have hIp' := integral_indicator (μ := volume) (f := fun z => f z * p z) h₁
  have hIq' := integral_indicator (μ := volume) (f := fun z => g z * q z) h₂
  have hP' := integral_indicator (μ := volume) (f := p) h₁
  have hQ' := integral_indicator (μ := volume) (f := q) h₂
  rwa [hIp', hIq', hP', hQ'] at h'

/-- The ordered mesh density is a Holley pair with respect to simultaneous
upward changes of endpoints and walls. -/
theorem avoidanceMesh_expectation_compare {m n : ℕ} (hm : 0 < m) {a a' b b' : Fin n → ℝ}
    {l l' u u' : Fin m → EReal} (ha : a ≤ a') (hb : b ≤ b') (hl : l ≤ l') (hu : u ≤ u')
    (f : (Fin m → Fin n → ℝ) → ℝ) (hf : Measurable f) (hfm : Monotone f)
    (hfI : ∀ z, f z ∈ Icc 0 1) :
    (∫ z in meshWallEvent l u, f z * independentBridgeMeshDensity a b z) *
      (∫ z in meshWallEvent l' u', independentBridgeMeshDensity a' b' z) ≤
    (∫ z in meshWallEvent l u, independentBridgeMeshDensity a b z) *
      (∫ z in meshWallEvent l' u', f z * independentBridgeMeshDensity a' b' z) := by
  apply bridgeMesh_expectation_compare_of_inf_sup hm ha hb
    (measurableSet_meshWallEvent l u) (measurableSet_meshWallEvent l' u')
    (fun _ _ hx hy => meshWallEvent_inf_sup hl hu hx hy) f f hf hf (fun _ _ => hfm le_sup_left) hfI hfI

end

end AggarwalHuang

import AHPortCompat
import SixVertexJams.BrownianMeshIncrements
import SixVertexJams.BrownianBridgeReversal
import SixVertexJams.OrderedHeatMesh

/-!
# The density of the first increments of a Brownian bridge mesh
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal

noncomputable section

open SixVertexJams.Dyson

private theorem heatMeshTime_zero (m : ℕ) : heatMeshTime m 0 = unitTimeZero := by
  apply Subtype.ext
  cases m with
  | zero => simp [heatMeshTime, unitTimeZero]
  | succ m => simp [heatMeshTime, unitTimeZero]

private theorem heatMeshTime_last {m : ℕ} (hm : 0 < m) :
    heatMeshTime m (Fin.last m) = unitTimeOne := by
  apply Subtype.ext
  change (m : ℝ) / (m : ℝ) = 1
  exact div_self (by exact_mod_cast hm.ne')

private theorem heatMeshTime_monotone (m : ℕ) :
    Monotone (fun i => (heatMeshTime m i : ℝ)) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Fin.le_iff_val_le_val.mp hij)) (Nat.cast_nonneg _)

private theorem heatMeshTime_step {m : ℕ} (i : Fin m) :
    (heatMeshTime m i.succ : ℝ) - (heatMeshTime m i.castSucc : ℝ) = 1 / (m : ℝ) := by
  change ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) - (i.val : ℝ) / (m : ℝ) = _
  rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]

private theorem meshIncrements_smul {m : ℕ} (u : Fin (m + 1) → UnitTime)
    (c : ℝ) (p : UnitPath) : meshIncrements u (c • p) = fun i => c * meshIncrements u p i := by
  funext i
  change c * p (u i.succ) - c * p (u i.castSucc) = c * (p (u i.succ) - p (u i.castSucc))
  ring

private theorem sum_meshIncrements {m : ℕ} (u : Fin (m + 1) → UnitTime) (p : UnitPath) :
    (∑ i, meshIncrements u p i) = p (u (Fin.last m)) - p (u 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    let v (i : Fin (m + 1)) := u i.castSucc
    have h : (∑ i : Fin m, meshIncrements u p i.castSucc) = ∑ i : Fin m, meshIncrements v p i := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [h, ih v, meshIncrements]
    change p (u (Fin.last m).castSucc) - p (u 0) +
      (p (u (Fin.last (m + 1))) - p (u (Fin.last m).castSucc)) = _
    ring

private theorem scaledBrownianMeshIncrements {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) :
    ((brownianUnitMeasure.map (fun p : UnitPath => Real.sqrt a • p)).map
      (meshIncrements (heatMeshTime m))) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 (a / (m : ℝ)).toNNReal) := by
  let S (p : UnitPath) := Real.sqrt a • p
  let T (z : Fin m → ℝ) (i : Fin m) := Real.sqrt a * z i
  have hS : Measurable S := by unfold S; fun_prop
  have hT : Measurable T := Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  have hE := (continuous_meshIncrements (heatMeshTime m)).measurable
  have he : meshIncrements (heatMeshTime m) ∘ S = T ∘ meshIncrements (heatMeshTime m) := by
    funext p
    exact meshIncrements_smul _ _ _
  rw [Measure.map_map hE hS, he, ← Measure.map_map hT hE,
    brownianUnitMeasure_meshIncrements _ (heatMeshTime_monotone m)]
  simp only [heatMeshTime_step]
  let ρ := gaussianReal 0 (1 / (m : ℝ)).toNNReal
  haveI (i : Fin m) : SigmaFinite (ρ.map (fun z => Real.sqrt a * z)) := by
    haveI : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
    haveI : IsProbabilityMeasure (ρ.map (fun z => Real.sqrt a * z)) :=
      Measure.isProbabilityMeasure_map (measurable_const.mul measurable_id).aemeasurable
    infer_instance
  change (Measure.pi (fun _ : Fin m => ρ)).map T = _
  rw [show T = (fun z : Fin m → ℝ => fun i => Real.sqrt a * z i) from rfl,
    Measure.pi_map_pi (f := fun _ : Fin m => fun z : ℝ => Real.sqrt a * z)
      (fun i => (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  unfold ρ
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  change (Real.sqrt a) ^ 2 * ↑(1 / (m : ℝ)).toNNReal = ↑(a / (m : ℝ)).toNNReal
  rw [Real.sq_sqrt ha, Real.coe_toNNReal _ (div_nonneg zero_le_one hm'.le),
    Real.coe_toNNReal _ (div_nonneg ha hm'.le), mul_one_div]

/-- The first `m` increments of the mesh with `m+1` steps. -/
def bridgeMeshIncrements (m : ℕ) (p : UnitPath) : Fin m → ℝ :=
  meshIncrements (fun i : Fin (m + 1) => heatMeshTime (m + 1) i.castSucc) p

theorem continuous_bridgeMeshIncrements (m : ℕ) : Continuous (bridgeMeshIncrements m) := by
  unfold bridgeMeshIncrements
  exact continuous_meshIncrements _

/-- The mesh increments, before the last step, have the product heat law
reweighted by a single endpoint likelihood. -/
theorem brownianUnitBridgeMeshIncrements_law {m : ℕ} (hm : 0 < m) (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map (bridgeMeshIncrements m) =
      (Measure.pi (fun _ : Fin m => gaussianReal 0 (1 / ((m + 1 : ℕ) : ℝ)).toNNReal)).withDensity
        (fun d => ENNReal.ofReal
          (gaussianPDFReal 0 (1 / ((m + 1 : ℕ) : ℝ)).toNNReal (y - x - ∑ i, d i) /
            gaussianPDFReal 0 1 (y - x))) := by
  let b := y - x
  rw [← brownianUnitBridgeFromTo_translate x y, Measure.map_map
    (continuous_bridgeMeshIncrements m).measurable (continuous_translateUnitPath x).measurable]
  have hInv : bridgeMeshIncrements m ∘ translateUnitPath x = bridgeMeshIncrements m := by
    funext p i
    change p _ + x - (p _ + x) = _
    unfold bridgeMeshIncrements meshIncrements
    ring
  rw [hInv]
  let k : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
  let Δ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hN : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hk₀ : 0 ≤ k := div_nonneg hm'.le hN.le
  have hk₁ : k < 1 := (div_lt_one hN).mpr (by exact_mod_cast Nat.lt_succ_self m)
  have hΔ : 1 - k = Δ := by
    unfold k Δ
    field_simp [hN.ne']
    push_cast
    ring
  let P := brownianPrefixPath k hk₀ hk₁.le
  let E := meshIncrements (heatMeshTime m)
  have hE := (continuous_meshIncrements (heatMeshTime m)).measurable
  have hP := (continuous_brownianPrefixPath k hk₀ hk₁.le).measurable
  have hIndex (i : Fin (m + 1)) :
      prefixTime k hk₀ hk₁.le (heatMeshTime m i) = heatMeshTime (m + 1) i.castSucc := by
    apply Subtype.ext
    change (m : ℝ) / ((m + 1 : ℕ) : ℝ) * ((i.val : ℝ) / (m : ℝ)) =
      (i.val : ℝ) / ((m + 1 : ℕ) : ℝ)
    field_simp [hm'.ne', hN.ne']
  have hEq : bridgeMeshIncrements m = E ∘ P := by
    funext p i
    change p (heatMeshTime (m + 1) i.succ.castSucc) - p (heatMeshTime (m + 1) i.castSucc.castSucc) =
      p (prefixTime k hk₀ hk₁.le (heatMeshTime m i.succ)) -
        p (prefixTime k hk₀ hk₁.le (heatMeshTime m i.castSucc))
    rw [hIndex, hIndex]
  rw [hEq, ← Measure.map_map hE hP, brownianUnitBridgeFromTo_prefix_law hk₀ hk₁,
    weightedBrownianPrefixLaw_eq_withDensity, hΔ]
  let S (p : UnitPath) := Real.sqrt k • p
  let ν := brownianUnitMeasure.map S
  have hS : Measurable S := by unfold S; fun_prop
  let w (d : Fin m → ℝ) := ENNReal.ofReal (gaussianPDFReal 0 Δ.toNNReal (b - ∑ i, d i) /
    gaussianPDFReal 0 1 b)
  have hw : Measurable w := (((measurable_gaussianPDFReal _ _).comp
    (measurable_const.sub (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)))).div_const _).ennreal_ofReal
  have hz : ∀ᵐ p ∂ν, p unitTimeZero = 0 := by
    rw [ae_map_iff hS.aemeasurable (isClosed_eq (continuous_eval_const (x := unitTimeZero))
      continuous_const).measurableSet]
    filter_upwards [brownianUnitMeasure_zero_ae] with p hp
    change Real.sqrt k * p unitTimeZero = 0
    rw [hp, mul_zero]
  have hW : (fun p : UnitPath => ENNReal.ofReal (gaussianPDFReal 0 Δ.toNNReal
      (b - p unitTimeOne) / gaussianPDFReal 0 1 b)) =ᵐ[ν] w ∘ E := by
    filter_upwards [hz] with p hp
    change _ = ENNReal.ofReal (gaussianPDFReal 0 Δ.toNNReal (b - ∑ i, meshIncrements (heatMeshTime m) p i) /
      gaussianPDFReal 0 1 b)
    rw [sum_meshIncrements, heatMeshTime_last hm, heatMeshTime_zero, hp, sub_zero]
  change (ν.withDensity _).map E = _
  rw [withDensity_congr_ae hW, map_withDensity_comp _ hE hw]
  have hΔ' : k / (m : ℝ) = Δ := by
    unfold k Δ
    field_simp [hm'.ne', hN.ne']
  rw [show ν.map E = _ from scaledBrownianMeshIncrements hm k hk₀, hΔ']

end

end SixVertexJams.Brownian

import SixVertexJams.OrderedHeatRatio
import SixVertexJams.BrownianContinuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Determinant weights on increasingly fine Brownian meshes
-/

namespace SixVertexJams.Dyson

open Matrix Set Filter Finset Brownian
open scoped Topology BigOperators

noncomputable section

abbrev VectorUnitPath (n : ℕ) := C(UnitTime, Fin n → ℝ)

def heatMeshTime (m : ℕ) (j : Fin (m + 1)) : UnitTime :=
  ⟨(j.val : ℝ) / (m : ℝ), by positivity, by
    by_cases hm : m = 0
    · simp [hm]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    exact (div_le_one hm').mpr (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)⟩

/-- The ratio on every time step, with zero weight when sampled paths cross. -/
def heatMeshWeight {n : ℕ} (m : ℕ) (p : VectorUnitPath n) : ℝ :=
  if ∀ j : Fin (m + 1), StrictMono (p (heatMeshTime m j)) then
    ∏ j : Fin m, orderedHeatRatio (1 / (m : ℝ))
      (p (heatMeshTime m j.castSucc)) (p (heatMeshTime m j.succ))
  else 0

theorem heatMeshWeight_mem_unit {n : ℕ} (m : ℕ) (p : VectorUnitPath n) :
    heatMeshWeight m p ∈ Set.Icc 0 1 := by
  unfold heatMeshWeight
  split_ifs with h
  · cases m with
    | zero => simp
    | succ m =>
      have hT := fun j : Fin (m + 1) => orderedHeatRatio_mem_unit (by positivity : 0 < 1 / ((m + 1 : ℕ) : ℝ))
        (h j.castSucc) (h j.succ)
      exact ⟨Finset.prod_nonneg (fun i _ => (hT i).1),
        Finset.prod_le_one₀ (fun i _ => (hT i).1) (fun i _ => (hT i).2)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem one_sub_prod_le_sum_sub {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, f i ∈ Set.Icc 0 1) :
    1 - ∏ i ∈ S, f i ≤ ∑ i ∈ S, (1 - f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hA := h a (Finset.mem_insert_self _ _)
    have hS (i : ι) (hi : i ∈ S) := h i (Finset.mem_insert_of_mem hi)
    let P := ∏ i ∈ S, f i
    have hp : P ≤ 1 := Finset.prod_le_one₀ (fun i hi => (hS i hi).1) (fun i hi => (hS i hi).2)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    change 1 - f a * P ≤ _
    calc
      _ = (1 - P) + (1 - f a) * P := by ring
      _ ≤ _ := by
        have h₁ := ih hS
        change 1 - P ≤ _ at h₁
        have h₂ := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hA.2)
        linarith only [h₁, h₂]

/-- Uniform strict order on a compact interval gives a strictly positive
linear lower bound on every coordinate gap. -/
theorem exists_uniform_heatGap {n : ℕ} (p : VectorUnitPath n)
    (hP : ∀ t, StrictMono (p t)) :
    ∃ g > 0, ∀ (t : UnitTime) (i j : Fin n), i ≤ j →
      g * ((j.val : ℝ) - i.val) ≤ p t j - p t i := by
  have hAll : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ (i j : Fin n) (t : UnitTime), i ≤ j →
      g * ((j.val : ℝ) - i.val) ≤ p t j - p t i := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases h : i < j
    · let H (t : UnitTime) := (p t j - p t i) / ((j.val : ℝ) - i.val)
      have hD : 0 < (j.val : ℝ) - i.val := sub_pos.mpr (by exact_mod_cast h)
      have hH : Continuous H := (((continuous_apply j).comp p.continuous).sub
        ((continuous_apply i).comp p.continuous)).div_const _
      obtain ⟨t₀, _, ht⟩ := isCompact_univ.exists_isMinOn (⟨unitTimeZero, mem_univ _⟩) hH.continuousOn
      have h₀ : 0 < H t₀ := div_pos (sub_pos.mpr (hP _ h)) hD
      have hE : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ H t₀ :=
        nhdsWithin_le_nhds (Iic_mem_nhds h₀)
      filter_upwards [hE] with g hg
      intro t _
      exact (le_div_iff₀ hD).mp (hg.trans ((isMinOn_iff.mp ht) t (mem_univ _)))
    · exact Eventually.of_forall fun g t hij => by
        have hEq : i = j := hij.antisymm (le_of_not_gt h)
        subst j
        simp
  have hPos : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
  obtain ⟨g, hg, h⟩ := (hPos.and hAll).exists
  exact ⟨g, hg, fun t i j => h i j t⟩

theorem tendsto_heatMeshWeight_one_of_strict {n : ℕ} (p : VectorUnitPath n)
    (hP : ∀ t, StrictMono (p t)) : Tendsto (fun m => heatMeshWeight m p) atTop (𝓝 1) := by
  obtain ⟨g, hg, hGap⟩ := exists_uniform_heatGap p hP
  let a := g ^ 2 / 2
  have ha : 0 < a := by unfold a; positivity
  have hE : Tendsto (fun m : ℕ => (m : ℝ) * ((n.factorial : ℝ) * Real.exp (-a * (m : ℝ))))
      atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).const_mul (n.factorial : ℝ)).comp
      tendsto_natCast_atTop_atTop
    have he : (fun m : ℕ => (m : ℝ) * ((n.factorial : ℝ) * Real.exp (-a * (m : ℝ)))) =
        (fun x : ℝ => (n.factorial : ℝ) * (x ^ (1 : ℝ) * Real.exp (-a * x))) ∘ fun m : ℕ => (m : ℝ) := by
      funext m
      simp only [Function.comp_apply, Real.rpow_one]
      ring
    rw [he]
    simpa only [mul_zero] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  let dt : ℝ := 1 / (m : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdt : 0 < dt := div_pos zero_lt_one hm'
  let F (i : Fin m) := orderedHeatRatio dt
    (p (heatMeshTime m i.castSucc)) (p (heatMeshTime m i.succ))
  have hF (i : Fin m) : F i ∈ Set.Icc 0 1 := orderedHeatRatio_mem_unit hdt (hP _) (hP _)
  have hB (i : Fin m) : 1 - F i ≤ (n.factorial : ℝ) * Real.exp (-a * (m : ℝ)) := by
    have h := abs_orderedHeatRatio_sub_one_le hdt hg.le
      (p (heatMeshTime m i.castSucc)) (p (heatMeshTime m i.succ)) (hGap _) (hGap _)
    change |F i - 1| ≤ (n.factorial : ℝ) * Real.exp (-a / dt) at h
    rw [abs_of_nonpos (sub_nonpos.mpr (hF i).2), show -a / dt = -a * (m : ℝ) by
      unfold dt; rw [div_div_eq_mul_div, div_one]] at h
    linarith only [h]
  have hP' : (∏ i, F i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hF i).1) (fun i _ => (hF i).2)
  rw [Real.dist_eq, heatMeshWeight, if_pos (fun j => hP _)]
  change |(∏ i, F i) - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hP'), neg_sub]
  refine (one_sub_prod_le_sum_sub Finset.univ F (fun i _ => hF i)).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (n.factorial : ℝ) * Real.exp (-a * (m : ℝ)) := Finset.sum_le_sum fun i _ => hB i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private def nearestHeatMeshIndex (m : ℕ) (t : UnitTime) : Fin (m + 1) :=
  ⟨⌊(m : ℝ) * (t : ℝ)⌋₊, Nat.lt_succ_of_le (by
    have h := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) t.property.1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg m) t.property.2)
    exact_mod_cast h)⟩

theorem tendsto_nearestHeatMeshTime (t : UnitTime) :
    Tendsto (fun m => heatMeshTime m (nearestHeatMeshIndex m t)) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let w := (m : ℝ) * (t : ℝ)
  have h₁ : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (mul_nonneg hm'.le t.property.1)
  have h₂ : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
  have hB : |(⌊w⌋₊ : ℝ) - w| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h₁, h₂]
  change dist ((⌊w⌋₊ : ℝ) / (m : ℝ)) (t : ℝ) ≤ (m : ℝ)⁻¹
  rw [Real.dist_eq, div_sub' hm'.ne', abs_div, abs_of_pos hm']
  exact (div_le_div_of_nonneg_right hB hm'.le).trans_eq (one_div _)

/-- Once two coordinates cross, the sampled ordering fails on every sufficiently fine mesh. -/
theorem eventually_heatMeshWeight_zero_of_crossing {n : ℕ} (p : VectorUnitPath n) {i j : Fin n}
    (hij : i < j) (t : UnitTime) (h : p t j < p t i) :
    ∀ᶠ m in atTop, heatMeshWeight m p = 0 := by
  let t' (m : ℕ) := heatMeshTime m (nearestHeatMeshIndex m t)
  have hT : Tendsto t' atTop (𝓝 t) := tendsto_nearestHeatMeshTime t
  have hC : Continuous (fun t : UnitTime => p t i - p t j) :=
    ((continuous_apply i).comp p.continuous).sub ((continuous_apply j).comp p.continuous)
  have he : ∀ᶠ m in atTop, 0 < p (t' m) i - p (t' m) j :=
    (hC.continuousAt.tendsto.comp hT) (Ioi_mem_nhds (sub_pos.mpr h))
  filter_upwards [he] with m hm
  unfold heatMeshWeight
  rw [if_neg]
  intro hh
  exact (sub_pos.mp hm).not_gt (hh (nearestHeatMeshIndex m t) hij)

end

end SixVertexJams.Dyson

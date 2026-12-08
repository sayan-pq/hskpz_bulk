import AggarwalHuang.LowerWallGapLimit
import AggarwalHuang.BridgeDyadicApproximation
import SixVertexJams.IndependentBridgeMesh

/-!
# Uniform-mesh formulation of the lower-wall gap comparison
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory Metric
open SixVertexJams.Brownian SixVertexJams.LineEnsemble SixVertexJams.Dyson
open scoped Topology ENNReal ProbabilityTheory

noncomputable section

/-- Full equal mesh, including the endpoints, with `T+1` vertices. -/
def uniformBlockObservation {m : ℕ} (T : ℕ) (Z : Block m) : Fin (T+1) → Fin (m+1) → ℝ :=
  fun r i => Z i (heatMeshTime T r)

/-- The finite order and optional floor constraints on an equal mesh. -/
def uniformBlockAllowed {m : ℕ} (T : ℕ) (f : Option UnitPath) : Set (Block m) :=
  {Z | ∀ r : Fin (T+1),
    (∀ i : Fin m, Z i.succ (heatMeshTime T r) ≤ Z i.castSucc (heatMeshTime T r)) ∧
    ∀ g ∈ f, g (heatMeshTime T r) ≤ Z (Fin.last m) (heatMeshTime T r)}

private theorem dyadic_eq_heatMeshTime (j : ℕ) (r : Fin (2^j+1)) :
    dyadicBridgeNode j r = heatMeshTime (2^j) r := by
  apply Subtype.ext
  change (r.val : ℝ) / (2 : ℝ)^j = (r.val : ℝ) / ((2^j : ℕ) : ℝ)
  norm_cast

private theorem dyadic_nodes_dense : Dense (⋃ j, range (dyadicBridgeNode j)) := by
  apply Metric.dense_iff.mpr
  intro x ε hε
  have hP : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn⟩ := (hP.eventually_gt_atTop ε⁻¹).exists
  let d := (2:ℝ)^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hεd : d⁻¹ < ε := by
    rw [← one_div]
    apply (one_div_lt hd hε).mpr
    simpa only [one_div] using hn

  let k := ⌊d*(x:ℝ)⌋₊
  have hK : k ≤ 2^n := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact (Nat.floor_le (mul_nonneg hd.le x.property.1)).trans
      (mul_le_of_le_one_right hd.le x.property.2)
  let r : Fin (2^n+1) := ⟨k,Nat.lt_succ_of_le hK⟩
  refine ⟨dyadicBridgeNode n r, ?_, mem_iUnion.mpr ⟨n,mem_range_self r⟩⟩
  have hdiv₁ : (k : ℝ)/d ≤ (x:ℝ) :=
    (div_le_iff₀ hd).mpr (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hd.le x.property.1))
  have hdiv₂ : (x:ℝ) < (k : ℝ)/d+d⁻¹ := by
    rw [← one_div, ← add_div]
    exact (lt_div_iff₀ hd).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one (d*(x:ℝ)))
  rw [Metric.mem_ball, dist_comm]
  change dist (x:ℝ) ((k : ℝ)/d) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hdiv₁)]
  linarith only [hdiv₂,hεd]

private theorem dyadic_nodes_subset_succ (n : ℕ) :
    range (dyadicBridgeNode n) ⊆ range (dyadicBridgeNode (n+1)) := by
  rintro _ ⟨r,rfl⟩
  have hr : r.val ≤ 2^n := Nat.le_of_lt_succ r.isLt
  let s : Fin (2^(n+1)+1) := ⟨2*r.val, by rw [pow_succ]; omega⟩
  refine ⟨s,Subtype.ext ?_⟩
  change ((2 * r.val : ℕ) : ℝ) / (2:ℝ)^(n+1) = (r.val : ℝ) / (2:ℝ)^n
  rw [pow_succ]
  push_cast
  have h : (2:ℝ)^n ≠ 0 := by positivity
  field_simp

private theorem mem_dyadic_range_succ {n : ℕ} {r : Fin (2^(n+1)+1)} :
    dyadicBridgeNode (n+1) r ∈ range (dyadicBridgeNode n) ∨
      ∃ k < 2^n, r.val = 2*k+1 := by
  let k := r.val/2
  have e := Nat.mod_add_div r.val 2
  have h := Nat.mod_lt r.val (by decide : 0 < 2)
  have hr : r.val < (2 : ℕ)^n*2+1 := lt_of_lt_of_le r.isLt (by rw [pow_succ])
  by_cases he : r.val % 2 = 0
  · have hk : k < 2^n+1 := by dsimp only [k]; omega
    left
    refine ⟨⟨k,hk⟩,Subtype.ext ?_⟩
    have hrk : r.val = 2*k := by dsimp only [k]; omega
    change (k : ℝ) / (2:ℝ)^n = (r.val : ℝ) / (2:ℝ)^(n+1)
    rw [hrk,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    have h : (2:ℝ)^n ≠ 0 := by positivity
    field_simp
  · exact Or.inr ⟨k,by dsimp only [k]; omega,by dsimp only [k]; omega⟩

theorem tendsto_nat_two_pow : Tendsto (fun j : ℕ => 2^j) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro r
  exact (eventually_ge_atTop r).mono fun n hn => hn.trans (Nat.lt_pow_self (by decide : 1 < 2)).le

private def dyadicFirstLevel (r : ℕ) : ℕ :=
  Nat.find ((tendsto_nat_two_pow.eventually_ge_atTop r).exists)

private theorem dyadicFirstLevel_spec (r : ℕ) : r ≤ 2^dyadicFirstLevel r :=
  Nat.find_spec ((tendsto_nat_two_pow.eventually_ge_atTop r).exists)

private theorem dyadicFirstLevel_le {r n : ℕ} (h : r ≤ 2^n) : dyadicFirstLevel r ≤ n :=
  Nat.find_min' _ h

private theorem dyadicFirstLevel_eq_succ {r n : ℕ} (h₁ : 2^n < r) (h₂ : r ≤ 2^(n+1)) :
    dyadicFirstLevel r = n+1 := by
  apply le_antisymm (dyadicFirstLevel_le h₂)
  by_contra! h
  exact h₁.not_ge ((dyadicFirstLevel_spec r).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

def dyadicEnumeratedTime (r : ℕ) : UnitTime :=
  match h : dyadicFirstLevel r with
  | 0 => dyadicBridgeNode 0 ⟨r, by simpa [h] using Nat.lt_succ_of_le (dyadicFirstLevel_spec r)⟩
  | n+1 =>
    dyadicBridgeNode (n+1) ⟨2*(r-2^n)-1, by
      have hr := dyadicFirstLevel_spec r
      rw [h,pow_succ] at hr
      rw [pow_succ]
      omega⟩

private theorem dyadicEnumeratedTime_zero {r : ℕ} (h : r ≤ 1) :
    dyadicEnumeratedTime r = dyadicBridgeNode 0 ⟨r,by omega⟩ := by
  have h' : dyadicFirstLevel r = 0 :=
    Nat.eq_zero_of_le_zero (dyadicFirstLevel_le (n := 0) (by simpa using h))
  unfold dyadicEnumeratedTime
  split
  · rfl
  · omega

private theorem dyadicEnumeratedTime_succ {n r : ℕ} (h₁ : 2^n < r) (h₂ : r ≤ 2^(n+1)) :
    dyadicEnumeratedTime r = dyadicBridgeNode (n+1) ⟨2*(r-2^n)-1, by
      rw [pow_succ] at h₂ ⊢
      omega⟩ := by
  have h' := dyadicFirstLevel_eq_succ h₁ h₂
  unfold dyadicEnumeratedTime
  split
  · omega
  · rename_i k hk
    have he : k = n := by omega
    subst k
    rfl

private theorem range_dyadicEnumeratedTime_prefix (n : ℕ) :
    dyadicEnumeratedTime '' {r | r ≤ 2^n} = range (dyadicBridgeNode n) := by
  induction n with
  | zero =>
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      have hr' : r ≤ 1 := by simpa using hr
      rw [dyadicEnumeratedTime_zero hr']
      exact mem_range_self _
    · rintro ⟨r,rfl⟩
      have hr : r.val ≤ 1 := Nat.le_of_lt_succ r.isLt
      exact ⟨r.val,hr,dyadicEnumeratedTime_zero hr⟩
  | succ n ih =>
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      change r ≤ 2^(n+1) at hr
      by_cases h : r ≤ 2^n
      · apply dyadic_nodes_subset_succ n
        rw [← ih]
        exact mem_image_of_mem _ h
      · rw [dyadicEnumeratedTime_succ (lt_of_not_ge h) hr]
        exact mem_range_self _
    · rintro ⟨r,rfl⟩
      rcases mem_dyadic_range_succ (r := r) with h | ⟨k,hk,hr⟩
      · rw [← ih] at h
        obtain ⟨j,hj,h⟩ := h
        exact ⟨j, (show j ≤ 2^n from hj).trans (Nat.pow_le_pow_right (by decide) n.le_succ),h⟩
      · let j := 2^n + k + 1
        have hj₁ : 2^n < j := by dsimp [j]; omega
        have hj₂ : j ≤ 2^(n+1) := by dsimp [j]; rw [pow_succ]; omega
        refine ⟨j,hj₂,?_⟩
        rw [dyadicEnumeratedTime_succ hj₁ hj₂]
        apply congrArg (dyadicBridgeNode (n+1))
        apply Fin.ext
        dsimp only [j] at *
        omega

theorem denseRange_dyadicEnumeratedTime : DenseRange dyadicEnumeratedTime := by
  apply dyadic_nodes_dense.mono
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  rw [← range_dyadicEnumeratedTime_prefix] at hn
  exact image_subset_range _ _ hn

-- We use an existential reindexing, so no formula for the index permutation is needed.
theorem exists_uniformMeshTime_reindex (j : ℕ) :
    ∃ F : Fin (2^j+1) → Fin (2^j+1), Function.Surjective F ∧
      ∀ r, dyadicEnumeratedTime r.val = heatMeshTime (2^j) (F r) := by
  have h (r : Fin (2^j+1)) : ∃ s : Fin (2^j+1),
      dyadicEnumeratedTime r.val = heatMeshTime (2^j) s := by
    have hr : dyadicEnumeratedTime r.val ∈ dyadicEnumeratedTime '' {k | k ≤ 2^j} :=
      mem_image_of_mem dyadicEnumeratedTime (Nat.le_of_lt_succ r.isLt)
    rw [range_dyadicEnumeratedTime_prefix] at hr
    obtain ⟨s, hs⟩ := hr
    exact ⟨s,hs.symm.trans (dyadic_eq_heatMeshTime _ _)⟩
  choose F hF using h
  refine ⟨F,?_,hF⟩
  intro s
  have hs : dyadicBridgeNode j s ∈ dyadicEnumeratedTime '' {r | r ≤ 2^j} :=
    (range_dyadicEnumeratedTime_prefix j).symm ▸ mem_range_self s
  obtain ⟨k,hk,hs⟩ := hs
  let r : Fin (2^j+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have hr : dyadicEnumeratedTime r.val = heatMeshTime (2^j) s :=
    hs.trans (dyadic_eq_heatMeshTime j s)
  refine ⟨r,Fin.ext ?_⟩
  have he := congrArg Subtype.val ((hF r).symm.trans hr)
  change ((F r).val : ℝ) / ((2^j : ℕ) : ℝ) = (s.val : ℝ) / ((2^j : ℕ) : ℝ) at he
  have hd : ((2^j : ℕ) : ℝ) ≠ 0 := by positivity
  exact_mod_cast (div_left_inj' hd).mp he

/-- Finite Gaussian comparisons only need to be proved on equal meshes.
The nested dyadic meshes give the exact all-time lower-wall coupling. -/
theorem hasLowerWallGapCoupling_of_uniformMesh
    (hFinite : ∀ (m : ℕ) (a b : ℝ), a < b → ∀ L : Ensemble, StrictlyOrdered L →
      0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z} →
      ∀ j : ℕ,
      let T := 2^j
      let μ := blockBridgeMeasure 1 a b 0 m L
      let f := (L (m+1)).comp (physicalTime a b)
      let V := Fin (T+1) → Fin (m+1) → ℝ
      ∃ ξ : ProbabilityMeasure (V × V),
        ξ.toMeasure.fst = (μ[|uniformBlockAllowed T (some f)]).map (uniformBlockObservation T) ∧
        ξ.toMeasure.snd = (μ[|uniformBlockAllowed T none]).map (uniformBlockObservation T) ∧
        ∀ᵐ p ∂ξ.toMeasure, finiteBlockGapOrder p.1 p.2) :
    HasLowerWallGapCoupling := by
  intro m a b hab L hO hPos
  let size (j : ℕ) : ℕ := 2^j
  have hMono : Monotone size := fun i j h => Nat.pow_le_pow_right (by decide) h
  apply exists_lowerWallGapCoupling_of_finiteObservation hab hO hPos dyadicEnumeratedTime
    denseRange_dyadicEnumeratedTime size hMono tendsto_nat_two_pow
  intro j
  obtain ⟨F,hSurj,hF⟩ := exists_uniformMeshTime_reindex j
  obtain ⟨ξ,hL,hR,hG⟩ := hFinite m a b hab L hO hPos j
  let V := Fin (2^j+1) → Fin (m+1) → ℝ
  let G (x : V) : V := x ∘ F
  have hGm : Measurable G := Measurable.of_eval fun i => measurable_pi_apply (F i)
  have hObs :
      G ∘ uniformBlockObservation (m := m) (2^j) =
        blockMeshObservation (m := m) dyadicEnumeratedTime (size j) := by
    funext x r i
    exact congrArg (fun t => x i t) (hF r).symm
  have hAllowed (floor : Option UnitPath) :
      uniformBlockAllowed (m := m) (2^j) floor =
        blockMeshAllowed (m := m) dyadicEnumeratedTime (size j) floor := by
    ext Z
    constructor
    · intro h r hr
      simpa only [hF ⟨r, Nat.lt_succ_of_le hr⟩] using h (F ⟨r,Nat.lt_succ_of_le hr⟩)
    · intro h r
      obtain ⟨q,rfl⟩ := hSurj r
      have hq : q.val ≤ size j := Nat.le_of_lt_succ q.isLt
      simpa only [hF q] using h q.val hq
  let S := Prod.map G G
  have hS : Measurable S := hGm.prodMap hGm
  have hm : Measurable (uniformBlockObservation (m := m) (2^j)) :=
    Measurable.of_eval fun r => Measurable.of_eval fun i =>
      (continuous_eval_const (heatMeshTime (2^j) r)).measurable.comp (measurable_pi_apply i)
  refine ⟨ξ.map S, ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,Measure.fst,Measure.map_map measurable_fst hS]
    change ξ.toMeasure.map (G ∘ Prod.fst) = _
    rw [← Measure.map_map hGm measurable_fst,← Measure.fst,hL,
      Measure.map_map hGm hm,hObs,hAllowed]
  · rw [ProbabilityMeasure.toMeasure_map,Measure.snd,Measure.map_map measurable_snd hS]
    change ξ.toMeasure.map (G ∘ Prod.snd) = _
    rw [← Measure.map_map hGm measurable_snd,← Measure.snd,hR,
      Measure.map_map hGm hm,hObs,hAllowed]
  · rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hS.aemeasurable (isClosed_finiteBlockGapOrder (m := m) (j := size j)).measurableSet).mpr
    filter_upwards [hG] with z hz r i
    exact hz (F r) i


end
end AggarwalHuang

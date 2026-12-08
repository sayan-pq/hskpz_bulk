import SixVertexJams.FreeRowBridgeLimit
import SixVertexJams.FreeBridgeEndpointPerturbation
import SixVertexJams.OrderedBridgeSandwich

/-!
# Comparison of free Brownian bridge laws

Common lattice approximations and closedness of ordered couplings transfer
the row-bridge monotonicity to strictly separated Brownian endpoints.
-/

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Probe Brownian RowBridge
open scoped Topology BigOperators

noncomputable section

private theorem exists_integer_capacity {m : ℕ} (a : Fin 4 → Fin (m + 1) → ℤ) :
    ∃ o : ℤ, ∃ B : ℕ, ∀ k j, o ≤ a k j ∧ a k j < o + B := by
  let C : ℕ := 1 + ∑ k : Fin 4, ∑ j : Fin (m + 1), (a k j).natAbs
  refine ⟨-(C : ℤ), 2 * C + 1, fun k j => ?_⟩
  have h₁ := Finset.single_le_sum (f := fun j => (a k j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  have h₂ := Finset.single_le_sum (f := fun k => ∑ j, (a k j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hC : (a k j).natAbs ≤ C := by dsimp only [C]; omega
  have hC' : (|(a k j)| : ℤ) ≤ C := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hC
  have h := abs_le.mp hC'
  push_cast
  omega

private def siteOfColumn {B : ℕ} (o x : ℤ) (h₀ : o ≤ x) (hB : x < o + B) : Fin B :=
  ⟨(x - o).toNat, by
    have h : ((x - o).toNat : ℤ) = x - o := Int.toNat_of_nonneg (sub_nonneg.mpr h₀)
    exact_mod_cast show ((x - o).toNat : ℤ) < B by omega⟩

private theorem column_siteOfColumn {B : ℕ} (o x : ℤ) (h₀ : o ≤ x) (hB : x < o + B) :
    column o (siteOfColumn o x h₀ hB) = x := by
  unfold column siteOfColumn
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h₀)]
  omega

private theorem column_le_column_iff {B : ℕ} (o : ℤ) (x y : Fin B) :
    column o x ≤ column o y ↔ x ≤ y := by
  unfold column
  rw [add_le_add_iff_left]
  exact_mod_cast Iff.rfl

private theorem column_lt_column_iff {B : ℕ} (o : ℤ) (x y : Fin B) :
    column o x < column o y ↔ x < y := by
  simp only [lt_iff_not_ge, column_le_column_iff]

private theorem tendsto_floor_rescale {R B : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hPos : ∀ i, 0 < R i) (x : ℝ) :
    Tendsto (fun i => ((⌊R i * x + B i⌋ : ℤ) - B i) / R i) atTop (𝓝 x) := by
  have hInv : Tendsto (fun i => (R i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hL := tendsto_const_nhds (x := x) |>.sub hInv
  rw [sub_zero] at hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds ?_ ?_
  · intro i
    apply (le_div_iff₀ (hPos i)).mpr
    have h := Int.lt_floor_add_one (R i * x + B i)
    have hr : (R i)⁻¹ * R i = 1 := inv_mul_cancel₀ (hPos i).ne'
    rw [sub_mul, hr]
    linarith only [h]
  · intro i
    apply (div_le_iff₀ (hPos i)).mpr
    have h := Int.floor_le (R i * x + B i)
    linarith only [h]

private theorem eventually_round_strictAnti {m : ℕ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (x : Fin (m + 1) → ℝ) (hx : StrictAnti x) (B : ℕ → ℝ) :
    ∀ᶠ i in atTop, StrictAnti (fun j => (⌊R i * x j + B i⌋ : ℤ)) := by
  have h : ∀ᶠ i in atTop, ∀ j : Fin m, 1 < R i * (x j.castSucc - x j.succ) := by
    apply eventually_all.mpr
    intro j
    exact (hR.atTop_mul_const (sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := j))))).eventually_gt_atTop 1
  filter_upwards [h] with i hi
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro j
  have h₁ := Int.floor_le (R i * x j.succ + B i)
  have h₂ := Int.lt_floor_add_one (R i * x j.castSucc + B i)
  have h₃ := hi j
  rw [mul_sub] at h₃
  exact_mod_cast (show (⌊R i * x j.succ + B i⌋ : ℝ) <
    (⌊R i * x j.castSucc + B i⌋ : ℝ) by linarith only [h₁, h₂, h₃])

set_option maxHeartbeats 3500000 in
/-- With strict endpoints in each bridge, raising the two endpoint
vectors gives a coupling whose paths are ordered at every time. -/
theorem freeBrownianBlockLaw_exists_orderedCoupling {m : ℕ}
    (W : Weights) (hW : W.admissible) {x y x' y' : Fin (m + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hs : x ≤ x') (hf : y ≤ y') :
    ∃ ρ : ProbabilityMeasure (Block m × Block m),
      ρ.map Prod.fst = freeBrownianBlockLaw x y hx hy ∧
      ρ.map Prod.snd = freeBrownianBlockLaw x' y' hx' hy' ∧
      (∀ᵐ z ∂(ρ : Measure (Block m × Block m)), ∀ i t, z.1 i t ≤ z.2 i t) := by
  let n (i : ℕ) := i + (m + 1)
  let v := stepMean W 1
  let c := Real.sqrt (rowVariance ((W.c / W.b) ^ 2) 1)
  let R (i : ℕ) := probeBlockScale W 1 (n i)
  let b (i : ℕ) := v * n i
  have hn (i : ℕ) : 0 < n i := by dsimp [n]; omega
  have hnT : Tendsto n atTop atTop := tendsto_add_atTop_nat (m + 1)
  have hc : 0 < c := Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) zero_lt_one)
  have hV : 0 < v := by
    dsimp [v]
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos W.c_pos W.b_pos) _) zero_lt_one
  have hR (i : ℕ) : 0 < R i := mul_pos hc (Real.sqrt_pos.mpr (by exact_mod_cast hn i))
  have hSqrt : Tendsto (fun i => Real.sqrt (n i : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro q
    have hN : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hnT
    filter_upwards [hN.eventually_ge_atTop (max q 0 ^ 2)] with i hi
    exact (le_max_left _ _).trans ((Real.le_sqrt (le_max_right _ _) (Nat.cast_nonneg _)).mpr hi)
  have hRT : Tendsto R atTop atTop := hSqrt.const_mul_atTop hc
  have hRatio : Tendsto (fun i => b i / R i) atTop atTop := by
    have h := hSqrt.const_mul_atTop (div_pos hV hc)
    apply h.congr
    intro i
    have hS := Real.sqrt_pos.mpr (show 0 < (n i : ℝ) by exact_mod_cast hn i)
    change v / c * Real.sqrt (n i : ℝ) = (v * n i) / (c * Real.sqrt (n i : ℝ))
    field_simp [hc.ne', hS.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  let s₀ (i : ℕ) (j : Fin (m + 1)) : ℤ := ⌊R i * x j + (0 : ℝ)⌋
  let s₁ (i : ℕ) (j : Fin (m + 1)) : ℤ := ⌊R i * x' j + (0 : ℝ)⌋
  let f₀ (i : ℕ) (j : Fin (m + 1)) : ℤ := ⌊R i * y j + b i⌋
  let f₁ (i : ℕ) (j : Fin (m + 1)) : ℤ := ⌊R i * y' j + b i⌋
  have hEnd (X Y : Fin (m + 1) → ℝ) :
      ∀ᶠ i in atTop, ∀ j : Fin (m + 1), (⌊R i * X j + (0 : ℝ)⌋ : ℤ) ≤ ⌊R i * Y j + b i⌋ := by
    apply eventually_all.mpr
    intro j
    filter_upwards [hRatio.eventually_ge_atTop (X j - Y j)] with i hi
    have hh := (le_div_iff₀ (hR i)).mp hi
    exact Int.floor_mono (by linarith only [hh, mul_sub (R i) (X j) (Y j)] :
      R i * X j + 0 ≤ R i * Y j + b i)
  have hAll : ∀ᶠ i in atTop, (StrictAnti (s₀ i) ∧ StrictAnti (s₁ i)) ∧
      (StrictAnti (f₀ i) ∧ StrictAnti (f₁ i)) ∧
      (∀ j, s₀ i j ≤ f₀ i j) ∧ (∀ j, s₁ i j ≤ f₁ i j) :=
    ((eventually_round_strictAnti hRT x hx _).and (eventually_round_strictAnti hRT x' hx' _)).and
    (((eventually_round_strictAnti hRT y hy b).and (eventually_round_strictAnti hRT y' hy' b)).and
      ((hEnd x y).and (hEnd x' y')))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hAll
  let I (i : ℕ) := i + i₀
  have hI : Tendsto I atTop atTop := tendsto_add_atTop_nat i₀
  let a (i : ℕ) : Fin 4 → Fin (m + 1) → ℤ :=
    ![s₀ (I i), s₁ (I i), f₀ (I i), f₁ (I i)]
  have hCap (i : ℕ) := exists_integer_capacity (a i)
  choose o B hB using hCap
  let p (i : ℕ) (k : Fin 4) (j : Fin (m + 1)) : Fin (B i) :=
    siteOfColumn (o i) (a i k j) (hB i k j).1 (hB i k j).2
  have hp (i : ℕ) (k : Fin 4) (j : Fin (m + 1)) :
      column (o i) (p i k j) = a i k j := column_siteOfColumn _ _ _ _
  let D (i : ℕ) (k : Fin 2) : Data m (n (I i)) (B i) :=
    ⟨p i ⟨k.val, by omega⟩, p i ⟨k.val + 2, by omega⟩,
      Wall.absent (n (I i)), Wall.absent (n (I i))⟩
  have hStart₀ (i : ℕ) (j : Fin (m + 1)) : column (o i) ((D i 0).start j) = s₀ (I i) j := hp i 0 j
  have hStart₁ (i : ℕ) (j : Fin (m + 1)) : column (o i) ((D i 1).start j) = s₁ (I i) j := hp i 1 j
  have hFinish₀ (i : ℕ) (j : Fin (m + 1)) : column (o i) ((D i 0).finish j) = f₀ (I i) j := hp i 2 j
  have hFinish₁ (i : ℕ) (j : Fin (m + 1)) : column (o i) ((D i 1).finish j) = f₁ (I i) j := hp i 3 j
  have hSupport (i : ℕ) := hi₀ (I i) (by dsimp [I]; omega)
  have hE (i : ℕ) (k : Fin 2) (j : Fin (m + 1)) : (D i k).start j ≤ (D i k).finish j := by
    apply (column_le_column_iff (o i) _ _).mp
    fin_cases k
    · change column (o i) ((D i 0).start j) ≤ column (o i) ((D i 0).finish j)
      simpa only [hStart₀, hFinish₀] using (hSupport i).2.2.1 j
    · change column (o i) ((D i 1).start j) ≤ column (o i) ((D i 1).finish j)
      simpa only [hStart₁, hFinish₁] using (hSupport i).2.2.2 j
  have hD (i : ℕ) (k : Fin 2) : 0 < partition W (o i) (D i k) := by
    apply partition_free_pos_of_endpoints W (o i) (by dsimp [n]; omega) _ _ (hE i k) rfl rfl
    · intro j j' hj
      apply (column_lt_column_iff (o i) _ _).mp
      fin_cases k
      · change column (o i) ((D i 0).start j') < column (o i) ((D i 0).start j)
        simpa only [hStart₀] using (hSupport i).1.1 hj
      · change column (o i) ((D i 1).start j') < column (o i) ((D i 1).start j)
        simpa only [hStart₁] using (hSupport i).1.2 hj
    · intro j j' hj
      apply (column_lt_column_iff (o i) _ _).mp
      fin_cases k
      · change column (o i) ((D i 0).finish j') < column (o i) ((D i 0).finish j)
        simpa only [hFinish₀] using (hSupport i).2.1.1 hj
      · change column (o i) ((D i 1).finish j') < column (o i) ((D i 1).finish j)
        simpa only [hFinish₁] using (hSupport i).2.1.2 hj
  have hOrdered (i : ℕ) : (D i 0).Ordered (D i 1) := by
    refine ⟨?_, ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · intro j
      apply (column_le_column_iff (o i) _ _).mp
      rw [hStart₀, hStart₁]
      exact Int.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left (hs j) (hR _).le) _)
    · intro j
      apply (column_le_column_iff (o i) _ _).mp
      rw [hFinish₀, hFinish₁]
      exact Int.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left (hf j) (hR _).le) _)
  let L (i : ℕ) (k : Fin 2) := rescaledBridgeLaw W (o i) (D i k) (hD i k) 0 v (R (I i))
  have hConv (k : Fin 2) (X Y : Fin (m + 1) → ℝ) (hX : StrictAnti X) (hY : StrictAnti Y)
      (h₀ : ∀ i j, column (o i) ((D i k).start j) = ⌊R (I i) * X j + (0 : ℝ)⌋)
      (h₁ : ∀ i j, column (o i) ((D i k).finish j) = ⌊R (I i) * Y j + b (I i)⌋) :
      Tendsto (fun i => L i k) atTop (𝓝 (freeBrownianBlockLaw X Y hX hY)) := by
    have hRD : Tendsto (fun i => v / R (I i)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp (hRT.comp hI)).const_mul v
    apply tendsto_rescaledFreeBridgeLaw W hW isCompact_singleton
      (show ({1} : Set ℝ) ⊆ Ioi 0 by simp) (n ∘ I) B (fun i => D i k) o
      (fun _ => 0) (fun _ => 1) (R ∘ I) (fun i => hn _) (hnT.comp hI)
      (fun i => hE i k) (fun i => hD i k) (fun _ => zero_lt_one)
      (Eventually.of_forall fun _ => rfl) (fun _ => hR _) hX hY
      _ _ _ hRD (fun _ => rfl) (fun _ => rfl)
    · intro j
      simp only [h₀, Function.comp_apply]
      exact (tendsto_floor_rescale (B := fun _ => 0) hRT hR (X j)).comp hI
    · intro j
      simp only [h₁, Function.comp_apply, sub_zero]
      exact (tendsto_floor_rescale (B := b) hRT hR (Y j)).comp hI
    · change Tendsto (fun i => R (I i) / R (I i)) atTop (𝓝 1)
      exact tendsto_const_nhds.congr (fun i => (div_self (hR (I i)).ne').symm)
  have hSelf (i : ℕ) : (D i 1).Ordered (D i 1) :=
    ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ w h => ⟨w, h, le_rfl⟩,
      fun _ w h => ⟨w, h, le_rfl⟩, fun _ w h => ⟨w, h, le_rfl⟩, fun _ w h => ⟨w, h, le_rfl⟩⟩
  have hCoupling (i : ℕ) := exists_rescaledBridge_orderedCoupling (hn (I i)) W hW (o i)
    (hOrdered i) (hSelf i) (hD i 0) (hD i 1) (hD i 1) 0 v (hR (I i))
  choose η hη using hCoupling
  let pr : Block m × Block m × Block m → Block m × Block m := fun z => (z.1, z.2.1)
  have hpr : Continuous pr := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  let κ (i : ℕ) := (η i).map pr
  have hκ₀ (i : ℕ) : (κ i).map Prod.fst = L i 0 := by
    have h : (κ i).map Prod.fst =
        (η i).map Prod.fst :=
      Subtype.ext (Measure.map_map measurable_fst hpr.measurable)
    exact h.trans (hη i).2.1
  have hκ₁ (i : ℕ) : (κ i).map Prod.snd = L i 1 := by
    have h : (κ i).map Prod.snd =
        (η i).map (Prod.fst ∘ Prod.snd) :=
      Subtype.ext (Measure.map_map measurable_snd hpr.measurable)
    exact h.trans (hη i).2.2.1
  apply exists_orderedBridgeCoupling_of_weak κ
  · apply Eventually.of_forall
    intro i
    have hm : MeasurableSet {z : Block m × Block m | ∀ j t, z.1 j t ≤ z.2 j t} := by
      apply IsClosed.measurableSet
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
    exact (ae_map_iff hpr.measurable.aemeasurable hm).mpr ((hη i).1.mono fun _ h => h.1)
  · simpa only [hκ₀] using hConv 0 x y hx hy hStart₀ hFinish₀
  · simpa only [hκ₁] using hConv 1 x' y' hx' hy' hStart₁ hFinish₁

end

end SixVertexJams.LineEnsemble

module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiberCells
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.OrderClosed

/-! # The continuum limit of the normalized rank-three lattice fiber -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The continuum hidden fiber below a fixed descending upper row. -/
@[expose] def rankThreeHiddenFiber (a b c : ℝ) : Set RankThreeHidden :=
  {z | c ≤ z.2.1 ∧ z.2.1 ≤ b ∧ b ≤ z.1 ∧ z.1 ≤ a ∧ z.2.1 ≤ z.2.2 ∧ z.2.2 ≤ z.1}

theorem measurableSet_rankThreeHiddenFiber (a b c : ℝ) :
    MeasurableSet (rankThreeHiddenFiber a b c) := by
  exact (measurableSet_le measurable_const measurable_snd.fst).inter
    ((measurableSet_le measurable_snd.fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          ((measurableSet_le measurable_snd.fst measurable_snd.snd).inter
            (measurableSet_le measurable_snd.snd measurable_fst)))))

theorem rankThreeFloorArray_mem_fiber_iff_affineHidden {h : ℝ} (hh : 0 < h)
    (s : ℝ) (a b c : ℤ) (z : RankThreeHidden) :
    rankThreeFloorArray h s a b c z ∈ RankThreeIntegralArray.fiber a b c ↔
      rankThreeAffineHidden h s (rankThreeFloorArray h s a b c z) ∈
        rankThreeHiddenFiber (rankThreeAffineCoordinate h s a) (rankThreeAffineCoordinate h s b)
          (rankThreeAffineCoordinate h s c) := by
  have hOrder (p q : ℤ) : rankThreeAffineCoordinate h s p ≤ rankThreeAffineCoordinate h s q ↔ p ≤ q := by
    unfold rankThreeAffineCoordinate
    rw [add_le_add_iff_left,mul_le_mul_iff_right₀ hh,Int.cast_le]
  let q := rankThreeFloorArray h s a b c z
  rw [RankThreeIntegralArray.mem_fiber_iff]
  change q.Interlaces ∧ q.x₀=a ∧ q.x₁=b ∧ q.x₂=c ↔ _
  have h₀ : q.x₀=a := rfl
  have h₁ : q.x₁=b := rfl
  have h₂ : q.x₂=c := rfl
  simp only [h₀,h₁,h₂,and_true,RankThreeIntegralArray.Interlaces]
  change (_ ≤ q.v ∧ q.v ≤ b ∧ b ≤ q.u ∧ q.u ≤ a ∧ q.v ≤ q.w ∧ q.w ≤ q.u) ↔
    (rankThreeAffineCoordinate h s c ≤ rankThreeAffineCoordinate h s q.v ∧
      rankThreeAffineCoordinate h s q.v ≤ rankThreeAffineCoordinate h s b ∧
      rankThreeAffineCoordinate h s b ≤ rankThreeAffineCoordinate h s q.u ∧
      rankThreeAffineCoordinate h s q.u ≤ rankThreeAffineCoordinate h s a ∧
      rankThreeAffineCoordinate h s q.v ≤ rankThreeAffineCoordinate h s q.w ∧
      rankThreeAffineCoordinate h s q.w ≤ rankThreeAffineCoordinate h s q.u)
  simp only [hOrder]

private theorem ae_rankThreeHidden_off_faces (a b c : ℝ) :
    ∀ᵐ z : RankThreeHidden ∂volume, z.2.1 ≠ c ∧ z.2.1 ≠ b ∧
      z.1 ≠ b ∧ z.1 ≠ a ∧ z.2.2 ≠ z.2.1 ∧ z.2.2 ≠ z.1 := by
  have hn (x : ℝ) : ∀ᵐ z : ℝ ∂volume, z ≠ x := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := volume) x)
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hn b,hn a] with u huB huA
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hn c,hn b] with v hvC hvB
      filter_upwards [hn v,hn u] with w hwV hwU
      exact ⟨hvC,hvB,huB,huA,hwV,hwU⟩
    · exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
          ((measurableSet_eq_fun measurable_const measurable_const).compl.inter
            ((measurableSet_eq_fun measurable_const measurable_const).compl.inter
              ((measurableSet_eq_fun measurable_snd measurable_fst).compl.inter
                (measurableSet_eq_fun measurable_snd measurable_const).compl))))
  · exact (measurableSet_eq_fun measurable_snd.fst measurable_const).compl.inter
      ((measurableSet_eq_fun measurable_snd.fst measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
          ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
            ((measurableSet_eq_fun measurable_snd.snd measurable_snd.fst).compl.inter
              (measurableSet_eq_fun measurable_snd.snd measurable_fst).compl))))

private theorem eventually_le_iff_of_tendsto_of_ne {X Y : ℕ → ℝ} {x y : ℝ}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) (hxy : x ≠ y) :
    ∀ᶠ n in atTop, X n ≤ Y n ↔ x ≤ y := by
  rcases lt_or_gt_of_ne hxy with h | h
  · filter_upwards [hX.eventually_lt hY h] with n hn
    exact ⟨fun _ ↦ h.le,fun _ ↦ hn.le⟩
  · filter_upwards [hY.eventually_lt hX h] with n hn
    exact ⟨fun h' ↦ (hn.not_ge h').elim,fun h' ↦ (h.not_ge h').elim⟩

private theorem tendsto_rankThreeAffineHidden_floorArray {h s : ℕ → ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (a b c : ℕ → ℤ) (z : RankThreeHidden) :
    Tendsto (fun n ↦ rankThreeAffineHidden (h n) (s n) (rankThreeFloorArray (h n) (s n) (a n) (b n) (c n) z))
      atTop (𝓝 z) := by
  let F (n : ℕ) := rankThreeAffineHidden (h n) (s n) (rankThreeFloorArray (h n) (s n) (a n) (b n) (c n) z)
  have hSq (u : ℕ → ℝ) (v : ℝ) (hu : ∀ n, u n ≤ v ∧ v < u n+h n) :
      Tendsto u atTop (𝓝 v) := by
    have he : Tendsto (fun n ↦ v-h n) atTop (𝓝 v) := by
      simpa only [sub_zero] using hzero.const_sub v
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
      (fun n ↦ by have hh := (hu n).2; linarith) (fun n ↦ (hu n).1)
  have hU : Tendsto (fun n ↦ (F n).1) atTop (𝓝 z.1) :=
    hSq _ _ fun n ↦ (rankThreeAffineHidden_floorArray_bounds (hpos n) (s n) (a n) (b n) (c n) z).1
  have hV : Tendsto (fun n ↦ (F n).2.1) atTop (𝓝 z.2.1) :=
    hSq _ _ fun n ↦ (rankThreeAffineHidden_floorArray_bounds (hpos n) (s n) (a n) (b n) (c n) z).2.1
  have hW : Tendsto (fun n ↦ (F n).2.2) atTop (𝓝 z.2.2) :=
    hSq _ _ fun n ↦ (rankThreeAffineHidden_floorArray_bounds (hpos n) (s n) (a n) (b n) (c n) z).2.2
  exact hU.prodMk_nhds (hV.prodMk_nhds hW)

/-- Under arbitrary common affine scalings whose upper coordinates
converge, the rank-three lattice cell sums converge to the continuum
Lebesgue integral against every bounded continuous hidden test. -/
theorem tendsto_rankThreeFiber_sum_mul_mesh_cube
    {h s : ℕ → ℝ} {a b c : ℕ → ℤ} {A B C : ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (a n)) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (b n)) atTop (𝓝 B))
    (hC : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (c n)) atTop (𝓝 C))
    {f : RankThreeHidden → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hfBound : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun n ↦ (h n)^3 * ∑ q ∈ RankThreeIntegralArray.fiber (a n) (b n) (c n),
      f (rankThreeAffineHidden (h n) (s n) q)) atTop
      (𝓝 (∫ z in rankThreeHiddenFiber A B C, f z)) := by
  let F (n : ℕ) := rankThreeFiberCellTest (h n) (s n) (a n) (b n) (c n) f
  let S := rankThreeHiddenFiber A B C
  let Q (n : ℕ) (z : RankThreeHidden) := rankThreeAffineHidden (h n) (s n)
    (rankThreeFloorArray (h n) (s n) (a n) (b n) (c n) z)
  let K := |A|+|C|+2
  let I := Icc (-K-1) (K+1)
  let D : Set RankThreeHidden := I ×ˢ (I ×ˢ I)
  let g := D.indicator (fun _ : RankThreeHidden ↦ M)
  have hD : MeasurableSet D := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hg : Integrable g := (integrable_indicator_iff hD).mpr (integrableOn_const (by
    unfold D
    rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]
    simp only [I,Real.volume_Icc]
    finiteness))
  have hAF : ∀ᶠ n in atTop, ∀ᵐ z ∂volume, ‖F n z‖ ≤ g z := by
    have hAK : |A| < K := by unfold K; linarith [abs_nonneg C]
    have hCK : |C| < K := by unfold K; linarith [abs_nonneg A]
    filter_upwards [hA.abs.eventually_le_const hAK,hC.abs.eventually_le_const hCK,
      hzero.eventually_le_const (by norm_num : (0:ℝ)<1)] with n ha hc hh
    apply ae_of_all
    intro z
    let q := rankThreeFloorArray (h n) (s n) (a n) (b n) (c n) z
    have hg₀ : 0 ≤ g z := Set.indicator_nonneg (fun _ _ ↦ hM) _
    by_cases hq : q ∈ RankThreeIntegralArray.fiber (a n) (b n) (c n)
    · have hQ := (rankThreeFloorArray_mem_fiber_iff_affineHidden (hpos n) (s n) (a n) (b n) (c n) z).mp hq
      change rankThreeAffineCoordinate (h n) (s n) (c n) ≤ (Q n z).2.1 ∧ _ at hQ
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hQ
      have hu := (rankThreeAffineHidden_floorArray_bounds (hpos n) (s n) (a n) (b n) (c n) z)
      change ((Q n z).1 ≤ z.1 ∧ z.1 < (Q n z).1+h n) ∧
        ((Q n z).2.1 ≤ z.2.1 ∧ z.2.1 < (Q n z).2.1+h n) ∧
        ((Q n z).2.2 ≤ z.2.2 ∧ z.2.2 < (Q n z).2.2+h n) at hu
      have hLow := neg_abs_le (rankThreeAffineCoordinate (h n) (s n) (c n))
      have hHigh := le_abs_self (rankThreeAffineCoordinate (h n) (s n) (a n))
      have hzD : z ∈ D := by
        change ((-K-1 ≤ z.1 ∧ z.1 ≤ K+1) ∧
          (-K-1 ≤ z.2.1 ∧ z.2.1 ≤ K+1) ∧ (-K-1 ≤ z.2.2 ∧ z.2.2 ≤ K+1))
        exact ⟨⟨by linarith [hu.1.1],by linarith [hu.1.2]⟩,
          ⟨by linarith [hu.2.1.1],by linarith [hu.2.1.2]⟩,
          ⟨by linarith [hu.2.2.1],by linarith [hu.2.2.2]⟩⟩
      change ‖if q ∈ _ then f (Q n z) else 0‖ ≤ g z
      rw [ite_eq_left hq,show g z = M from indicator_of_mem hzD _]
      exact hfBound _
    · change ‖if q ∈ _ then f (Q n z) else 0‖ ≤ g z
      rw [ite_eq_right hq,norm_zero]
      exact hg₀
  have hLim : ∀ᵐ z ∂volume, Tendsto (fun n ↦ F n z) atTop (𝓝 (S.indicator f z)) := by
    filter_upwards [ae_rankThreeHidden_off_faces A B C] with z hz
    obtain ⟨hvC,hvB,huB,huA,hwv,hwu⟩ := hz
    have hQ : Tendsto (fun n ↦ Q n z) atTop (𝓝 z) :=
      tendsto_rankThreeAffineHidden_floorArray (s := s) hpos hzero a b c z
    have hu : Tendsto (fun n ↦ (Q n z).1) atTop (𝓝 z.1) := continuous_fst.continuousAt.tendsto.comp hQ
    have hv : Tendsto (fun n ↦ (Q n z).2.1) atTop (𝓝 z.2.1) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hQ
    have hw : Tendsto (fun n ↦ (Q n z).2.2) atTop (𝓝 z.2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hQ
    have hMem : ∀ᶠ n in atTop, rankThreeFloorArray (h n) (s n) (a n) (b n) (c n) z ∈
        RankThreeIntegralArray.fiber (a n) (b n) (c n) ↔ z ∈ S := by
      filter_upwards [eventually_le_iff_of_tendsto_of_ne hC hv hvC.symm,
        eventually_le_iff_of_tendsto_of_ne hv hB hvB, eventually_le_iff_of_tendsto_of_ne hB hu huB.symm,
        eventually_le_iff_of_tendsto_of_ne hu hA huA, eventually_le_iff_of_tendsto_of_ne hv hw hwv.symm,
        eventually_le_iff_of_tendsto_of_ne hw hu hwu] with n h₁ h₂ h₃ h₄ h₅ h₆
      rw [rankThreeFloorArray_mem_fiber_iff_affineHidden (hpos n)]
      exact and_congr h₁ (and_congr h₂ (and_congr h₃ (and_congr h₄ (and_congr h₅ h₆))))
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      apply (hf.continuousAt.tendsto.comp hQ).congr'
      filter_upwards [hMem] with n hn
      change f (Q n z) = F n z
      unfold F rankThreeFiberCellTest
      rw [ite_eq_left (hn.mpr hzS)]
    · rw [indicator_of_notMem hzS]
      apply tendsto_const_nhds.congr'
      filter_upwards [hMem] with n hn
      unfold F rankThreeFiberCellTest
      rw [ite_eq_right (fun he ↦ hzS (hn.mp he))]
  have hInt := tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := F)
    (f := S.indicator f) g (Eventually.of_forall fun n ↦
      (measurable_rankThreeFiberCellTest (hpos n) (s n) (a n) (b n) (c n) f).aestronglyMeasurable)
    hAF hg hLim
  simpa only [F,integral_rankThreeFiberCellTest (hpos _),integral_indicator (measurableSet_rankThreeHiddenFiber A B C),
    S] using hInt

end HalfSpaceKPZ.Polymer

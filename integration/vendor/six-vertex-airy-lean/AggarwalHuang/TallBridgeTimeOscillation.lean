import AHPortCompat
import AggarwalHuang.BridgeDyadicModulus
import AggarwalHuang.FreeBridgeEnvelope
import AggarwalHuang.FreeBridgeLowerEnvelope
import AggarwalHuang.StrictWatermelonTopConditional
import AggarwalHuang.BridgeCutConditional

/-!
# Uniform-in-rank time oscillation for free ordered Brownian bridges

Combining the scalar 1/3-Hölder modulus of a unit Brownian bridge with the
complex unit-sphere net gives a uniform-in-rank 1/3-Hölder oscillation bound
near the endpoints for `hermitianBridgeEigenMeasure` and `freeOrderedBridgeMeasure`,
with failure probability exponentially small in the particle count.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

private theorem isOpen_forall_abs_lt_continuous {m : ℕ} (g : UnitTime → ℝ) (hg : Continuous g) :
    IsOpen {p : Block m | ∀ (t : UnitTime) (i : Fin (m + 1)), |p i t| < g t} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hEach (i : Fin (m + 1)) : ∃ ε > 0, ∀ t : UnitTime, |p i t| + ε < g t := by
    let φ : UnitTime → ℝ := fun t => g t - |p i t|
    have hφCont : Continuous φ := hg.sub (p i).continuous.abs
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hφCont.continuousOn
    have hPos : 0 < φ t₀ := sub_pos.mpr (hp t₀ i)
    refine ⟨φ t₀ / 2, half_pos hPos, fun t => ?_⟩
    have hLe : φ t₀ ≤ φ t := ht₀ (mem_univ t)
    dsimp only [φ] at hLe
    linarith only [hPos, hLe]
  choose ε hεPos hεBound using hEach
  let δ : ℝ := (Finset.univ.image ε).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hδPos : 0 < δ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image ε) _)
    dsimp only [δ]
    rw [← hi]
    exact hεPos i
  have hδLe (i : Fin (m + 1)) : δ ≤ ε i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem ε (Finset.mem_univ i))
  refine Filter.mem_of_superset (Metric.ball_mem_nhds p hδPos) ?_
  intro q hq t i
  have hDist : dist (q i) (p i) < δ := (dist_le_pi_dist q p i).trans_lt hq
  have hPt : |q i t - p i t| < δ := by
    have h1 := ContinuousMap.norm_coe_le_norm (q i - p i) t
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
    rw [dist_eq_norm] at hDist
    exact h1.trans_lt hDist
  have hTri : |q i t| ≤ |p i t| + |q i t - p i t| := by
    have h := abs_add_le (p i t) (q i t - p i t)
    simpa only [add_sub_cancel] using h
  have hB := hεBound i t
  have hD := hδLe i
  linarith only [hTri, hPt, hB, hD]

/-- Uniform 1/3-Hölder spectral tail near both endpoints `t = 0` and `t = 1`
for the zero-endpoint Hermitian Brownian bridge. -/
theorem hermitianBridgeEigenMeasure_holder_oneThird_endpoints (n : ℕ) {u : ℝ} (hu : 5 ≤ u) :
    let R := 30 * (4 * Real.sqrt (n : ℝ) + u)
    hermitianBridgeEigenMeasure n
      {p : HermitianEigenPath n | ∃ t : UnitTime,
        R * (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) < ‖p t‖} ≤
      ENNReal.ofReal (8 * Real.exp (-3 * (n : ℝ) - u ^ 2 / 2)) := by
  intro R
  let Q := 4 * Real.sqrt (n : ℝ) + u
  have hQ5 : 5 ≤ Q := by
    have h0 : 0 ≤ 4 * Real.sqrt (n : ℝ) := by positivity
    dsimp only [Q]; linarith only [hu, h0]
  have hQ0 : 0 ≤ Q := (by norm_num : (0 : ℝ) ≤ 5).trans hQ5
  have hR0 : 0 ≤ R := mul_nonneg (by norm_num) hQ0
  let w (t : UnitTime) : ℝ := (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ)
  have hw0 (t : UnitTime) : 0 ≤ w t :=
    Real.rpow_nonneg (le_min t.property.1 (sub_nonneg.mpr t.property.2)) _
  let A : Set (HermitianEigenPath n) :=
    {p | ∃ t : UnitTime, R * w t < ‖p t‖}
  have hAOpen : IsOpen A := by
    have hEq : A = ⋃ t : UnitTime, {p : HermitianEigenPath n | R * w t < ‖p t‖} := by
      ext p; simp only [A, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const ((continuous_eval_const t).norm)
  obtain ⟨F, hUnit, hCover, hCard⟩ := exists_complex_unit_net n
  let B : Set UnitPath :=
    {p : UnitPath | ∃ t : UnitTime, 18 * Q * w t < |p t|}
  have hBOpen : IsOpen B := by
    have hEq : B = ⋃ t : UnitTime, {p : UnitPath | 18 * Q * w t < |p t|} := by
      ext p; simp only [B, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const ((continuous_eval_const t).abs)
  have hBTail : brownianUnitBridgeMeasure B ≤ ENNReal.ofReal (8 * Real.exp (-Q ^ 2 / 2)) := by
    let H : Set UnitPath :=
      {p : UnitPath | ∃ s t : UnitTime, 18 * Q * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) < |p t - p s|}
    have hAE : ∀ᵐ p ∂brownianUnitBridgeMeasure, p ∈ B → p ∈ H := by
      filter_upwards [brownianUnitBridgeMeasure_endpoints_ae] with p hp hB
      rcases hB with ⟨t, ht⟩
      by_cases hHalf : (t : ℝ) ≤ 1 - (t : ℝ)
      · refine ⟨unitTimeZero, t, ?_⟩
        rw [hp.1, sub_zero]
        have h0 : (unitTimeZero : ℝ) = 0 := rfl
        rw [h0, sub_zero, abs_of_nonneg t.property.1]
        simpa only [w, min_eq_left hHalf] using ht
      · push_neg at hHalf
        refine ⟨unitTimeOne, t, ?_⟩
        rw [hp.2, sub_zero]
        have h1 : (unitTimeOne : ℝ) = 1 := rfl
        rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
        simpa only [w, min_eq_right hHalf.le] using ht
    exact (measure_mono_ae hAE).trans (brownianUnitBridgeMeasure_holder_oneThird_tail hQ5)
  let E (v : EuclideanSpace ℂ (Fin n)) : Set (HermitianBridgeDrivers n) :=
    hermitianRayleighPath v ⁻¹' B
  have hCoverEvent : hermitianBridgeEigenPath ⁻¹' A ⊆ ⋃ v ∈ F, E v := by
    intro f hf
    rcases hf with ⟨t, ht⟩
    have hRt0 : 0 ≤ R * w t := mul_nonneg hR0 (hw0 t)
    have hIdx : ∃ i : Fin (Fintype.card (Fin n)),
        R * w t < ‖hermitianBridgeEigenPath f t i‖ := by
      by_contra! hAll
      exact ht.not_ge ((pi_norm_le_iff_of_nonneg hRt0).mpr hAll)
    obtain ⟨i, hi⟩ := hIdx
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hSpec : ∃ j : Fin n,
        R * w t < |(hermitianBridgeAt f t).property.eigenvalues j| := by
      refine ⟨e i, ?_⟩
      simpa [Matrix.IsHermitian.eigenvalues, e, hermitianBridgeEigenPath, sortedEigenvalues,
        Real.norm_eq_abs] using hi
    obtain ⟨v, hv, hRay⟩ := exists_rayleigh_exceeds_of_eigenvalue_exceeds (hermitianBridgeAt f t)
      (δ := 1 / 5) (by norm_num) (by norm_num) hUnit hCover hSpec
    refine mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, t, ?_⟩⟩
    rw [hermitianRayleighPath_apply]
    change 18 * Q * w t < |hermitianRayleighValue (hermitianBridgeAt f t) v|
    have hEq : (1 - 2 * (1 / 5 : ℝ)) * (R * w t) = 18 * Q * w t := by
      dsimp only [R, Q]; ring
    rwa [hEq] at hRay
  have hEach (v) (hv : v ∈ F) :
      hermitianBridgeDriverMeasure n (E v) ≤ ENNReal.ofReal (8 * Real.exp (-Q ^ 2 / 2)) := by
    change hermitianBridgeDriverMeasure n (hermitianRayleighPath v ⁻¹' B) ≤ _
    rw [← Measure.map_apply (continuous_hermitianRayleighPath v).measurable hBOpen.measurableSet,
      map_hermitianRayleighPath_of_norm_one v (hUnit v hv)]
    exact hBTail
  change hermitianBridgeEigenMeasure n A ≤ _
  rw [hermitianBridgeEigenMeasure, Measure.map_apply continuous_hermitianBridgeEigenPath.measurable hAOpen.measurableSet]
  refine (measure_mono hCoverEvent).trans ((measure_biUnion_finset_le F E).trans
    ((Finset.sum_le_sum hEach).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hPower : (11 : ℝ) ^ (2 * n) ≤ Real.exp (5 * (n : ℝ)) := by
    calc
      (11 : ℝ) ^ (2 * n) ≤ Real.exp (5 / 2 : ℝ) ^ (2 * n) :=
        pow_le_pow_left₀ (by norm_num) eleven_le_exp_five_halves _
      _ = Real.exp (5 * (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hCardExp : (F.card : ℝ) ≤ Real.exp (5 * (n : ℝ)) := hCard.trans hPower
  calc
    (F.card : ℝ) * (8 * Real.exp (-Q ^ 2 / 2))
        ≤ Real.exp (5 * (n : ℝ)) * (8 * Real.exp (-Q ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right hCardExp (by positivity)
    _ = 8 * Real.exp (5 * (n : ℝ) - Q ^ 2 / 2) := by
      rw [← mul_assoc, mul_comm (Real.exp _) 8, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 8 * Real.exp (-3 * (n : ℝ) - u ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hSq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn
      have hu0 : 0 ≤ u := by linarith only [hu]
      have hCross : 0 ≤ Real.sqrt (n : ℝ) * u := mul_nonneg (Real.sqrt_nonneg _) hu0
      dsimp only [Q]
      nlinarith only [hSq, hCross, hn]

/-- Lower 1/3-Hölder oscillation tail near both endpoints `t = 0, 1` for the
bottom curve of a free ordered Brownian bridge, relative to its chord. -/
theorem freeBridge_bottom_holder_endpoints {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) {u ε₀ : ℝ} (hu : 5 ≤ u) (hε₀ : 0 < ε₀) :
    let R := 30 * (4 * Real.sqrt ((m + 1 : ℕ) : ℝ) + u)
    freeOrderedBridgeMeasure a b
      {p : Block m | ∃ t : UnitTime,
        p (Fin.last m) t < unitChord (a (Fin.last m)) (b (Fin.last m)) t -
          R * (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) - ε₀} ≤
      ENNReal.ofReal (16 * Real.exp (-3 * ((m + 1 : ℕ) : ℝ) - u ^ 2 / 2)) := by
  intro R
  let w (t : UnitTime) : ℝ := (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ)
  have hwCont : Continuous w :=
    (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)).rpow_const
      (fun _ => Or.inr (by norm_num))
  have hw0 (t : UnitTime) : 0 ≤ w t :=
    Real.rpow_nonneg (le_min t.property.1 (sub_nonneg.mpr t.property.2)) _
  let δ := 8 * Real.exp (-3 * ((m + 1 : ℕ) : ℝ) - u ^ 2 / 2)
  have hδPos : 0 < δ := by dsimp only [δ]; positivity
  letI : IsProbabilityMeasure (freeOrderedBridgeMeasure a b) :=
    freeOrderedBridgeMeasure_isProbability ha hb
  by_cases hSmall : δ < 1 / 2
  · have hHerm := hermitianBridgeEigenMeasure_holder_oneThird_endpoints (m + 1) hu
    let g : UnitTime → ℝ := fun t => R * w t + ε₀ / 2
    have hgCont : Continuous g := (continuous_const.mul hwCont).add continuous_const
    let G : Set (Block m) := {p | ∀ (t : UnitTime) (i : Fin (m + 1)), |p i t| < g t}
    have hGOpen : IsOpen G := isOpen_forall_abs_lt_continuous g hgCont
    let E : Set (HermitianEigenPath (m + 1)) := {p | ∀ t : UnitTime, ‖p t‖ < g t}
    have hEOpen : IsOpen E := by
      have hEq : E = {p | ∀ (t : UnitTime) (i : Fin (Fintype.card (Fin (m + 1)))), |p t i| < g t} := by
        ext p
        simp only [E, mem_setOf_eq]
        refine forall_congr' fun t => ?_
        have hgPos : 0 < g t := by
          have hR0 : 0 ≤ R := by dsimp only [R]; positivity
          have ht0 : 0 ≤ w t := hw0 t
          dsimp only [g]; nlinarith only [hR0, ht0, hε₀]
        rw [pi_norm_lt_iff hgPos]
        exact forall_congr' fun i => by rw [Real.norm_eq_abs]
      rw [hEq, isOpen_iff_mem_nhds]
      intro p hp
      have hEach (i : Fin (Fintype.card (Fin (m + 1)))) : ∃ η > 0, ∀ t : UnitTime, |p t i| + η < g t := by
        let φ : UnitTime → ℝ := fun t => g t - |p t i|
        have hφCont : Continuous φ := hgCont.sub ((continuous_apply i).comp p.continuous).abs
        obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hφCont.continuousOn
        have hPos : 0 < φ t₀ := sub_pos.mpr (hp t₀ i)
        refine ⟨φ t₀ / 2, half_pos hPos, fun t => ?_⟩
        have hLe : φ t₀ ≤ φ t := ht₀ (mem_univ t)
        dsimp only [φ] at hLe
        linarith only [hPos, hLe]
      choose η hηPos hηBound using hEach
      let d₀ : ℝ := (Finset.univ.image η).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
      have hd₀Pos : 0 < d₀ := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image η) _)
        dsimp only [d₀]
        rw [← hi]; exact hηPos i
      refine Filter.mem_of_superset (Metric.ball_mem_nhds p hd₀Pos) ?_
      intro q hq t i
      have hDist : ‖q - p‖ < d₀ := by rwa [← dist_eq_norm]
      have hPt : |q t i - p t i| < d₀ := by
        have h1 : ‖q t i - p t i‖ ≤ ‖(q - p) t‖ := norm_le_pi_norm (q t - p t) i
        have h2 : ‖(q - p) t‖ ≤ ‖q - p‖ := ContinuousMap.norm_coe_le_norm (q - p) t
        rw [Real.norm_eq_abs] at h1
        exact (h1.trans h2).trans_lt hDist
      have hTri : |q t i| ≤ |p t i| + |q t i - p t i| := by
        simpa only [add_sub_cancel] using abs_add_le (p t i) (q t i - p t i)
      have hLe : d₀ ≤ η i := Finset.min'_le _ _ (Finset.mem_image_of_mem η (Finset.mem_univ i))
      linarith only [hTri, hPt, hLe, hηBound i t]
    have hPreimage : reverseBlock ⁻¹' G = bridgeFamilyToDescendingEigenPath ⁻¹' E := by
      ext p
      simp only [mem_preimage, G, E, mem_setOf_eq]
      refine forall_congr' fun t => ?_
      have hgPos : 0 < g t := by
        have hR0 : 0 ≤ R := by dsimp only [R]; positivity
        have ht0 : 0 ≤ w t := hw0 t
        dsimp only [g]; nlinarith only [hR0, ht0, hε₀]
      rw [pi_norm_lt_iff hgPos]
      have hCard : Fintype.card (Fin (m + 1)) = m + 1 := Fintype.card_fin (m + 1)
      constructor
      · intro h j
        let i : Fin (m + 1) := Fin.cast hCard j
        have hIdx : Fin.cast hCard j.rev = i.rev := by
          ext; simp [i, Fin.val_rev, hCard]
        have hEq : bridgeFamilyToDescendingEigenPath p t j = reverseBlock p i t := by
          change p (Fin.cast hCard j.rev) t = p i.rev t
          rw [hIdx]
        rw [hEq, Real.norm_eq_abs]
        exact h i
      · intro h i
        let j : Fin (Fintype.card (Fin (m + 1))) := Fin.cast hCard.symm i
        have hIdx : Fin.cast hCard j.rev = i.rev := by
          ext; simp [j, Fin.val_rev, hCard]
        have hEq : bridgeFamilyToDescendingEigenPath p t j = reverseBlock p i t := by
          change p (Fin.cast hCard j.rev) t = p i.rev t
          rw [hIdx]
        have hj := h j
        rw [hEq, Real.norm_eq_abs] at hj
        exact hj
    have hEMass : ENNReal.ofReal (1 - 2 * δ) < hermitianBridgeEigenMeasure (m + 1) E := by
      let A : Set (HermitianEigenPath (m + 1)) :=
        {p | ∃ t : UnitTime, R * w t < ‖p t‖}
      have hAOpen : IsOpen A := by
        have hEq : A = ⋃ t : UnitTime, {p : HermitianEigenPath (m + 1) | R * w t < ‖p t‖} := by
          ext p; simp only [A, mem_setOf_eq, mem_iUnion]
        rw [hEq]
        exact isOpen_iUnion fun t => isOpen_lt continuous_const ((continuous_eval_const t).norm)
      have hSub : Aᶜ ⊆ E := by
        intro p hp t
        have hLe : ‖p t‖ ≤ R * w t := not_lt.mp fun h => hp ⟨t, h⟩
        dsimp only [g]; linarith only [hLe, hε₀]
      have hOne : ENNReal.ofReal (1 - δ) ≤ hermitianBridgeEigenMeasure (m + 1) E := by
        refine le_trans ?_ (measure_mono hSub)
        rw [prob_compl_eq_one_sub hAOpen.measurableSet, ENNReal.ofReal_sub _ hδPos.le, ENNReal.ofReal_one]
        exact tsub_le_tsub_left hHerm 1
      exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hSmall]) |>.mpr
        (by linarith only [hδPos])) hOne
    obtain ⟨x, hx, hxRange, hxProb⟩ :=
      exists_smallPositiveReferenceEndpoints_open_prob (half_pos hε₀) hGOpen hEOpen.measurableSet hPreimage hEMass
    let c₀ := -a (Fin.last m) + ε₀ / 2
    let d₀ := -b (Fin.last m) + ε₀ / 2
    let a' (i : Fin (m + 1)) := a i + c₀
    let b' (i : Fin (m + 1)) := b i + d₀
    have ha' : StrictAnti a' := fun _ _ h => add_lt_add_left (ha h) _
    have hb' : StrictAnti b' := fun _ _ h => add_lt_add_left (hb h) _
    have hxa : x ≤ a' := fun i => by
      have h1 := (hxRange i).2.le
      have h2 : a (Fin.last m) ≤ a i := ha.antitone (Fin.le_last i)
      dsimp only [a', c₀]; linarith only [h1, h2]
    have hxb : x ≤ b' := fun i => by
      have h1 := (hxRange i).2.le
      have h2 : b (Fin.last m) ≤ b i := hb.antitone (Fin.le_last i)
      dsimp only [b', d₀]; linarith only [h1, h2]
    let gPath : UnitPath := ⟨fun t => -(g t), hgCont.neg⟩
    let F_good : Set (Block m) := {p | ∀ t : UnitTime, gPath t ≤ p (Fin.last m) t}
    have hFMeas : MeasurableSet F_good := by
      have hEq : F_good = ⋂ t : UnitTime, {p : Block m | gPath t ≤ p (Fin.last m) t} := by
        ext p; simp only [F_good, mem_setOf_eq, mem_iInter]
      rw [hEq]
      exact (isClosed_iInter fun t => isClosed_le continuous_const
        ((continuous_eval_const t).comp (continuous_apply (Fin.last m)))).measurableSet
    have hGsubF : G ⊆ F_good := fun p hp t => (abs_lt.mp (hp t (Fin.last m))).1.le
    have hPos {u₁ v₁ : Fin (m + 1) → ℝ} (hu₁ : StrictAnti u₁) (hv₁ : StrictAnti v₁) :
        0 < independentUnitBridges u₁ v₁ (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
      rw [unitBridgeAvoidance_noWalls_eq]
      exact independentUnitBridges_freeBlockOrdered_pos hu₁ hv₁
    have hCompare := unitBridgeAvoidance_abovePath_compare hxa hxb
      (l := fun _ => ⊥) (l' := fun _ => ⊥) (u := fun _ => ⊤) (u' := fun _ => ⊤)
      continuous_const continuous_const continuous_const continuous_const
      le_rfl le_rfl (Fin.last m) gPath (hPos hx hx) (hPos ha' hb')
    change independentUnitBridges x x (F_good ∩ _) / independentUnitBridges x x _ ≤
      independentUnitBridges a' b' (F_good ∩ _) / independentUnitBridges a' b' _ at hCompare
    rw [unitBridgeAvoidance_noWalls_eq, ← freeBrownianBlockLaw_apply_ratio hx hx hFMeas,
      ← freeBrownianBlockLaw_apply_ratio ha' hb' hFMeas] at hCompare
    have hFailA' : (freeBrownianBlockLaw a' b' ha' hb' : Measure (Block m)) F_goodᶜ ≤
        ENNReal.ofReal (2 * δ) := by
      rw [prob_compl_eq_one_sub hFMeas]
      have hGe : ENNReal.ofReal (1 - 2 * δ) ≤ (freeBrownianBlockLaw a' b' ha' hb' : Measure (Block m)) F_good :=
        hxProb.le.trans ((measure_mono hGsubF).trans hCompare)
      refine (tsub_le_tsub_left hGe 1).trans ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith only [hSmall])]
      apply ENNReal.ofReal_le_ofReal
      linarith only
    rw [← freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw ha' hb',
      ← freeOrderedBridgeMeasure_map_chordShift,
      Measure.map_apply (continuous_unitBlockChordShift _).measurable hFMeas.compl] at hFailA'
    refine (measure_mono ?_).trans (by simpa only [δ, show (16 : ℝ) * Real.exp _ = 2 * (8 * Real.exp _) by ring] using hFailA')
    intro p hp hGood
    rcases hp with ⟨t, ht⟩
    have h1 := hGood t
    change -(R * w t + ε₀ / 2) ≤ p (Fin.last m) t + unitChord c₀ d₀ t at h1
    have hChord : unitChord c₀ d₀ t = -unitChord (a (Fin.last m)) (b (Fin.last m)) t + ε₀ / 2 := by
      simp only [unitChord_apply, c₀, d₀]; ring
    rw [hChord] at h1
    linarith only [ht, h1]
  · refine (prob_le_one : freeOrderedBridgeMeasure a b _ ≤ 1).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [δ] at hSmall
    linarith only [hSmall]

/-- Lower 1/3-Hölder oscillation tail near both endpoints `t = 0, 1` for any rank
`j : Fin (N + 1)` of a free ordered Brownian bridge. -/
theorem freeBridge_rank_lower_holder_endpoints {N : ℕ} {a b : Fin (N + 1) → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) (j : Fin (N + 1)) {u ε₀ : ℝ}
    (hu : 5 ≤ u) (hε₀ : 0 < ε₀) :
    let R := 30 * (4 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u)
    freeOrderedBridgeMeasure a b
      {p : Block N | ∃ t : UnitTime,
        p j t < unitChord (a j) (b j) t - R * (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) - ε₀} ≤
      ENNReal.ofReal (16 * Real.exp (-(u ^ 2 / 2))) := by
  intro R
  let w (t : UnitTime) : ℝ := (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ)
  have hwCont : Continuous w :=
    (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)).rpow_const
      (fun _ => Or.inr (by norm_num))
  have hw0 (t : UnitTime) : 0 ≤ w t :=
    Real.rpow_nonneg (le_min t.property.1 (sub_nonneg.mpr t.property.2)) _
  by_cases hj : j.val = N
  · have hEq : j = Fin.last N := Fin.ext hj
    subst hEq
    refine (freeBridge_bottom_holder_endpoints ha hb hu hε₀).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hN0]
  · let n := j.val
    let l := N - j.val - 1
    have hSum : (n + 1) + (l + 1) = N + 1 := by dsimp only [n, l]; omega
    let castFin : Fin ((n + 1) + (l + 1)) ≃ Fin (N + 1) := finCongr hSum
    let a' (i : Fin ((n + 1) + (l + 1))) := a (castFin i)
    let b' (i : Fin ((n + 1) + (l + 1))) := b (castFin i)
    have ha' : StrictAnti a' := fun _ _ h => ha (by exact_mod_cast h)
    have hb' : StrictAnti b' := fun _ _ h => hb (by exact_mod_cast h)
    let gPath : UnitPath :=
      ⟨fun t => unitChord (a j) (b j) t - R * w t - ε₀,
        ((unitChord (a j) (b j)).continuous.sub (continuous_const.mul hwCont)).sub continuous_const⟩
    let H_top : Set (Block n) := {q | ∃ t : UnitTime, q (Fin.last n) t < gPath t}
    have hHOpen : IsOpen H_top := by
      have hEq : H_top = ⋃ t : UnitTime, {q : Block n | q (Fin.last n) t < gPath t} := by
        ext q; simp only [H_top, mem_setOf_eq, mem_iUnion]
      rw [hEq]
      exact isOpen_iUnion fun t => isOpen_lt ((continuous_eval_const t).comp (continuous_apply (Fin.last n)))
        continuous_const
    let aTop (i : Fin (n + 1)) := a' (Fin.castAdd (l + 1) i)
    let bTop (i : Fin (n + 1)) := b' (Fin.castAdd (l + 1) i)
    have haTop : StrictAnti aTop := fun i₁ i₂ h => ha' (show (Fin.castAdd (l + 1) i₁).val < (Fin.castAdd (l + 1) i₂).val from h)
    have hbTop : StrictAnti bTop := fun i₁ i₂ h => hb' (show (Fin.castAdd (l + 1) i₁).val < (Fin.castAdd (l + 1) i₂).val from h)
    have hTopLast : castFin (Fin.castAdd (l + 1) (Fin.last n)) = j := by
      ext; simp [castFin, n]
    have hTopTail : freeOrderedBridgeMeasure aTop bTop H_top ≤
        ENNReal.ofReal (16 * Real.exp (-(u ^ 2 / 2))) := by
      let R_n := 30 * (4 * Real.sqrt ((n + 1 : ℕ) : ℝ) + u)
      have hRle : R_n ≤ R := by
        have hLe : ((n + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show n + 1 ≤ N + 1 by omega)
        have hSq := Real.sqrt_le_sqrt hLe
        dsimp only [R_n, R]; linarith only [hSq]
      have hSub : H_top ⊆ {q : Block n | ∃ t : UnitTime,
          q (Fin.last n) t < unitChord (aTop (Fin.last n)) (bTop (Fin.last n)) t -
            R_n * w t - ε₀} := by
        intro q hq
        rcases hq with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have haEq : aTop (Fin.last n) = a j := by dsimp only [aTop, a']; rw [hTopLast]
        have hbEq : bTop (Fin.last n) = b j := by dsimp only [bTop, b']; rw [hTopLast]
        rw [haEq, hbEq]
        have hMul := mul_le_mul_of_nonneg_right hRle (hw0 t)
        change q (Fin.last n) t < unitChord (a j) (b j) t - R * w t - ε₀ at ht
        linarith only [ht, hMul]
      refine (measure_mono hSub).trans ((freeBridge_bottom_holder_endpoints haTop hbTop hu hε₀).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [hn0]
    let ω := strictWatermelonSplitLaw (n := n) (m := l) a' b' ha' hb'
    haveI : IsProbabilityMeasure ω := strictWatermelonSplitLaw_isProbability ha' hb'
    haveI : IsProbabilityMeasure ω.fst := inferInstance
    obtain ⟨_, _, _, hCond⟩ := strictWatermelon_topConditional (n := n) (m := l) ha' hb'
    have hRect := strictWatermelonSplitLaw_rectangle (n := n) (m := l) ha' hb'
      MeasurableSet.univ hHOpen.measurableSet
    have hWallBound : ∀ᵐ z ∂ω.fst,
        normalizedRestriction (independentUnitBridges aTop bTop)
          (unitBridgeAvoidanceEvent (fun t => (z 0 t : EReal)) (fun _ => ⊤)) H_top ≤
          freeOrderedBridgeMeasure aTop bTop H_top := by
      filter_upwards [hCond] with z hz
      have hFreePos : 0 < independentUnitBridges aTop bTop
          (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
        rw [unitBridgeAvoidance_noWalls_eq]
        exact independentUnitBridges_freeBlockOrdered_pos haTop hbTop
      have hGoodComp : H_topᶜ = {q : Block n | ∀ t : UnitTime, gPath t ≤ q (Fin.last n) t} := by
        ext q; simp [H_top, not_lt]
      have hCmp := unitBridgeAvoidance_abovePath_compare (le_refl aTop) (le_refl bTop)
        (l := fun _ => ⊥) (l' := fun t => (z 0 t : EReal))
        (u := fun _ => ⊤) (u' := fun _ => ⊤)
        continuous_const (continuous_coe_real_ereal.comp (z 0).continuous)
        continuous_const continuous_const
        (fun _ => bot_le) le_rfl (Fin.last n) gPath hFreePos hz.1
      let P_free := normalizedRestriction (independentUnitBridges aTop bTop)
        (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤))
      let P_wall := normalizedRestriction (independentUnitBridges aTop bTop)
        (unitBridgeAvoidanceEvent (fun t => (z 0 t : EReal)) (fun _ => ⊤))
      have hPfreeEq : P_free = freeOrderedBridgeMeasure aTop bTop := by
        dsimp only [P_free, normalizedRestriction, freeOrderedBridgeMeasure]
        rw [unitBridgeAvoidance_noWalls_eq, ← freeBridgeOrdered_eq_freeBlockOrdered, Measure.restrict_apply_univ]
      haveI : IsProbabilityMeasure P_free := by
        rw [hPfreeEq]; exact freeOrderedBridgeMeasure_isProbability haTop hbTop
      haveI : IsProbabilityMeasure P_wall :=
        ⟨by
          dsimp only [P_wall, normalizedRestriction]
          rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
          exact ENNReal.inv_mul_cancel hz.1.ne' (measure_ne_top _ _)⟩
      have hRatio (E : Set (Block n)) :
          normalizedRestriction (independentUnitBridges aTop bTop) E H_topᶜ =
          independentUnitBridges aTop bTop (H_topᶜ ∩ E) / independentUnitBridges aTop bTop E := by
        simp only [normalizedRestriction, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply hHOpen.measurableSet.compl, ENNReal.div_eq_inv_mul]
      have hCmp' : P_free H_topᶜ ≤ P_wall H_topᶜ := by
        dsimp only [P_free, P_wall]
        rw [hRatio, hRatio, hGoodComp]
        exact hCmp
      rw [prob_compl_eq_one_sub hHOpen.measurableSet, prob_compl_eq_one_sub hHOpen.measurableSet] at hCmp'
      have hFin : P_wall H_top ≤ P_free H_top := by
        have h1 := tsub_le_tsub_left hCmp' (1 : ℝ≥0∞)
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at h1
        exact h1
      rwa [hPfreeEq] at hFin
    have hOmegaBound : ω (univ ×ˢ H_top) ≤ ENNReal.ofReal (16 * Real.exp (-(u ^ 2 / 2))) := by
      rw [hRect, Measure.restrict_univ]
      refine (lintegral_mono_ae hWallBound).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact hTopTail
    let eCast : BridgeFamily ((n + 1) + (l + 1)) ≃ᵐ BridgeFamily (N + 1) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => UnitPath) castFin
    have hMapCast : (freeOrderedBridgeMeasure a' b').map eCast = freeOrderedBridgeMeasure a b := by
      have hInd : (independentUnitBridges a' b').map eCast = independentUnitBridges a b := by
        let W (i : Fin (N + 1)) := brownianUnitBridgeFromTo (a i) (b i)
        have hMP := measurePreserving_piCongrLeft W castFin
        exact hMP.map_eq
      have hOrdPre : eCast ⁻¹' freeBridgeOrdered (N + 1) = freeBridgeOrdered ((n + 1) + (l + 1)) := by
        ext p
        simp only [mem_preimage, mem_freeBridgeOrdered]
        constructor
        · intro h t i₁ i₂ hlt
          have h1 := h t (castFin i₁) (castFin i₂) (by exact_mod_cast hlt)
          change (eCast p (castFin i₂)) t < (eCast p (castFin i₁)) t at h1
          have hCast (i : Fin ((n + 1) + (l + 1))) : eCast p (castFin i) = p i := by
            simp [eCast,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply]
          simpa only [hCast] using h1
        · intro h t i₁ i₂ hlt
          have h1 := h t (castFin.symm i₁) (castFin.symm i₂) (by exact_mod_cast hlt)
          have hE1 : eCast p i₁ = p (castFin.symm i₁) := by
            simp [eCast, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
          have hE2 : eCast p i₂ = p (castFin.symm i₂) := by
            simp [eCast, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
          rw [hE1, hE2]
          exact h1
      let μ₁ := (independentUnitBridges a' b').restrict (freeBridgeOrdered ((n + 1) + (l + 1)))
      let μ₂ := (independentUnitBridges a b).restrict (freeBridgeOrdered (N + 1))
      have hRes : μ₁.map eCast = μ₂ := by
        dsimp only [μ₁, μ₂]
        rw [← hInd, Measure.restrict_map eCast.measurable (measurableSet_freeBridgeOrdered (N + 1)), hOrdPre]
      have hMass : μ₁ univ = μ₂ univ := by
        rw [← hRes, Measure.map_apply eCast.measurable MeasurableSet.univ, preimage_univ]
      change ((μ₁ univ)⁻¹ • μ₁).map eCast = (μ₂ univ)⁻¹ • μ₂
      rw [Measure.map_smul _ eCast.measurable.aemeasurable, hRes, hMass]
    let Target : Set (Block N) :=
      {p | ∃ t : UnitTime, p j t < unitChord (a j) (b j) t - R * w t - ε₀}
    have hTargetOpen : IsOpen Target := by
      have hEq : Target = ⋃ t : UnitTime, {p : Block N | p j t < gPath t} := by
        ext p; simp only [Target, gPath, mem_setOf_eq, mem_iUnion]; rfl
      rw [hEq]
      exact isOpen_iUnion fun t => isOpen_lt ((continuous_eval_const t).comp (continuous_apply j)) continuous_const
    change freeOrderedBridgeMeasure a b Target ≤ _
    rw [← hMapCast, Measure.map_apply eCast.measurable hTargetOpen.measurableSet,
      freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw ha' hb']
    have hPreEq : eCast ⁻¹' Target = (mergeWatermelonBlocks n l).symm ⁻¹' (univ ×ˢ H_top) := by
      ext p
      simp only [mem_preimage, Target, mem_prod, mem_univ, true_and, H_top, mem_setOf_eq,
        splitWatermelon_top]
      refine exists_congr fun t => ?_
      have hVal : eCast p j = p (Fin.castAdd (l + 1) (Fin.last n)) := by
        rw [← hTopLast]
        simp [eCast, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
      rw [hVal]
      rfl
    rw [hPreEq, ← Measure.map_apply (mergeWatermelonBlocks n l).symm.measurable
      (MeasurableSet.univ.prod hHOpen.measurableSet)]
    exact hOmegaBound

/-- Uniform-in-rank two-sided 1/3-Hölder oscillation tail near both endpoints
`t = 0, 1` for `freeOrderedBridgeMeasure a b` relative to the chords. -/
theorem freeBridge_allRanks_holder_endpoints {N : ℕ} {a b : Fin (N + 1) → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) {u ε₀ : ℝ}
    (hu : 5 ≤ u) (hε₀ : 0 < ε₀) :
    let R := 30 * (4 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u)
    freeOrderedBridgeMeasure a b
      {p : Block N | ∃ (j : Fin (N + 1)) (t : UnitTime),
        R * (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ) + ε₀ < |p j t - unitChord (a j) (b j) t|} ≤
      ENNReal.ofReal (32 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(u ^ 2 / 2))) := by
  intro R
  let w (t : UnitTime) : ℝ := (min (t : ℝ) (1 - (t : ℝ))) ^ (1 / 3 : ℝ)
  let aRev (i : Fin (N + 1)) := -a i.rev
  let bRev (i : Fin (N + 1)) := -b i.rev
  have haRev : StrictAnti aRev := fun _ _ h => neg_lt_neg (ha (Fin.rev_lt_rev.mpr h))
  have hbRev : StrictAnti bRev := fun _ _ h => neg_lt_neg (hb (Fin.rev_lt_rev.mpr h))
  let Lo (j : Fin (N + 1)) : Set (Block N) :=
    {p | ∃ t : UnitTime, p j t < unitChord (a j) (b j) t - R * w t - ε₀}
  let Hi (j : Fin (N + 1)) : Set (Block N) :=
    {p | ∃ t : UnitTime, unitChord (a j) (b j) t + R * w t + ε₀ < p j t}
  have hSub : {p : Block N | ∃ (j : Fin (N + 1)) (t : UnitTime),
      R * w t + ε₀ < |p j t - unitChord (a j) (b j) t|} ⊆
      (⋃ j : Fin (N + 1), Lo j) ∪ (⋃ j : Fin (N + 1), Hi j) := by
    rintro p ⟨j, t, ht⟩
    rcases lt_abs.mp ht with hPos | hNeg
    · exact Or.inr (mem_iUnion.mpr ⟨j, t, by linarith only [hPos]⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨j, t, by linarith only [hNeg]⟩)
  have hLo (j : Fin (N + 1)) : freeOrderedBridgeMeasure a b (Lo j) ≤
      ENNReal.ofReal (16 * Real.exp (-(u ^ 2 / 2))) :=
    freeBridge_rank_lower_holder_endpoints ha hb j hu hε₀
  have hHi (j : Fin (N + 1)) : freeOrderedBridgeMeasure a b (Hi j) ≤
      ENNReal.ofReal (16 * Real.exp (-(u ^ 2 / 2))) := by
    let LoRev : Set (Block N) :=
      {p | ∃ t : UnitTime, p j.rev t < unitChord (aRev j.rev) (bRev j.rev) t - R * w t - ε₀}
    have hLoRevOpen : IsOpen LoRev := by
      have hEq : LoRev = ⋃ t : UnitTime, {p : Block N |
          p j.rev t < unitChord (aRev j.rev) (bRev j.rev) t - R * w t - ε₀} := by
        ext p; simp only [LoRev, mem_setOf_eq, mem_iUnion]
      rw [hEq]
      exact isOpen_iUnion fun t => isOpen_lt ((continuous_eval_const t).comp (continuous_apply j.rev))
        continuous_const
    have hPre : reflectBridgeGroup ⁻¹' LoRev = Hi j := by
      ext p
      simp only [mem_preimage, LoRev, Hi, mem_setOf_eq, reflectBridgeGroup_apply, Fin.rev_rev,
        aRev, bRev, unitChord_apply]
      exact exists_congr fun t => by constructor <;> intro h <;> linarith only [h]
    rw [← hPre, ← Measure.map_apply (continuous_reflectBridgeGroup _).measurable hLoRevOpen.measurableSet,
      freeOrderedBridgeMeasure_map_reflect]
    exact freeBridge_rank_lower_holder_endpoints haRev hbRev j.rev hu hε₀
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  have hU1 : freeOrderedBridgeMeasure a b (⋃ j : Fin (N + 1), Lo j) ≤
      ENNReal.ofReal (16 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(u ^ 2 / 2))) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hLo j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal; ring_nf; exact le_rfl
  have hU2 : freeOrderedBridgeMeasure a b (⋃ j : Fin (N + 1), Hi j) ≤
      ENNReal.ofReal (16 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(u ^ 2 / 2))) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hHi j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal; ring_nf; exact le_rfl
  refine (add_le_add hU1 hU2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf; exact le_rfl

set_option maxHeartbeats 800000 in
/-- Cut-interval uniform-in-rank oscillation relative to the cut chord on any
subinterval `[a₀, b₀] ⊆ [0, 1]` with `a₀ < b₀`. -/
theorem freeBridge_allRanks_cut_chord_oscillation {N : ℕ} {a b : Fin (N + 1) → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) {a₀ b₀ : UnitTime} (hab : a₀ < b₀)
    {u ε₀ : ℝ} (hu : 5 ≤ u) (hε₀ : 0 < ε₀) :
    let d := (b₀ : ℝ) - (a₀ : ℝ)
    let R := 30 * (4 * Real.sqrt ((N + 1 : ℕ) : ℝ) + u)
    freeOrderedBridgeMeasure a b
      {p : Block N | ∃ (j : Fin (N + 1)) (v : UnitTime),
        Real.sqrt d * (R * (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ) + ε₀) <
          |p j (bridgeCutTime a₀ b₀ hab.le v) - unitChord (p j a₀) (p j b₀) v|} ≤
      ENNReal.ofReal (32 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(u ^ 2 / 2))) := by
  intro d R
  have hd : 0 < d := sub_pos.mpr hab
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  let w (v : UnitTime) : ℝ := (min (v : ℝ) (1 - (v : ℝ))) ^ (1 / 3 : ℝ)
  let Q := normalizedRestriction (independentUnitBridges a b)
    (unitBridgeAvoidanceEvent (n := N + 1) (fun _ => ⊥) (fun _ => ⊤))
  have hQeq : Q = freeOrderedBridgeMeasure a b := by
    dsimp only [Q, normalizedRestriction, freeOrderedBridgeMeasure]
    rw [unitBridgeAvoidance_noWalls_eq, ← freeBridgeOrdered_eq_freeBlockOrdered, Measure.restrict_apply_univ]
  rw [← hQeq]
  let Bad : Set (Block N) :=
    {q | ∃ (j : Fin (N + 1)) (v : UnitTime),
      Real.sqrt d * (R * w v + ε₀) <
        |q j v - unitChord (q j unitTimeZero) (q j unitTimeOne) v|}
  have hBadOpen : IsOpen Bad := by
    have hEq : Bad = ⋃ j : Fin (N + 1), ⋃ v : UnitTime,
        {q : Block N | Real.sqrt d * (R * w v + ε₀) <
          |q j v - unitChord (q j unitTimeZero) (q j unitTimeOne) v|} := by
      ext q; simp only [Bad, mem_setOf_eq, mem_iUnion]
    rw [hEq]
    refine isOpen_iUnion fun j => isOpen_iUnion fun v => isOpen_lt continuous_const ?_
    have hEval (t : UnitTime) : Continuous (fun q : Block N => q j t) :=
      (continuous_eval_const t).comp (continuous_apply j)
    have hCh : Continuous (fun q : Block N => unitChord (q j unitTimeZero) (q j unitTimeOne) v) := by
      have hFun : (fun q : Block N => unitChord (q j unitTimeZero) (q j unitTimeOne) v) =
          (fun q => q j unitTimeZero + (q j unitTimeOne - q j unitTimeZero) * (v : ℝ)) := by
        funext q; simp [unitChord_apply]
      rw [hFun]
      exact (hEval unitTimeZero).add (((hEval unitTimeOne).sub (hEval unitTimeZero)).mul continuous_const)
    exact ((hEval v).sub hCh).abs
  have hPre : bridgeFamilyInterior a₀ b₀ hab.le ⁻¹' Bad =
      {p : Block N | ∃ (j : Fin (N + 1)) (v : UnitTime),
        Real.sqrt d * (R * w v + ε₀) <
          |p j (bridgeCutTime a₀ b₀ hab.le v) - unitChord (p j a₀) (p j b₀) v|} := by
    ext p
    simp only [mem_preimage, Bad, mem_setOf_eq, bridgeFamilyInterior, bridgeCutPath,
      ContinuousMap.comp_apply, bridgeCutTime_zero, bridgeCutTime_one]
  rw [← hPre, ← Measure.map_apply (continuous_bridgeFamilyInterior a₀ b₀ hab.le).measurable hBadOpen.measurableSet]
  rw [avoidingUnitBridge_interior_eq_mixture a b hab continuous_const]
  rw [Measure.bind_apply hBadOpen.measurableSet (Kernel.aemeasurable _)]
  haveI : IsProbabilityMeasure Q := by rw [hQeq]; exact freeOrderedBridgeMeasure_isProbability ha hb
  haveI : IsProbabilityMeasure (Q.map (bridgeFamilyExterior a₀ b₀)) :=
    Measure.isProbabilityMeasure_map (continuous_bridgeFamilyExterior a₀ b₀).measurable.aemeasurable
  have hAE_kern := bridgeCutInteriorKernel_ae_eq_avoidance a b hab (l := fun _ => ⊥) continuous_const
  have hAE_ext : ∀ᵐ o ∂(Q.map (bridgeFamilyExterior a₀ b₀)),
      StrictAnti (exteriorLeftEndpoint o) ∧ StrictAnti (exteriorRightEndpoint o) := by
    have hOrdQ : ∀ᵐ p ∂Q, p ∈ freeBridgeOrdered (N + 1) := by
      rw [hQeq, freeOrderedBridgeMeasure]
      have h1 : ∀ᵐ p ∂((independentUnitBridges a b).restrict (freeBridgeOrdered (N + 1))),
          p ∈ freeBridgeOrdered (N + 1) := ae_restrict_mem (measurableSet_freeBridgeOrdered (N + 1))
      rw [ae_iff] at h1 ⊢
      rw [Measure.smul_apply, smul_eq_mul, h1, mul_zero]
    rw [ae_map_iff (continuous_bridgeFamilyExterior a₀ b₀).measurable.aemeasurable]
    · filter_upwards [hOrdQ] with p hp
      constructor
      · intro i j hij
        have he : bridgeCutTime unitTimeZero a₀ a₀.2.1 unitTimeOne = a₀ :=
          bridgeCutTime_one unitTimeZero a₀ a₀.2.1
        change p j (bridgeCutTime unitTimeZero a₀ a₀.2.1 unitTimeOne) <
          p i (bridgeCutTime unitTimeZero a₀ a₀.2.1 unitTimeOne)
        exact (congrArg (p j) he).trans_lt
          ((mem_freeBridgeOrdered.mp hp a₀ i j hij).trans_eq (congrArg (p i) he).symm)
      · intro i j hij
        have he : bridgeCutTime b₀ unitTimeOne b₀.2.2 unitTimeZero = b₀ :=
          bridgeCutTime_zero b₀ unitTimeOne b₀.2.2
        change p j (bridgeCutTime b₀ unitTimeOne b₀.2.2 unitTimeZero) <
          p i (bridgeCutTime b₀ unitTimeOne b₀.2.2 unitTimeZero)
        exact (congrArg (p j) he).trans_lt
          ((mem_freeBridgeOrdered.mp hp b₀ i j hij).trans_eq (congrArg (p i) he).symm)
    · have hClosed : IsOpen {o : ExteriorBridgeFamily (N + 1) |
          StrictAnti (exteriorLeftEndpoint o) ∧ StrictAnti (exteriorRightEndpoint o)} := by
        have hEq : {o : ExteriorBridgeFamily (N + 1) |
            StrictAnti (exteriorLeftEndpoint o) ∧ StrictAnti (exteriorRightEndpoint o)} =
            (⋂ (i : Fin (N + 1)), ⋂ (j : Fin (N + 1)), ⋂ (_ : i < j),
              {o | exteriorLeftEndpoint o j < exteriorLeftEndpoint o i}) ∩
            (⋂ (i : Fin (N + 1)), ⋂ (j : Fin (N + 1)), ⋂ (_ : i < j),
              {o | exteriorRightEndpoint o j < exteriorRightEndpoint o i}) := by
          ext o; simp [StrictAnti]
        rw [hEq]
        refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
          isOpen_iInter_of_finite fun _ => isOpen_lt ?_ ?_).inter
          (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
            isOpen_iInter_of_finite fun _ => isOpen_lt ?_ ?_)
        · exact (continuous_eval_const unitTimeOne).comp (continuous_fst.comp (continuous_apply j))
        · exact (continuous_eval_const unitTimeOne).comp (continuous_fst.comp (continuous_apply i))
        · exact (continuous_eval_const unitTimeZero).comp (continuous_snd.comp (continuous_apply j))
        · exact (continuous_eval_const unitTimeZero).comp (continuous_snd.comp (continuous_apply i))
      exact hClosed.measurableSet
  have hPt : ∀ᵐ o ∂(Q.map (bridgeFamilyExterior a₀ b₀)),
      bridgeCutInteriorKernel hab.le (l := fun _ => ⊥) continuous_const o Bad ≤
        ENNReal.ofReal (32 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(u ^ 2 / 2))) := by
    filter_upwards [hAE_kern, hAE_ext] with o ho ⟨hxO, hyO⟩
    rw [ho]
    let xO := segmentEndpointNormalizer (Real.sqrt d) o
    let yO := segmentRightEndpointNormalizer (Real.sqrt d) o
    have hxO' : StrictAnti xO := fun i j hij => div_lt_div_of_pos_right (hxO hij) hc
    have hyO' : StrictAnti yO := fun i j hij => div_lt_div_of_pos_right (hyO hij) hc
    have hWallEq : bridgeCutWall a₀ b₀ hab.le (fun _ => (⊥ : EReal)) = fun _ => ⊥ := rfl
    rw [hWallEq]
    -- Relate `segmentIndependentBridgeMeasure d o` with no walls to `(freeOrderedBridgeMeasure xO yO).map (scaleBridgeFamily (√d))`
    have hScaleMap :
        normalizedRestriction (segmentIndependentBridgeMeasure d o)
          (unitBridgeAvoidanceEvent (n := N + 1) (fun _ => ⊥) (fun _ => ⊤)) =
        (freeOrderedBridgeMeasure xO yO).map (scaleBridgeFamily (Real.sqrt d)) := by
      have hS := (continuous_scaleBridgeFamily (n := N + 1) (Real.sqrt d)).measurable
      have hE : MeasurableSet (unitBridgeAvoidanceEvent (n := N + 1) (fun _ => ⊥) (fun _ => ⊤)) :=
        measurableSet_unitBridgeAvoidanceEvent continuous_const continuous_const
      have hPreS : scaleBridgeFamily (Real.sqrt d) ⁻¹'
          unitBridgeAvoidanceEvent (n := N + 1) (fun _ => ⊥) (fun _ => ⊤) =
          unitBridgeAvoidanceEvent (n := N + 1) (fun _ => ⊥) (fun _ => ⊤) := by
        ext q
        simp only [mem_preimage, unitBridgeAvoidanceEvent, scaleBridgeFamily, mem_setOf_eq,
          ContinuousMap.smul_apply, smul_eq_mul, EReal.bot_lt_coe, EReal.coe_lt_top, and_self,
          mul_lt_mul_iff_right₀ hc]
      have hIndMap : (independentUnitBridges xO yO).map (scaleBridgeFamily (Real.sqrt d)) =
          segmentIndependentBridgeMeasure d o :=
        (segmentIndependentBridgeMeasure_map_scale hd o).symm
      rw [← hIndMap, ← normalizedRestriction_map hS _ hE, hPreS]
      apply congrArg (Measure.map (scaleBridgeFamily (Real.sqrt d)))
      dsimp only [normalizedRestriction, freeOrderedBridgeMeasure]
      rw [unitBridgeAvoidance_noWalls_eq, ← freeBridgeOrdered_eq_freeBlockOrdered, Measure.restrict_apply_univ]
    rw [hScaleMap, Measure.map_apply (continuous_scaleBridgeFamily (Real.sqrt d)).measurable hBadOpen.measurableSet]
    have hEndAE : ∀ᵐ q ∂freeOrderedBridgeMeasure xO yO,
        ∀ j : Fin (N + 1), q j unitTimeZero = xO j ∧ q j unitTimeOne = yO j := by
      have hEach (j : Fin (N + 1)) :
          ∀ᵐ q ∂independentUnitBridges xO yO, q j unitTimeZero = xO j ∧ q j unitTimeOne = yO j := by
        have hEval := (measurePreserving_eval (fun i : Fin (N + 1) => brownianUnitBridgeFromTo (xO i) (yO i)) j)
        have h0 : ∀ᵐ f ∂brownianUnitBridgeFromTo (xO j) (yO j), f unitTimeZero = xO j ∧ f unitTimeOne = yO j := by
          unfold brownianUnitBridgeFromTo
          have hShiftCont : Continuous (fun f : UnitPath => f + unitChord (xO j) (yO j)) :=
            continuous_id.add continuous_const
          rw [ae_map_iff hShiftCont.measurable.aemeasurable]
          · filter_upwards [brownianUnitBridgeMeasure_endpoints_ae] with f hf
            simp [hf.1, hf.2, unitChord_zero, unitChord_one]
          · exact ((isClosed_eq (continuous_eval_const unitTimeZero) continuous_const).inter
              (isClosed_eq (continuous_eval_const unitTimeOne) continuous_const)).measurableSet
        exact hEval.quasiMeasurePreserving.ae h0
      have hAll : ∀ᵐ q ∂independentUnitBridges xO yO,
          ∀ j : Fin (N + 1), q j unitTimeZero = xO j ∧ q j unitTimeOne = yO j := ae_all_iff.mpr hEach
      rw [freeOrderedBridgeMeasure]
      have hRes := ae_restrict_of_ae (s := freeBridgeOrdered (N + 1)) hAll
      rw [ae_iff] at hRes ⊢
      rw [Measure.smul_apply, smul_eq_mul, hRes, mul_zero]
    have hSubAE : ∀ᵐ q ∂freeOrderedBridgeMeasure xO yO,
        q ∈ scaleBridgeFamily (Real.sqrt d) ⁻¹' Bad →
        q ∈ {q : Block N | ∃ (j : Fin (N + 1)) (v : UnitTime),
          R * w v + ε₀ < |q j v - unitChord (xO j) (yO j) v|} := by
      filter_upwards [hEndAE] with q hq hIn
      rcases hIn with ⟨j, v, hv⟩
      refine ⟨j, v, ?_⟩
      simp only [scaleBridgeFamily, ContinuousMap.smul_apply, smul_eq_mul, (hq j).1, (hq j).2] at hv
      have hPull : Real.sqrt d * q j v - unitChord (Real.sqrt d * xO j) (Real.sqrt d * yO j) v =
          Real.sqrt d * (q j v - unitChord (xO j) (yO j) v) := by
        simp only [unitChord_apply]; ring
      rw [hPull, abs_mul, abs_of_pos hc] at hv
      exact (mul_lt_mul_iff_right₀ hc).mp hv
    exact (measure_mono_ae hSubAE).trans (freeBridge_allRanks_holder_endpoints hxO' hyO' hu hε₀)
  refine (lintegral_mono_ae hPt).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

end

end AggarwalHuang

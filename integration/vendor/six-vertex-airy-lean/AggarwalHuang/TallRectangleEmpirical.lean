import AggarwalHuang.TallRectangleQuantiles

/-!
# From the Lévy tail bounds to rank bounds in Section 16.3

The atom mass is `1/k`, whereas the bridges number `N`.
A horizontal and vertical Lévy error of `θ⁶/2` is absorbed by shifting
the discrete ranks by `floor (θ⁶ k)` and using the actual integer ranks.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- Right-tail counts for the finite measure with mass `1/k` per curve. -/
def tallEmpiricalTail {N : ℕ} (k : ℕ) (x : Fin N → ℝ) (z : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun j => z ≤ x j).card:ℝ)/k

/-- The inverse of an inclusive right-tail function. -/
def upperTailQuantile (T : ℝ → ℝ) (r : ℝ) : ℝ := sSup {z : ℝ | r ≤ T z}

private theorem fin_prefix_card {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun j : Fin N => j.val < m).card = m := by
  let e : Fin m ↪ Fin N := Fin.castLEEmb hm
  have hEq : (Finset.univ.filter fun j : Fin N => j.val < m) =
      (Finset.univ : Finset (Fin m)).map e := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val,hj⟩,Fin.ext rfl⟩
    · rintro ⟨q,rfl⟩
      exact q.isLt
  rw [hEq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem tallEmpiricalTail_lower {N k : ℕ} {x : Fin N → ℝ} (hX : Antitone x)
    (j : Fin N) {z : ℝ} (hz : z ≤ x j) :
    ((j.val:ℝ)+1)/k ≤ tallEmpiricalTail k x z := by
  classical
  have hSub : (Finset.univ.filter fun i : Fin N => i.val < j.val+1) ⊆
      (Finset.univ.filter fun i : Fin N => z ≤ x i) := by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.trans (hX (show i ≤ j by omega))⟩
  have hCard := Finset.card_le_card hSub
  rw [fin_prefix_card j.isLt] at hCard
  have hReal : ((j.val:ℝ)+1) ≤ ((Finset.univ.filter fun i : Fin N => z ≤ x i).card:ℝ) := by
    exact_mod_cast hCard
  exact div_le_div_of_nonneg_right hReal (Nat.cast_nonneg k)

theorem tallEmpiricalTail_upper {N k : ℕ} {x : Fin N → ℝ} (hX : Antitone x)
    (j : Fin N) {z : ℝ} (hz : x j < z) :
    tallEmpiricalTail k x z ≤ (j.val:ℝ)/k := by
  classical
  have hSub : (Finset.univ.filter fun i : Fin N => z ≤ x i) ⊆
      (Finset.univ.filter fun i : Fin N => i.val < j.val) := by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra! hj
    exact hz.not_ge (hh.trans (hX (show j ≤ i from hj)))
  have hCard := Finset.card_le_card hSub
  rw [fin_prefix_card j.isLt.le] at hCard
  exact div_le_div_of_nonneg_right (by exact_mod_cast hCard) (Nat.cast_nonneg k)

/-- The two sides of the Lévy comparison at a specified distance. -/
def TallTailClose {N : ℕ} (k : ℕ) (x : Fin N → ℝ) (T : ℝ → ℝ) (η : ℝ) : Prop :=
  ∀ z : ℝ, tallEmpiricalTail k x (z+η) - η ≤ T z ∧
    T z ≤ tallEmpiricalTail k x (z-η) + η

/-- A quantitative conversion of the Lévy comparison into (16.36),
using the inclusive tails of the continuum and empirical measures. -/
theorem upperTailQuantile_of_tallTailClose_of_bddAbove {N k : ℕ} {x : Fin N → ℝ} {T : ℝ → ℝ}
    {ε : ℝ} (hk : 0 < k) (hLarge : 2 ≤ ε*(k:ℝ))
    (hX : Antitone x) (hClose : TallTailClose k x T (ε/2))
    (hBounded : ∀ i : Fin N, BddAbove {z : ℝ | tallRectangleRank k i.val ≤ T z}) :
    let d := ⌊ε*(k:ℝ)⌋₊
    ∀ (i : Fin N) (hi : i.val+d < N),
      x ⟨i.val+d,hi⟩ - ε/2 ≤ upperTailQuantile T (tallRectangleRank k i.val) ∧
      (∀ hd : d ≤ i.val,
        upperTailQuantile T (tallRectangleRank k i.val) ≤ x ⟨i.val-d,by omega⟩ + ε/2) := by
  dsimp only
  let d := ⌊ε*(k:ℝ)⌋₊
  intro i hi
  let r := tallRectangleRank k i.val
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (by linarith only [hLarge]) hk'
  have hd := Nat.lt_floor_add_one (ε*(k:ℝ))
  have hd₁ : ε*(k:ℝ)/2 ≤ (d:ℝ) := by linarith only [hd,hLarge]
  have hBdd := hBounded i
  let j : Fin N := ⟨i.val+d,hi⟩
  have hz : r ≤ T (x j - ε/2) := by
    have hT := (hClose (x j - ε/2)).1
    rw [sub_add_cancel] at hT
    have hEmp := tallEmpiricalTail_lower (k := k) hX j le_rfl
    have hStep : ε/2 ≤ (d:ℝ)/k := by
      apply (le_div_iff₀ hk').mpr
      linarith only [hd₁]
    have hEq : ((j.val:ℝ)+1)/(k:ℝ) = r + (d:ℝ)/k := by
      unfold j r tallRectangleRank
      push_cast
      ring
    rw [hEq] at hEmp
    linarith only [hT,hEmp,hStep]
  have hLo : x j - ε/2 ≤ upperTailQuantile T r := le_csSup hBdd hz
  · refine ⟨hLo,?_⟩
    intro hdi
    let q : Fin N := ⟨i.val-d,by omega⟩
    apply csSup_le ⟨x j - ε/2,hz⟩
    intro z hz'
    by_contra! hZ
    have hXq : x q < z-ε/2 := by linarith only [hZ,hε]
    have hEmp := tallEmpiricalTail_upper (k := k) hX q hXq
    have hT := (hClose z).2
    have hq : ((q.val:ℝ)) + (d:ℝ) = (i.val:ℝ) := by
      unfold q
      dsimp only
      rw [Nat.cast_sub hdi,sub_add_cancel]
    have hStep : ε/2 < ((d:ℝ)+1)/k := by
      apply (lt_div_iff₀ hk').mpr
      linarith only [hd,mul_nonneg hε hk'.le]
    have hEq : (q.val:ℝ)/k + ((d:ℝ)+1)/k = r := by
      unfold r tallRectangleRank
      rw [← add_div]
      congr 1
      linarith only [hq]
    change r ≤ T z at hz'
    linarith only [hEmp,hT,hStep,hEq,hz']

theorem upperTailQuantile_of_tallTailClose {N k : ℕ} {x : Fin N → ℝ} {T : ℝ → ℝ}
    {ε : ℝ} (hk : 0 < k) (hLarge : 2 ≤ ε*(k:ℝ))
    (hX : Antitone x) (hClose : TallTailClose k x T (ε/2))
    (hSupports : ∀ i : Fin N, let r := tallRectangleRank k i.val
      ({z : ℝ | r ≤ T z}).Nonempty ∧ BddAbove {z : ℝ | r ≤ T z}) :
    let d := ⌊ε*(k:ℝ)⌋₊
    ∀ (i : Fin N) (hi : i.val+d < N),
      x ⟨i.val+d,hi⟩ - ε/2 ≤ upperTailQuantile T (tallRectangleRank k i.val) ∧
      (∀ hd : d ≤ i.val,
        upperTailQuantile T (tallRectangleRank k i.val) ≤ x ⟨i.val-d,by omega⟩ + ε/2) :=
  upperTailQuantile_of_tallTailClose_of_bddAbove hk hLarge hX hClose (fun i => (hSupports i).2)

/-- The atomic empirical measure that has mass `1/k` per coordinate. -/
def tallEmpiricalMeasure {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : Measure ℝ :=
  ((k : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (x j)

theorem tallEmpiricalMeasure_tail {N : ℕ} (k : ℕ) (x : Fin N → ℝ) (z : ℝ) :
    (tallEmpiricalMeasure k x).real (Ici z) = tallEmpiricalTail k x z := by
  classical
  rw [tallEmpiricalMeasure,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ← Measure.sum_fintype, Measure.sum_apply _ measurableSet_Ici, tsum_fintype]
  simp only [Measure.dirac_apply,Set.indicator_apply,Pi.one_apply,mem_Ici]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  unfold tallEmpiricalTail
  rw [div_eq_mul_inv,mul_comm]

/-- Definition 8.4 of the paper at a fixed time. -/
def invertedHeight (ν : Measure ℝ) (y : ℝ) : ℝ :=
  if y = 0 then sInf {x : ℝ | ν.real (Ici x) = 0}
  else upperTailQuantile (fun x => ν.real (Ici x)) y

theorem invertedHeight_of_pos (ν : Measure ℝ) {y : ℝ} (hy : 0 < y) :
    invertedHeight ν y = upperTailQuantile (fun x => ν.real (Ici x)) y := by
  simp [invertedHeight,hy.ne']

theorem upperTailQuantile_levels_of_compact_support {ν : Measure ℝ} {a b y : ℝ}
    (hν : ν (Icc a b)ᶜ = 0) (hy : 0 < y) (hY : y ≤ ν.real univ) :
    ({z : ℝ | y ≤ ν.real (Ici z)}).Nonempty ∧ BddAbove {z : ℝ | y ≤ ν.real (Ici z)} := by
  constructor
  · have hNull : ν (Ici a)ᶜ = 0 := measure_mono_null
      (compl_subset_compl.mpr (show Icc a b ⊆ Ici a from fun _ h => h.1)) hν
    have hEq : ν (Ici a) = ν univ := measure_of_measure_compl_eq_zero hNull
    exact ⟨a,by change y ≤ ν.real (Ici a); unfold Measure.real; rw [hEq]; exact hY⟩
  · refine ⟨b,fun z hz => ?_⟩
    by_contra! hZ
    have hSub : Ici z ⊆ (Icc a b)ᶜ := by
      intro w hw hw'
      exact (not_le.mpr (hZ.trans_le hw)) hw'.2
    have hNull : ν (Ici z) = 0 := measure_mono_null hSub hν
    change y ≤ ν.real (Ici z) at hz
    rw [measureReal_def,hNull,ENNReal.toReal_zero] at hz
    exact hy.not_ge hz

/-- For every finite measure, its inclusive right tail tends to zero
along nonnegative integer heights. -/
theorem tendsto_measureReal_Ici_nat_atTop_zero {ν : Measure ℝ} (hν : ν univ ≠ ∞) :
    Tendsto (fun m : ℕ => ν.real (Ici (m:ℝ))) atTop (𝓝 0) := by
  have hF : (⋂ m : ℕ, Ici (m:ℝ)) = ∅ := by
    ext z
    simp only [mem_iInter,mem_Ici,mem_empty_iff_false,iff_false]
    intro h
    obtain ⟨m,hm⟩ := exists_nat_gt z
    exact hm.not_ge (h m)
  have hM := tendsto_measure_iInter_atTop (μ := ν) (s := fun m : ℕ => Ici (m:ℝ))
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ h => Ici_subset_Ici.mpr (Nat.cast_le.mpr h)) ⟨0,
      ne_top_of_le_ne_top hν (measure_mono (subset_univ _))⟩
  rw [hF,measure_empty] at hM
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hM

theorem bddAbove_upperTailQuantile_level {ν : Measure ℝ} (hν : ν univ ≠ ∞)
    {r : ℝ} (hr : 0 < r) : BddAbove {z : ℝ | r ≤ ν.real (Ici z)} := by
  obtain ⟨m,hm⟩ := ((tendsto_measureReal_Ici_nat_atTop_zero hν).eventually_lt_const hr).exists
  refine ⟨(m:ℝ),fun z hz => ?_⟩
  by_contra! h
  have hFin : ν (Ici (m:ℝ)) ≠ ∞ := ne_top_of_le_ne_top hν (measure_mono (subset_univ _))
  change r ≤ ν.real (Ici z) at hz
  exact hz.not_gt
    ((measureReal_mono (Ici_subset_Ici.mpr h.le) hFin).trans_lt hm)

/-- Applying the two different couplings of Theorem 12.4 to the two
sides of (16.36) gives (16.40). Here bridge coordinates have the
factor `(2 k^(2/3))⁻¹` from (16.28). -/
theorem tallRectangleQuantileBounds_of_empiricalCouplings
    {k M N : ℕ} {θ e : ℝ} {X : Ensemble} {ν : ℝ → Measure ℝ}
    {Y Z : ℝ → Fin N → ℝ}
    (hk : 0 < k) (hMN : M ≤ N) (hLarge : 2 ≤ θ^6*(k:ℝ))
    (hFinite : ∀ t ∈ Icc (-2:ℝ) 2, ν ((t+2)/4) univ ≠ ∞)
    (hY : ∀ t ∈ Icc (-2:ℝ) 2, Antitone (Y t))
    (hZ : ∀ t ∈ Icc (-2:ℝ) 2, Antitone (Z t))
    (hTailY : ∀ t ∈ Icc (-2:ℝ) 2,
      TallTailClose k (Y t) (fun x => (ν ((t+2)/4)).real (Ici x)) (θ^6/2))
    (hTailZ : ∀ t ∈ Icc (-2:ℝ) 2,
      TallTailClose k (Z t) (fun x => (ν ((t+2)/4)).real (Ici x)) (θ^6/2))
    (hYOrder : ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
      X i.val (t*onScaleTime k)/onScaleTime k^2 ≤ 2*Y t i + e)
    (hZOrder : ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
      2*Z t i ≤ X i.val (t*onScaleTime k)/onScaleTime k^2) :
    TallRectangleQuantileBounds X (fun t y => 2*invertedHeight (ν ((t+2)/4)) y) k M θ e := by
  let d := ⌊θ^6*(k:ℝ)⌋₊
  intro i hi t ht
  let j : Fin N := ⟨i,by omega⟩
  have hD : i+d < N := hi.trans_le hMN
  have hD' : j.val+d < N := hD
  let V := ν ((t+2)/4)
  have hPos (i : Fin N) : 0 < tallRectangleRank k i.val := by
    unfold tallRectangleRank
    positivity
  have hLevel (i : Fin N) :
        BddAbove {z : ℝ | tallRectangleRank k i.val ≤ V.real (Ici z)} := by
    exact bddAbove_upperTailQuantile_level (hFinite t ht) (hPos i)
  have hY' := upperTailQuantile_of_tallTailClose_of_bddAbove hk hLarge
    (hY t ht) (hTailY t ht) hLevel j hD'
  have hZ' := upperTailQuantile_of_tallTailClose_of_bddAbove hk hLarge
    (hZ t ht) (hTailZ t ht) hLevel j hD'
  dsimp only
  rw [invertedHeight_of_pos _ (show 0 < tallRectangleRank k i from hPos j)]
  refine ⟨?_,fun hd => ?_⟩
  · have hh := hYOrder t ht ⟨i+d,hD⟩ hi
    linarith only [hY'.1,hh]
  · have hm : i-d < M := by omega
    have hh := hZOrder t ht ⟨i-d,hm.trans_le hMN⟩ hm
    linarith only [hZ'.2 hd,hh]

end

end AggarwalHuang

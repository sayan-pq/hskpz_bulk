import AggarwalHuang.TallRectangleEmpirical

/-!
# Discrete endpoint ranks and the continuum class in Definition 16.2

The empirical mass is `1/k` per path, so the quantile at a positive
rank is precisely the ceiling of that rank times `k`. At rank zero
the inverse height is the top support point as in Definition 8.4.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem tallEmpiricalMeasure_total {N : ℕ} (k : ℕ) (x : Fin N → ℝ) :
    (tallEmpiricalMeasure k x).real univ = (N:ℝ)/k := by
  rw [tallEmpiricalMeasure,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.dirac_apply,Set.indicator_apply,mem_univ,if_true,Pi.one_apply,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    div_eq_mul_inv,mul_comm]

theorem tallEmpiricalMeasure_supported {N k : ℕ} {x : Fin N → ℝ} {a b : ℝ}
    (hx : ∀ i, x i ∈ Icc a b) : tallEmpiricalMeasure k x (Icc a b)ᶜ = 0 := by
  rw [tallEmpiricalMeasure,Measure.smul_apply,smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ measurableSet_Icc.compl, tsum_fintype]
  have hOutside (i : Fin N) : x i ∉ (Icc a b)ᶜ := fun h => h (hx i)
  simp only [Measure.dirac_apply,Set.indicator_apply,hOutside,if_false,Finset.sum_const_zero,mul_zero]

theorem invertedHeight_tallEmpiricalMeasure_top {N k : ℕ} {x : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hx : Antitone x) :
    invertedHeight (tallEmpiricalMeasure k x) 0 = x ⟨0,hN⟩ := by
  let j : Fin N := ⟨0,hN⟩
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : {z | (tallEmpiricalMeasure k x).real (Ici z) = 0} = Ioi (x j) := by
    ext z
    simp only [mem_setOf_eq,tallEmpiricalMeasure_tail,mem_Ioi]
    constructor
    · intro hz
      by_contra! h
      have hLow := tallEmpiricalTail_lower (k := k) hx j h
      rw [hz] at hLow
      have hPos : 0 < ((j.val:ℝ)+1)/(k:ℝ) := by positivity
      exact hPos.not_ge hLow
    · intro hz
      have hh := tallEmpiricalTail_upper (k := k) hx j hz
      have h₀ : 0 ≤ tallEmpiricalTail k x z := by unfold tallEmpiricalTail; positivity
      exact le_antisymm (by simpa [j] using hh) h₀
  rw [invertedHeight,if_pos rfl,he,csInf_Ioi]

theorem invertedHeight_tallEmpiricalMeasure_positive {N k : ℕ} {x : Fin N → ℝ}
    (hk : 0 < k) (hx : Antitone x) {r : ℝ}
    (hr : 0 < r) (hUpper : r ≤ (N:ℝ)/k) :
    ∃ i : Fin N, i.val+1 = ⌈r*(k:ℝ)⌉₊ ∧
      invertedHeight (tallEmpiricalMeasure k x) r = x i := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let m := ⌈r*(k:ℝ)⌉₊
  have hm0 : 0 < m := Nat.ceil_pos.mpr (mul_pos hr hk')
  have hmN : m ≤ N := Nat.ceil_le.mpr ((le_div_iff₀ hk').mp hUpper)
  let i : Fin N := ⟨m-1,by omega⟩
  have hI : i.val+1 = m := Nat.sub_add_cancel hm0
  have hLo : r ≤ tallEmpiricalTail k x (x i) := by
    refine ((le_div_iff₀ hk').mpr ?_).trans (tallEmpiricalTail_lower hx i le_rfl)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hI.ge)
  have hI' : (i.val:ℝ)/k < r := by
    apply (div_lt_iff₀ hk').mpr
    exact Nat.lt_ceil.mp (by dsimp [i]; omega : i.val < m)
  let S : Set ℝ := {z | r ≤ (tallEmpiricalMeasure k x).real (Ici z)}
  have hS₀ : x i ∈ S := by
    change r ≤ (tallEmpiricalMeasure k x).real (Ici (x i))
    rw [tallEmpiricalMeasure_tail]
    exact hLo
  have hS₁ (z : ℝ) (hz : z ∈ S) : z ≤ x i := by
    by_contra! hh
    have hT := tallEmpiricalTail_upper (k := k) hx i hh
    change r ≤ (tallEmpiricalMeasure k x).real (Ici z) at hz
    rw [tallEmpiricalMeasure_tail] at hz
    exact (hI'.not_ge (hz.trans hT))
  refine ⟨i,hI,?_⟩
  rw [invertedHeight_of_pos _ hr]
  exact le_antisymm (csSup_le ⟨x i,hS₀⟩ hS₁) (le_csSup ⟨x i,fun z hz => hS₁ z hz⟩ hS₀)

/-- A rank within one atom of the continuum rank. The formula also
covers rank zero, where the upper support point is used. -/
theorem invertedHeight_tallEmpiricalMeasure_rank {N k : ℕ} {x : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hx : Antitone x) {r : ℝ}
    (hr : r ∈ Icc 0 ((N:ℝ)/k)) :
    ∃ i : Fin N, i.val+1 = max 1 ⌈r*(k:ℝ)⌉₊ ∧
      r ≤ tallRectangleRank k i.val ∧ tallRectangleRank k i.val ≤ r+1/(k:ℝ) ∧
      invertedHeight (tallEmpiricalMeasure k x) r = x i := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain rfl | hr0 := hr.1.eq_or_lt
  · refine ⟨⟨0,hN⟩,by simp,?_,?_,invertedHeight_tallEmpiricalMeasure_top hk hN hx⟩
    · exact div_nonneg (by norm_num) hk'.le
    · simp [tallRectangleRank]
  obtain ⟨i,hI,hX⟩ := invertedHeight_tallEmpiricalMeasure_positive hk hx hr0 hr.2
  have hC : 1 ≤ ⌈r*(k:ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hr0 hk')
  refine ⟨i,by rw [max_eq_right hC]; exact hI,?_,?_,hX⟩
  · apply (le_div_iff₀ hk').mpr
    have hc := Nat.le_ceil (r*(k:ℝ))
    exact hc.trans (by exact_mod_cast hI.ge)
  · apply (div_le_iff₀ hk').mpr
    rw [add_mul,div_mul_cancel₀ _ hk'.ne']
    have hc := (Nat.ceil_lt_add_one (mul_nonneg hr0.le hk'.le)).le
    exact (by exact_mod_cast hI.le : ((i:ℝ)+1) ≤ (⌈r*(k:ℝ)⌉₊:ℝ)).trans hc

/-- Definition 16.2, using Definition 8.4 to specify the upper support
point at rank zero. -/
def TallRectangleLimitClass (L U κ : ℝ) (ν : Measure ℝ) : Prop :=
  ν.real univ = L^(3/2:ℝ) ∧
  ν (Icc (-U*L) U)ᶜ = 0 ∧
  (∀ x ≤ -1, ν.real (Ici x) ≤ U*|x|^(3/2:ℝ)) ∧
  ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ L^(3/2:ℝ) →
    invertedHeight ν r - invertedHeight ν s ≤ U*(s^(2/3:ℝ)-r^(2/3:ℝ)) + κ

private theorem tallEndpoint_tailEnvelope
    {N k : ℕ} {B z : ℝ} {x : Fin N → ℝ} (hk : 0 < k) (hB : 1 ≤ B) (hz : z ≤ -1)
    (hOrder : Antitone x)
    (hUpper : ∀ i : Fin N, x i ≤ (B-B⁻¹*(tallRectangleRank k i.val)^(2/3:ℝ))/2) :
    tallEmpiricalTail k x z ≤ (10*B^3)*|z|^(3/2:ℝ) := by
  classical
  let m := (Finset.univ.filter fun i : Fin N => z ≤ x i).card
  have hmN : m ≤ N := by
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin N => z ≤ x i) Finset.univ)
    simpa [m] using h
  have hT : tallEmpiricalTail k x z = (m:ℝ)/k := rfl
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hm : m = 0
  · rw [hT,hm]
    norm_num
    positivity
  let j : Fin N := ⟨m-1,by omega⟩
  have hj : j.val+1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
  have hzj : z ≤ x j := by
    by_contra! h
    have hh := tallEmpiricalTail_upper (k := k) hOrder j h
    rw [hT] at hh
    have hmj := (div_le_div_iff_of_pos_right hk').mp hh
    have hn : m ≤ j.val := by exact_mod_cast hmj
    omega
  let r := tallRectangleRank k j.val
  have hr : 0 ≤ r := by unfold r tallRectangleRank; positivity
  have hR : r^(2/3:ℝ) ≤ B*(B+2*|z|) := by
    have hu := hzj.trans (hUpper j)
    change z ≤ (B-B⁻¹*r^(2/3:ℝ))/2 at hu
    have hu' : B⁻¹*r^(2/3:ℝ) ≤ B+2*|z| := by
      rw [abs_of_nonpos (by linarith only [hz])]
      linarith only [hu]
    have hv := mul_le_mul_of_nonneg_left hu' hB0.le
    rw [← mul_assoc,mul_inv_cancel₀ hB0.ne',one_mul] at hv
    exact hv
  have hz1 : 1 ≤ |z| := by rw [abs_of_nonpos (by linarith only [hz])]; linarith only [hz]
  have hR' : r^(2/3:ℝ) ≤ 3*B^2*|z| := by
    have h1 := mul_nonneg (sub_nonneg.mpr hz1) (sq_nonneg B)
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hB) hB0.le) (abs_nonneg z)
    nlinarith only [hR,h1,h2]
  have hP := Real.rpow_le_rpow (Real.rpow_nonneg hr _) hR' (by norm_num : (0:ℝ)≤3/2)
  rw [← Real.rpow_mul hr, show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one,
    Real.mul_rpow (by positivity) (abs_nonneg z), Real.mul_rpow (by norm_num) (sq_nonneg B),
    ← Real.rpow_natCast B 2,← Real.rpow_mul hB0.le,Nat.cast_ofNat,
    show (2:ℝ)*(3/2)=3 by norm_num,Real.rpow_ofNat] at hP
  have hThree : (3:ℝ)^(3/2:ℝ) ≤ 10 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
      (by norm_num : (3/2:ℝ)≤2)
    rw [Real.rpow_two] at h
    exact h.trans (by norm_num)
  have he : tallEmpiricalTail k x z = r := by
    rw [hT]
    unfold r tallRectangleRank
    rw [← Nat.cast_one,← Nat.cast_add,hj]
  rw [he]
  exact hP.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hThree (by positivity)) (Real.rpow_nonneg (abs_nonneg z) _))

/-- The empirical endpoints satisfy Definition 16.2 at the constant
`10 B³` of Proposition 16.3. The rank rounding contributes exactly
`(B/2) k⁻²/³` to the horizontal-spacing error. -/
theorem tallEmpiricalMeasure_mem_tallRectangleLimitClass
    {N k : ℕ} {L B e : ℝ} {x : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hMass : (N:ℝ)/k = L^(3/2:ℝ)) (hOrder : Antitone x)
    (hLocation : ∀ i : Fin N,
      x i ∈ Icc (-B*((tallRectangleRank k i.val)^(2/3:ℝ)+1)/2)
        ((B-B⁻¹*(tallRectangleRank k i.val)^(2/3:ℝ))/2))
    (hGap : ∀ i j : Fin N, i ≤ j →
      x i-x j ≤ (B/2)*((tallRectangleRank k j.val)^(2/3:ℝ)-
        (tallRectangleRank k i.val)^(2/3:ℝ)) + e) :
    TallRectangleLimitClass L (10*B^3) ((B/2)*(1/(k:ℝ))^(2/3:ℝ)+e)
      (tallEmpiricalMeasure k x) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hBC : B ≤ 10*B^3 := by
    nlinarith only [mul_nonneg hB0.le (sub_nonneg.mpr hB),
      mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB)]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hRank0 (i : Fin N) : 0 ≤ tallRectangleRank k i.val := by unfold tallRectangleRank; positivity
  refine ⟨(tallEmpiricalMeasure_total _ _).trans hMass,?_,?_,?_⟩
  · apply tallEmpiricalMeasure_supported
    intro i
    have hMax : tallRectangleRank k i.val ≤ L^(3/2:ℝ) := by
      rw [← hMass]
      unfold tallRectangleRank
      apply div_le_div_of_nonneg_right _ hk'.le
      exact_mod_cast (show i.val+1 ≤ N from i.isLt)
    have hr : (tallRectangleRank k i.val)^(2/3:ℝ) ≤ L := by
      have hh := Real.rpow_le_rpow (hRank0 i) hMax (by norm_num : (0:ℝ) ≤ 2/3)
      rw [← Real.rpow_mul hL0.le,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one] at hh
      exact hh
    refine ⟨?_,?_⟩
    · have hl := (hLocation i).1
      have h1 := mul_le_mul_of_nonneg_left (show (tallRectangleRank k i.val)^(2/3:ℝ)+1 ≤ 2*L
        from by linarith only [hr,hL]) hB0.le
      have h2 := mul_le_mul_of_nonneg_right hBC hL0.le
      linarith only [hl,h1,h2]
    · have hu := (hLocation i).2
      have hh := mul_nonneg (inv_nonneg.mpr hB0.le) (Real.rpow_nonneg (hRank0 i) (2/3:ℝ))
      linarith only [hu,hh,hBC,hB0]
  · intro z hz
    rw [tallEmpiricalMeasure_tail]
    exact tallEndpoint_tailEnvelope hk hB hz hOrder fun i => (hLocation i).2
  intro r s hr hrs hs
  obtain ⟨i,hi,hri,_,hxi⟩ := invertedHeight_tallEmpiricalMeasure_rank hk hN hOrder
    (r := r) ⟨hr,hrs.trans (hs.trans_eq hMass.symm)⟩
  obtain ⟨j,hj,hsj,hsj',hxj⟩ := invertedHeight_tallEmpiricalMeasure_rank hk hN hOrder
    (r := s) ⟨hr.trans hrs,hs.trans_eq hMass.symm⟩
  have hij : i ≤ j := by
    have hh := max_le_max (show (1:ℕ) ≤ 1 from le_rfl)
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hrs hk'.le))
    rw [← hi,← hj] at hh
    exact Nat.le_of_add_le_add_right hh
  have hLower := Real.rpow_le_rpow hr hri (by norm_num : (0:ℝ)≤2/3)
  have hUpper := Real.rpow_le_rpow (hRank0 j) hsj' (by norm_num : (0:ℝ)≤2/3)
  have hUpper' : (s+1/(k:ℝ))^(2/3:ℝ) ≤ s^(2/3:ℝ)+(1/(k:ℝ))^(2/3:ℝ) :=
    NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_add_rpow ⟨s,hr.trans hrs⟩
      ⟨1/(k:ℝ),by positivity⟩ (by norm_num) (by norm_num))
  have hPow := Real.rpow_le_rpow hr hrs (by norm_num : (0:ℝ)≤2/3)
  have hBound := mul_le_mul_of_nonneg_right
    (show B/2 ≤ 10*B^3 by linarith only [hB0,hBC]) (sub_nonneg.mpr hPow)
  rw [hxi,hxj]
  have hGap' := hGap i j hij
  have hDiff := mul_le_mul_of_nonneg_left (sub_le_sub (hUpper.trans hUpper') hLower)
    (by positivity : 0 ≤ B/2)
  nlinarith only [hGap',hDiff,hBound]

/-- The discrete endpoint condition (16.11), in physical coordinates. -/
def TallRectangleEndpointData {N : ℕ} (k : ℕ) (B : ℝ) (a : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, a i ∈ tallRectangleLocation k i.val B) ∧
  ∀ i j : Fin N, i ≤ j → a i-a j ≤ B*(onScaleRankHeight j.val-onScaleRankHeight i.val) +
    (Real.log (N:ℝ))^30*onScaleInverseRank i.val

theorem tallEmpiricalMeasure_mem_limitClass_of_endpointData
    {N k : ℕ} {L B : ℝ} {a : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hMass : (N:ℝ) = L^(3/2:ℝ)*(k:ℝ))
    (hOrder : Antitone a) (hData : TallRectangleEndpointData k B a) :
    TallRectangleLimitClass L (10*B^3)
      ((B/2)*(1/(k:ℝ))^(2/3:ℝ) + (Real.log (N:ℝ))^30/(2*onScaleTime k^2))
      (tallEmpiricalMeasure k (fun i => a i/(2*onScaleTime k^2))) := by
  let D := 2*onScaleTime k^2
  let x (i : Fin N) := a i/D
  have hD : 0 < D := mul_pos (by norm_num) (sq_pos_of_pos (onScaleTime_pos hk))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine tallEmpiricalMeasure_mem_tallRectangleLimitClass hk hN hL hB
    ((div_eq_iff hk'.ne').mpr hMass)
    (fun i j hij => div_le_div_of_nonneg_right (hOrder hij) hD.le) ?_ ?_
  · intro i
    have hR := tallRectangleRank_power hk i.val
    obtain ⟨hl,hu⟩ := hData.1 i
    change -B*onScaleRankHeight i.val-B*onScaleTime k^2 ≤ a i at hl
    change a i ≤ B*onScaleTime k^2-B⁻¹*onScaleRankHeight i.val at hu
    constructor
    · apply (le_div_iff₀ hD).mpr
      dsimp [D]
      rw [← hR] at hl
      ring_nf at hl ⊢
      exact hl
    · apply (div_le_iff₀ hD).mpr
      dsimp [D]
      rw [← hR] at hu
      ring_nf at hu ⊢
      exact hu
  · intro i j hij
    have h := hData.2 i j hij
    have hI : onScaleInverseRank i.val ≤ 1 := by
      unfold onScaleInverseRank
      have hbase : (1:ℝ) ≤ (i.val:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (by norm_num) hbase
        (by norm_num : -(1/3:ℝ)≤0)
    have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show (1:ℕ) ≤ N from hN)
    have hLog := mul_le_of_le_one_right (pow_nonneg (Real.log_nonneg hN1) 30) hI
    change a i/D - a j/D ≤ _
    rw [← sub_div]
    apply (div_le_iff₀ hD).mpr
    rw [← tallRectangleRank_power hk j.val,← tallRectangleRank_power hk i.val] at h
    have hEq : (Real.log (N:ℝ))^30/(2*onScaleTime k^2)*D = (Real.log (N:ℝ))^30 :=
      div_mul_cancel₀ _ hD.ne'
    rw [add_mul,hEq]
    dsimp [D]
    nlinarith only [h,hLog]

/-- A decreasing sequence of compact classes converges uniformly
toward its intersection. This is the compactness argument in
Corollary 16.5. -/
theorem eventually_close_to_compact_intersection
    {α : Type*} [PseudoMetricSpace α] {P : ℕ → Set α}
    (hMono : Antitone P) (hClosed : ∀ n, IsClosed (P n))
    (hCompact : IsCompact (P 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ P n, ∃ y ∈ ⋂ n, P n, dist x y < ε := by
  let D : Set α := {x | ∀ y ∈ ⋂ n, P n, ε ≤ dist x y}
  have hD : IsClosed D := by
    have hEq : D = ⋂ y : ⋂ n, P n, {x : α | ε ≤ dist x y.val} := by
      ext x
      simp [D]
    rw [hEq]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  suffices h : ∃ n, ∀ x ∈ P n, ∃ y ∈ ⋂ n, P n, dist x y < ε by
    obtain ⟨n,hn⟩ := h
    exact (eventually_ge_atTop n).mono fun m hm x hx => hn x (hMono hm hx)
  by_contra! h
  let Q (n : ℕ) := P n ∩ D
  have hNon (n : ℕ) : (Q n).Nonempty := by
    obtain ⟨x,hx,hBad⟩ := h n
    exact ⟨x,hx,hBad⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Q
    (fun n => inter_subset_inter_left _ (hMono (Nat.le_succ n))) hNon
    (hCompact.inter_right hD) (fun n => (hClosed n).inter hD)
  have hGood : x ∈ ⋂ n, P n := mem_iInter.mpr fun n => (mem_iInter.mp hx n).1
  have hBad := (mem_iInter.mp hx 0).2
  have h := hBad x hGood
  rw [dist_self] at h
  exact hε.not_ge h

end

end AggarwalHuang

import AggarwalHuang.TallRectangleDensityRegularity
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Quantile separation for a bounded density

The estimate converts the density approximation in (14.1) to the
regularity of the initial heights used in (11.32) and Lemma 4.25.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.LineEnsemble
open scoped Topology ENNReal NNReal

noncomputable section

theorem boundedDensity_tail_sub_le
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x))) {D : ℝ}
    (hD : 0 ≤ D) (hρ : ∀ x, ρ x ≤ D) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Ici a)-μ.real (Ici b) ≤ D*(b-a) := by
  have hI : Ici a \ Ici b = Ico a b := by ext x; simp
  have hIncl := (Ici_subset_Ici.mpr hab : Ici b ⊆ Ici a)
  have hDiff : μ.real (Ici a)-μ.real (Ici b) = μ.real (Ico a b) := by
    simp only [measureReal_def]
    rw [← hI,measure_diff hIncl measurableSet_Ici.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hIncl) (measure_ne_top _ _)]
  rw [hDiff]
  have h : μ (Ico a b) ≤ ENNReal.ofReal (D*(b-a)) := by
    rw [hμ,withDensity_apply _ measurableSet_Ico]
    refine (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hρ x))).trans_eq ?_
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ico,← ENNReal.ofReal_mul hD]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hD (sub_nonneg.mpr hab)))

theorem boundedDensity_tail_continuous
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x))) {D : ℝ}
    (hD : 0 ≤ D) (hρ : ∀ x, ρ x ≤ D) :
    Continuous (fun t => μ.real (Ici t)) := by
  let L : ℝ≥0 := ⟨D,hD⟩
  have hLip : LipschitzWith L (fun t => μ.real (Ici t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hAux (s t : ℝ) (h : s ≤ t) :
        dist (μ.real (Ici s)) (μ.real (Ici t)) ≤ D*dist s t := by
      have hm := measureReal_mono (μ := μ) (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact boundedDensity_tail_sub_le hμ hD hρ h
    rcases le_total a b with h | h
    · exact hAux _ _ h
    · change dist _ _ ≤ D * dist a b
      simpa only [dist_comm] using hAux b a h
  exact hLip.continuous

theorem upperTailQuantile_attains_level {T : ℝ → ℝ} (h : Continuous T) {z : ℝ}
    (hNonempty : ({x : ℝ | z ≤ T x}).Nonempty) (hBounded : BddAbove {x : ℝ | z ≤ T x}) :
    T (upperTailQuantile T z) = z := by
  let q := upperTailQuantile T z
  have hQ : z ≤ T q := (isClosed_le continuous_const h).csSup_mem hNonempty hBounded
  apply le_antisymm _ hQ
  by_contra! hBad
  let S := {x : ℝ | z < T x}
  have hS : IsOpen S := isOpen_lt continuous_const h
  have hQ' : q ∈ S := hBad
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hS q hQ'
  have hIn : q+ε/2 ∈ S := hB <| by
    change dist (q+ε/2) q < ε
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hε)]
    linarith only [hε]
  have hx : q+ε/2 ≤ q := le_csSup hBounded (show z ≤ T (q+ε/2) from hIn.le)
  linarith only [hε,hx]

theorem density_support_zero {μ : Measure ℝ} {ρ : ℝ → ℝ} {a b : ℝ}
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hρ : ∀ x ∉ Icc a b, ρ x = 0) :
    μ (Icc a b)ᶜ = 0 := by
  rw [hμ,withDensity_apply _ measurableSet_Icc.compl]
  refine (lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc.compl).mono fun x hx => ?_)).trans
    lintegral_zero
  rw [hρ x hx,ENNReal.ofReal_zero]

/-- Mid-rank locations for a bounded density are separated by the
mass between levels divided by the density bound. -/
theorem finiteClassicalLocation_gap
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ → ℝ} {a b D : ℝ} {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hMass : μ.real univ = (n:ℝ)/(k:ℝ))
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hSupport : ∀ x ∉ Icc a b, ρ x = 0) (hD : 0 < D) (hρ : ∀ x, ρ x ≤ D)
    {p q : ℤ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ n) :
    let Q (j : ℤ) := upperTailQuantile (fun x => μ.real (Ici x))
      (μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ)))
    finiteClassicalLocation μ n p = (Q p : EReal) ∧ finiteClassicalLocation μ n q = (Q q : EReal) ∧
      ((q:ℝ)-(p:ℝ))/(D*(k:ℝ)) ≤ Q p-Q q := by
  dsimp only
  let T (x : ℝ) := μ.real (Ici x)
  let z (j : ℤ) := μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ))
  let Q (j : ℤ) := upperTailQuantile T (z j)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hZ (j : ℤ) : z j = ((j:ℝ)-(1/2))/(k:ℝ) := by
    dsimp only [z]
    rw [hMass]
    field_simp
  have hZb {j : ℤ} (hj : 1 ≤ j) (hj' : j ≤ n) : 0 < z j ∧ z j ≤ μ.real univ := by
    rw [hZ,hMass]
    have hi : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hjn : (j:ℝ) ≤ (n:ℝ) := by exact_mod_cast hj'
    exact ⟨div_pos (by linarith only [hi]) hK,
      div_le_div_of_nonneg_right (by linarith only [hjn]) hK.le⟩
  have hEq (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ n) :
      finiteClassicalLocation μ n j = (Q j : EReal) := by
    simp only [finiteClassicalLocation,not_lt.mpr hj,not_lt.mpr hj',if_false,Q,T,z]
  refine ⟨hEq p hp (hpq.trans hq),hEq q (hp.trans hpq) hq,?_⟩
  change ((q:ℝ)-(p:ℝ))/(D*(k:ℝ)) ≤ Q p-Q q
  have hT : Continuous T := boundedDensity_tail_continuous hμ hD.le hρ
  have hA {j : ℤ} (hj : 1 ≤ j) (hn' : j ≤ n) :
      ({x : ℝ | z j ≤ T x}).Nonempty ∧ BddAbove {x : ℝ | z j ≤ T x} :=
    upperTailQuantile_levels_of_compact_support (density_support_zero hμ hSupport)
      (hZb hj hn').1 (hZb hj hn').2
  have hQp := hA hp (hpq.trans hq)
  have hQq := hA (hp.trans hpq) hq
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hLevel : z p ≤ z q := by
    rw [hZ,hZ]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hpq' _) hK.le
  have hOrd : Q q ≤ Q p :=
    csSup_le_csSup hQp.2 hQq.1 (fun _ h => hLevel.trans h)
  have hGap := boundedDensity_tail_sub_le hμ hD.le hρ hOrd
  change T (Q q)-T (Q p) ≤ D*(Q p-Q q) at hGap
  have hqp : T (Q p) = z p := upperTailQuantile_attains_level hT hQp.1 hQp.2
  have hqq : T (Q q) = z q := upperTailQuantile_attains_level hT hQq.1 hQq.2
  rw [hqp,hqq,hZ,hZ,← sub_div] at hGap
  apply (div_le_iff₀ (mul_pos hD hK)).mpr
  have h := (div_le_iff₀ hK).mp hGap
  linarith only [h,show D*(Q p-Q q)*(k:ℝ)=(Q p-Q q)*(D*(k:ℝ)) by ring]

/-- Equation (14.1) implies the regular initial gaps required in
Proposition 11.6. The rank padding is the largest one used by DEN. -/
theorem tallDensityAt_scaled_gap {k N n : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hnN : n ≤ N) {L t β R : ℝ} (hR : 1 ≤ R) {X : Ensemble}
    (hX : X ∈ tallDensityAt k N n L t β R) (hO : StrictlyOrdered X)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    let m := ⌈R*Real.log (N:ℝ)*Real.sqrt (n:ℝ)⌉₊
    let Y (l : ℕ) := X l (t*onScaleTime k)/onScaleTime k^2
    let D := R*Real.sqrt ((n:ℝ)/(k:ℝ))
    let e := R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ)
    ((j:ℝ)-(i:ℝ)-2*(m:ℝ))/(D*(k:ℝ))-2*e ≤ Y i-Y j := by
  let m := ⌈R*Real.log (N:ℝ)*Real.sqrt (n:ℝ)⌉₊
  let Y (l : ℕ) := X l (t*onScaleTime k)/onScaleTime k^2
  let D := R*Real.sqrt ((n:ℝ)/(k:ℝ))
  let e := R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ)
  let M (l : ℕ) := ⌈R*Real.log (N:ℝ)*max (Real.sqrt ((l:ℝ)+1)) (Real.sqrt (k:ℝ))⌉₊
  have hi : i < n := hij.trans_lt hj
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn : 0 < n := hk.trans_le hkn
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn.trans_le hnN
  have hNr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hnk : 0 < (n:ℝ)/(k:ℝ) := div_pos hNr hK
  have hD : 0 < D := mul_pos hR' (Real.sqrt_pos_of_pos hnk)
  have he : 0 ≤ e := mul_nonneg hR'.le (Real.rpow_nonneg hnk.le _)
  have hMm (l : ℕ) (hl : l < n) : M l ≤ m := by
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hR'.le (Real.log_nonneg hN))
    apply max_le
    · apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.succ_le_of_lt hl
    · exact Real.sqrt_le_sqrt (by exact_mod_cast hkn)
  have hOrder : StrictAnti (fun l : ℕ => X l (t*onScaleTime k)) :=
    strictAnti_nat_of_succ_lt fun l => hO l (t*onScaleTime k)
  have hY : Y j ≤ Y i := div_le_div_of_nonneg_right (hOrder.antitone hij) (sq_nonneg _)
  by_cases hC : j ≤ i+2*m
  · have hJ : (j:ℝ) ≤ (i:ℝ)+2*(m:ℝ) := by exact_mod_cast hC
    have hL := div_nonpos_of_nonpos_of_nonneg
      (show (j:ℝ)-(i:ℝ)-2*(m:ℝ) ≤ 0 by linarith only [hJ]) (mul_nonneg hD.le hK.le)
    change ((j:ℝ)-(i:ℝ)-2*(m:ℝ))/(D*(k:ℝ))-2*e ≤ Y i-Y j
    linarith only [hL,hY,he]
  obtain ⟨μ,ρ,hInt,hμ,hMass,hρ,hSupp,hB⟩ := hX
  letI : IsFiniteMeasure μ := ⟨hMass.trans_lt ENNReal.ofReal_lt_top⟩
  have hMass' : μ.real univ = (n:ℝ)/(k:ℝ) := by
    rw [measureReal_def,hMass,ENNReal.toReal_ofReal hnk.le]
  let p : ℤ := (i:ℤ)+1+(M i:ℤ)
  let q : ℤ := (j:ℤ)+1-(M j:ℤ)
  have hp : 1 ≤ p := by dsimp only [p]; omega
  have hpq : p ≤ q := by
    have hiM := hMm i hi
    have hjM := hMm j hj
    dsimp only [p,q]
    omega
  have hq : q ≤ n := by dsimp only [q]; omega
  obtain ⟨hP,hQ,hGap⟩ := finiteClassicalLocation_gap hk hn hMass' hμ hSupp hD
    (fun u => (hρ u).2) hp hpq hq
  have hLi := (hB i hi).1
  have hUj := (hB j hj).2
  change finiteClassicalLocation μ n p-(e:EReal) ≤ (Y i:EReal) at hLi
  change (Y j:EReal) ≤ finiteClassicalLocation μ n q+(e:EReal) at hUj
  rw [hP,← EReal.coe_sub,EReal.coe_le_coe_iff] at hLi
  rw [hQ,← EReal.coe_add,EReal.coe_le_coe_iff] at hUj
  have hRank : (j:ℝ)-(i:ℝ)-2*(m:ℝ) ≤ (q:ℝ)-(p:ℝ) := by
    have hiM : (M i:ℝ) ≤ m := by exact_mod_cast hMm i hi
    have hjM : (M j:ℝ) ≤ m := by exact_mod_cast hMm j hj
    dsimp only [p,q]
    push_cast
    linarith only [hiM,hjM]
  have h := div_le_div_of_nonneg_right hRank (mul_nonneg hD.le hK.le)
  change ((j:ℝ)-(i:ℝ)-2*(m:ℝ))/(D*(k:ℝ))-2*e ≤ Y i-Y j
  linarith only [h,hGap,hLi,hUj]

end
end AggarwalHuang

module

public import HalfSpaceKPZ.Probability.GridReflection
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reflection principle for the joint crossing and terminal-position event -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

@[expose] noncomputable def reflectionGrid (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / 2 ^ n

private theorem monotone_reflectionGrid (T : ℝ≥0) (n : ℕ) : Monotone (reflectionGrid T n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le) zero_le

private theorem reflectionGrid_terminal (T : ℝ≥0) (n : ℕ) : reflectionGrid T n (2 ^ n) = T := by
  unfold reflectionGrid
  push_cast
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ≥0) ^ n ≠ 0)]

private theorem reflectionGrid_zero (T : ℝ≥0) (n : ℕ) : reflectionGrid T n 0 = 0 := by
  simp only [reflectionGrid, Nat.cast_zero, zero_mul, zero_div]

private theorem dist_reflectionGrid_succ (T : ℝ≥0) (n k : ℕ) :
    dist (reflectionGrid T n (k + 1)) (reflectionGrid T n k) = (T : ℝ) * (1 / 2) ^ n := by
  change dist (↑(reflectionGrid T n (k + 1)) : ℝ) (reflectionGrid T n k) = _
  rw [Real.dist_eq]
  change |((k + 1 : ℕ) : ℝ) * (T : ℝ) / 2 ^ n - (k : ℝ) * T / 2 ^ n| = _
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div, add_sub_cancel_left,
    abs_of_nonneg (by positivity : 0 ≤ (T : ℝ) / 2 ^ n), div_pow, one_pow, mul_one_div]

private theorem eventually_lt_firstGridAbove_terminal {a : ℝ} {T : ℝ≥0} {p : C(ℝ≥0, ℝ)}
    (hcross : ∃ s < T, a < p s) :
    ∀ᶠ n in atTop, firstGridAbove a (reflectionGrid T n) (2 ^ n) p < 2 ^ n := by
  obtain ⟨s, hsT, hs⟩ := hcross
  have hT : 0 < (T : ℝ) := NNReal.coe_pos.mpr ((show (0 : ℝ≥0) ≤ s from zero_le).trans_lt hsT)
  let k (n : ℕ) := ⌊(s : ℝ) * 2 ^ n / (T : ℝ)⌋₊
  have hfloor (n : ℕ) : (k n : ℝ) ≤ (s : ℝ) * 2 ^ n / (T : ℝ) ∧
      (s : ℝ) * 2 ^ n / (T : ℝ) < (k n : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hkT (n : ℕ) : k n < 2 ^ n := by
    have h : ((k n : ℕ) : ℝ) < (2 : ℝ) ^ n := by
      refine (hfloor n).1.trans_lt ((div_lt_iff₀ hT).2 ?_)
      have hsT' : (s : ℝ) < (T : ℝ) := hsT
      rw [mul_comm ((2 : ℝ) ^ n)]
      exact mul_lt_mul_of_pos_right hsT' (by positivity)
    exact_mod_cast h
  have hgrid (n : ℕ) : (reflectionGrid T n (k n) : ℝ) ≤ s := by
    have hk := (le_div_iff₀ hT).1 (hfloor n).1
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).2 hk
  have hdist (n : ℕ) : dist (reflectionGrid T n (k n)) s ≤ (T : ℝ) * (1 / 2) ^ n := by
    change dist (↑(reflectionGrid T n (k n)) : ℝ) (s : ℝ) ≤ _
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hgrid n)), neg_sub, div_pow, one_pow]
    change (s : ℝ) - (k n : ℝ) * T / 2 ^ n ≤ (T : ℝ) * (1 / 2 ^ n)
    rw [mul_one_div, sub_div' (by positivity : (2 : ℝ) ^ n ≠ 0)]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (2 : ℝ) ^ n)).2
    have hk := (div_lt_iff₀ hT).1 (hfloor n).2
    change (s : ℝ) * 2 ^ n - (k n : ℝ) * T ≤ (T : ℝ)
    linarith only [hk]
  have hlim : Tendsto (fun n ↦ reflectionGrid T n (k n)) atTop (𝓝 s) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (T : ℝ)
  have he := (p.continuous.continuousAt.tendsto.comp hlim).eventually (Ioi_mem_nhds hs)
  filter_upwards [he] with n hn
  have hk : a < p (reflectionGrid T n (k n)) := hn
  have hk' : firstGridAbove a (reflectionGrid T n) (2 ^ n) p ≤ k n := by
    by_contra! h
    have he := (firstGridAbove_eq_iff a (reflectionGrid T n) (2 ^ n) p
      (firstGridAbove a (reflectionGrid T n) (2 ^ n) p)).mp rfl
    exact (not_lt_of_ge (he.2 (k n) h)) hk
  exact hk'.trans_lt (hkT n)

private theorem tendsto_reflectionGrid_crossing_value {a : ℝ} {T : ℝ≥0} {p : C(ℝ≥0, ℝ)}
    (h₀ : p 0 ≤ a) (hcross : ∃ s < T, a < p s) :
    Tendsto (fun n ↦ p (reflectionGrid T n (firstGridAbove a (reflectionGrid T n) (2 ^ n) p)))
      atTop (𝓝 a) := by
  let k n := firstGridAbove a (reflectionGrid T n) (2 ^ n) p
  have huc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) T) p.continuous.continuousOn)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hucδ⟩ := huc ε hε
  have hdist : ∀ᶠ n in atTop, (T : ℝ) * (1 / 2 : ℝ) ^ n < δ := by
    have hlim : Tendsto (fun n : ℕ ↦ (T : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (T : ℝ)
    exact hlim.eventually (Iio_mem_nhds hδ)
  have he := eventually_lt_firstGridAbove_terminal hcross
  refine eventually_atTop.mp ((he.and hdist).mono fun n ⟨hkN, hn⟩ ↦ ?_)
  change k n < 2 ^ n at hkN
  have hfind := (firstGridAbove_eq_iff a (reflectionGrid T n) (2 ^ n) p (k n)).mp rfl
  have ha : a < p (reflectionGrid T n (k n)) :=
    (hfind.1.resolve_left hkN.ne).2
  have hkn : k n ≠ 0 := by
    intro heq
    rw [heq, reflectionGrid_zero] at ha
    exact (not_lt_of_ge h₀) ha
  have hb : p (reflectionGrid T n (k n - 1)) ≤ a := hfind.2 _ (by omega)
  have hmem (j : ℕ) (hj : j ≤ 2 ^ n) : reflectionGrid T n j ∈ Icc (0 : ℝ≥0) T :=
    ⟨zero_le, (monotone_reflectionGrid T n hj).trans_eq (reflectionGrid_terminal T n)⟩
  have hu : dist (reflectionGrid T n (k n)) (reflectionGrid T n (k n - 1)) < δ := by
    have heq : k n - 1 + 1 = k n := by omega
    simpa only [heq, dist_reflectionGrid_succ] using
      (show dist (reflectionGrid T n (k n - 1 + 1)) (reflectionGrid T n (k n - 1)) < δ by
        rw [dist_reflectionGrid_succ]; exact hn)
  have hh := hucδ _ (hmem (k n) hkN.le) _ (hmem (k n - 1) (by omega)) hu
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hb.trans ha.le))] at hh
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha.le)]
  linarith only [hh, hb]

/-- The event that a continuous path is strictly above `a` at some time before `T`. -/
@[expose] def brownianCrossingBefore (a : ℝ) (T : ℝ≥0) : Set C(ℝ≥0, ℝ) := {p | ∃ s < T, a < p s}

theorem measurableSet_brownianCrossingBefore (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    MeasurableSet (brownianCrossingBefore a T) := by
  have hEq : brownianCrossingBefore a T =
      ⋃ n : ℕ, ⋃ k : Fin (2 ^ n), {p | a < p (reflectionGrid T n (k : ℕ))} := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := (eventually_lt_firstGridAbove_terminal hp).exists
      let k := firstGridAbove a (reflectionGrid T n) (2 ^ n) p
      have hk := ((firstGridAbove_eq_iff a (reflectionGrid T n) (2 ^ n) p k).mp rfl).1
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨k, hn⟩, (hk.resolve_left hn.ne).2⟩⟩
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      obtain ⟨k, hk⟩ := mem_iUnion.mp hn
      have hlt : reflectionGrid T n (k : ℕ) < T := by
        have hgrid : reflectionGrid T n (k : ℕ) < reflectionGrid T n (2 ^ n) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) hT) (by positivity)
        exact hgrid.trans_eq (reflectionGrid_terminal T n)
      exact ⟨reflectionGrid T n k, hlt, hk⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦
    measurableSet_lt measurable_const (ContinuousMap.measurable_eval (reflectionGrid T n (k : ℕ)))

private noncomputable def reflectedTerminal (a : ℝ) (T : ℝ≥0) (p : C(ℝ≥0, ℝ)) : ℝ := by
  classical
  exact if p ∈ brownianCrossingBefore a T then 2 * a - p T else p T

private noncomputable def reflectedGridTerminal (a : ℝ) (T : ℝ≥0) (n : ℕ) (p : C(ℝ≥0, ℝ)) : ℝ :=
  reflectBrownianPath (reflectionGrid T n (firstGridAbove a (reflectionGrid T n) (2 ^ n) p)) p T

private theorem tendsto_reflectedGridTerminal {a : ℝ} {T : ℝ≥0} (hT : 0 < T)
    {p : C(ℝ≥0, ℝ)} (h₀ : p 0 ≤ a) :
    Tendsto (fun n ↦ reflectedGridTerminal a T n p) atTop (𝓝 (reflectedTerminal a T p)) := by
  classical
  by_cases hp : p ∈ brownianCrossingBefore a T
  · rw [reflectedTerminal, ite_eq_left hp]
    have h := (tendsto_reflectionGrid_crossing_value h₀ hp).const_mul 2 |>.sub_const (p T)
    apply h.congr'
    filter_upwards [eventually_lt_firstGridAbove_terminal hp] with n hn
    let k := firstGridAbove a (reflectionGrid T n) (2 ^ n) p
    have hτ : reflectionGrid T n k < T := by
      have hk : reflectionGrid T n k < reflectionGrid T n (2 ^ n) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hn) hT) (by positivity)
      exact hk.trans_eq (reflectionGrid_terminal T n)
    change _ = reflectAfter (fun t (q : C(ℝ≥0, ℝ)) ↦ q t) (reflectionGrid T n k) T p
    rw [reflectAfter, ite_eq_right (not_le.mpr hτ)]
  · rw [reflectedTerminal, ite_eq_right hp]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    let k := firstGridAbove a (reflectionGrid T n) (2 ^ n) p
    have heq : k = 2 ^ n := by
      apply le_antisymm (firstGridAbove_le a (reflectionGrid T n) (2 ^ n) p)
      by_contra! hlt
      have hspec := ((firstGridAbove_eq_iff a (reflectionGrid T n) (2 ^ n) p k).mp rfl).1
      have hτ : reflectionGrid T n k < T := by
        have hk : reflectionGrid T n k < reflectionGrid T n (2 ^ n) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hT) (by positivity)
        exact hk.trans_eq (reflectionGrid_terminal T n)
      exact hp ⟨reflectionGrid T n k, hτ, (hspec.resolve_left hlt.ne).2⟩
    change p T = reflectAfter (fun t (q : C(ℝ≥0, ℝ)) ↦ q t) (reflectionGrid T n k) T p
    rw [heq, reflectionGrid_terminal, reflectAfter, ite_eq_left le_rfl]

private theorem map_reflectedTerminal_eq {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (reflectedTerminal a T) = brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ p T) := by
  let X := reflectedGridTerminal a T
  let Z := reflectedTerminal a T
  have hm₁ (n : ℕ) : Measurable (X n) :=
    (ContinuousMap.measurable_eval T).comp (measurePreserving_reflectFirstGridAbove a
      (monotone_reflectionGrid T n) (2 ^ n)).measurable
  have hm₂ : Measurable Z := by
    classical
    change Measurable (fun p : C(ℝ≥0, ℝ) ↦ if p ∈ brownianCrossingBefore a T then 2 * a - p T else p T)
    exact Measurable.ite (measurableSet_brownianCrossingBefore a hT)
      (measurable_const.sub (ContinuousMap.measurable_eval T)) (ContinuousMap.measurable_eval T)
  have hlim := tendstoInDistribution_of_ae_tendsto (l := (atTop : Filter ℕ))
    (fun n ↦ (hm₁ n).aemeasurable) hm₂.aemeasurable
    (isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero.mono fun p hp ↦
      tendsto_reflectedGridTerminal hT (hp.le.trans ha.le))
  have hY (n : ℕ) : brownianPathLaw.map (X n) = brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ p T) := by
    let F (p : C(ℝ≥0, ℝ)) :=
      reflectBrownianPath (reflectionGrid T n (firstGridAbove a (reflectionGrid T n) (2 ^ n) p)) p
    have hF : MeasurePreserving F brownianPathLaw brownianPathLaw :=
      measurePreserving_reflectFirstGridAbove a (monotone_reflectionGrid T n) (2 ^ n)
    change brownianPathLaw.map ((fun p : C(ℝ≥0, ℝ) ↦ p T) ∘ F) = _
    rw [← Measure.map_map (ContinuousMap.measurable_eval T) hF.measurable, hF.map_eq]
  have hsame : TendstoInDistribution X atTop (fun p : C(ℝ≥0, ℝ) ↦ p T)
      (fun _ ↦ brownianPathLaw) brownianPathLaw := by
    refine tendstoInDistribution_of_identDistrib 0 (fun n ↦ ⟨(hm₁ 0).aemeasurable,
      (hm₁ n).aemeasurable, (hY 0).trans (hY n).symm⟩)
      ⟨(hm₁ 0).aemeasurable, (ContinuousMap.measurable_eval T).aemeasurable, hY 0⟩
  exact tendstoInDistribution_unique X hlim hsame

theorem reflectionGrid_lt_terminal {T : ℝ≥0} (hT : 0 < T) {n k : ℕ} (hk : k < 2 ^ n) :
    reflectionGrid T n k < T := by
  have h : reflectionGrid T n k < reflectionGrid T n (2 ^ n) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hk) hT) (by positivity)
  exact h.trans_eq (reflectionGrid_terminal T n)

theorem mem_brownianCrossingBefore_iff {a : ℝ} {T : ℝ≥0} (hT : 0 < T) (p : C(ℝ≥0, ℝ)) :
    p ∈ brownianCrossingBefore a T ↔ ∃ n k : ℕ, k < 2 ^ n ∧ a < p (reflectionGrid T n k) := by
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := (eventually_lt_firstGridAbove_terminal hp).exists
    let k := firstGridAbove a (reflectionGrid T n) (2 ^ n) p
    have hk := ((firstGridAbove_eq_iff a (reflectionGrid T n) (2 ^ n) p k).mp rfl).1
    exact ⟨n, k, hn, (hk.resolve_left hn.ne).2⟩
  · rintro ⟨n, k, hk, ha⟩
    exact ⟨reflectionGrid T n k, reflectionGrid_lt_terminal hT hk, ha⟩

theorem terminal_le_of_not_crossing {a : ℝ} {T : ℝ≥0} (hT : 0 < T)
    {p : C(ℝ≥0, ℝ)} (hp : p ∉ brownianCrossingBefore a T) : p T ≤ a := by
  have hclosed : IsClosed {t : ℝ≥0 | p t ≤ a} := isClosed_le p.continuous continuous_const
  have hsub : Ioo (0 : ℝ≥0) T ⊆ {t : ℝ≥0 | p t ≤ a} := fun t ht ↦
    le_of_not_gt fun ha' ↦ hp ⟨t, ht.2, ha'⟩
  have hmem : T ∈ closure (Ioo (0 : ℝ≥0) T) := by
    rw [closure_Ioo hT.ne]
    exact ⟨zero_le, le_rfl⟩
  exact closure_minimal hsub hclosed hmem

/-- The terminal-position law on the crossing event, evaluated on Borel sets strictly
below the barrier, is the reflected Gaussian law. -/
theorem brownian_reflection_crossing_terminal_set {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Iio a) :
    brownianPathLaw (brownianCrossingBefore a T ∩ {p | p T ∈ s}) = gaussianReal (2 * a) T s := by
  classical
  let E (y : ℝ) := 2 * a - y
  have hm : Measurable (reflectedTerminal a T) := by
    unfold reflectedTerminal
    exact Measurable.ite (measurableSet_brownianCrossingBefore a hT)
      (measurable_const.sub (ContinuousMap.measurable_eval T)) (ContinuousMap.measurable_eval T)
  have hE : Measurable E := measurable_const.sub measurable_id
  have h := congrArg (fun μ : Measure ℝ ↦ μ (E ⁻¹' s)) (map_reflectedTerminal_eq ha hT)
  rw [Measure.map_apply hm (hE hs), Measure.map_apply (ContinuousMap.measurable_eval T) (hE hs)] at h
  have hEt : HasLaw (fun p : C(ℝ≥0, ℝ) ↦ E (p T)) (gaussianReal (2 * a) T) brownianPathLaw := by
    simpa only [E, sub_zero] using gaussianReal_const_sub
      (isBrownianReal_eval_brownianPathLaw.hasLaw_eval T) (2 * a)
  have hin : reflectedTerminal a T ⁻¹' (E ⁻¹' s) = brownianCrossingBefore a T ∩ {p | p T ∈ s} := by
    ext p
    change E (reflectedTerminal a T p) ∈ s ↔ p ∈ brownianCrossingBefore a T ∧ p T ∈ s
    by_cases hp : p ∈ brownianCrossingBefore a T
    · rw [reflectedTerminal, ite_eq_left hp, show E (2 * a - p T) = p T by dsimp [E]; ring]
      simp only [hp, true_and]
    · rw [reflectedTerminal, ite_eq_right hp]
      simp only [hp, false_and, iff_false]
      intro hs'
      have hlt : E (p T) < a := hsub hs'
      have ht := terminal_le_of_not_crossing hT hp
      dsimp [E] at hlt
      linarith
  rw [← hin, h]
  exact hEt.measure_eq hs

/-- If the endpoint lies below the barrier, paths that crossed the barrier have
the same probability as paths whose terminal position lies beyond its reflection. -/
theorem brownian_reflection_crossing_terminal {a b : ℝ} (ha : 0 < a) (hb : b < a)
    {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw (brownianCrossingBefore a T ∩ {p | p T ≤ b}) =
      brownianPathLaw {p | 2 * a - b ≤ p T} := by
  classical
  have hm : Measurable (reflectedTerminal a T) := by
    unfold reflectedTerminal
    exact Measurable.ite (measurableSet_brownianCrossingBefore a hT)
      (measurable_const.sub (ContinuousMap.measurable_eval T)) (ContinuousMap.measurable_eval T)
  have h := congrArg (fun μ : Measure ℝ ↦ μ (Ici (2 * a - b))) (map_reflectedTerminal_eq ha hT)
  rw [Measure.map_apply hm measurableSet_Ici,
    Measure.map_apply (ContinuousMap.measurable_eval T) measurableSet_Ici] at h
  change brownianPathLaw (reflectedTerminal a T ⁻¹' Ici (2 * a - b)) =
    brownianPathLaw {p | 2 * a - b ≤ p T} at h
  rw [← h]
  congr 1
  ext p
  by_cases hp : p ∈ brownianCrossingBefore a T
  · simp only [mem_inter_iff, hp, true_and, mem_ofPred_eq, mem_preimage, reflectedTerminal,
      ite_true, mem_Ici]
    constructor <;> intro h' <;> linarith
  · have hterm := terminal_le_of_not_crossing hT hp
    simp only [mem_inter_iff, hp, false_and, mem_preimage, reflectedTerminal, ite_false, mem_Ici,
      false_iff]
    linarith

end HalfSpaceKPZ

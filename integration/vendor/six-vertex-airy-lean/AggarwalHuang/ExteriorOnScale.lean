import AggarwalHuang.Characterization
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The parabolic mesh and the top curve on its time scale

Definitions 3.1 and 3.2, Proposition 3.3 and Corollary 3.4 of
Aggarwal–Huang, arXiv:2308.11908v2. The interval estimate is reduced to
the three-point estimate of Lemma 6.1.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory TopologicalSpace SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- The PAR event on a set of times. -/
def parabolicEvent (ε C : ℝ) (D : Set ℝ) : Set Ensemble :=
  {L | ∀ t ∈ D, |parabolicResidual 0 t L| ≤ ε*t^2 + C}

/-- The MED event. Index zero denotes line one of the paper. -/
def mediumEvent (i : ℕ) (b B : ℝ) (D : Set ℝ) : Set Ensemble :=
  {L | ∀ t ∈ D, -L i t - t^2 / Real.sqrt 2 ∈ Icc b B}

/-- The TOP event with its symmetric bounds, as required by Definition 3.2's
displayed identity with PAR. -/
def topEvent (b : ℝ) (D : Set ℝ) : Set Ensemble :=
  mediumEvent 0 (-b) b D

theorem mem_topEvent {L : Ensemble} {b : ℝ} {D : Set ℝ} :
    L ∈ topEvent b D ↔ ∀ t ∈ D, |parabolicResidual 0 t L| ≤ b := by
  change (∀ t ∈ D, -L 0 t - t^2 / Real.sqrt 2 ∈ Icc (-b) b) ↔ _
  simp only [mem_Icc, parabolicResidual, zero_mul, sub_zero, abs_le]
  constructor <;> intro h t ht <;> obtain ⟨h₁, h₂⟩ := h t ht <;>
    constructor <;> linarith

theorem topEvent_mono {b B : ℝ} {D E : Set ℝ} (hb : b ≤ B) (hD : D ⊆ E) :
    topEvent b E ⊆ topEvent B D :=
  fun _ h => mem_topEvent.mpr fun t ht => ((mem_topEvent.mp h) t (hD ht)).trans hb

/-- A continuous path obeys the inequalities on a set if it obeys them on
a countable dense subset. This also proves measurability on intervals. -/
theorem measurableSet_mediumEvent (i : ℕ) (b B : ℝ) (D : Set ℝ) :
    MeasurableSet (mediumEvent i b B D) := by
  obtain ⟨s, hsub, hs, hcl⟩ := (IsSeparable.of_separableSpace D).exists_countable_dense_subset
  have hE : mediumEvent i b B D =
      ⋂ t ∈ s, {L : Ensemble | -L i t - t^2 / Real.sqrt 2 ∈ Icc b B} := by
    ext L
    simp only [mediumEvent, mem_setOf_eq, mem_iInter]
    refine ⟨fun h t ht => h t (hsub ht), fun h t ht => ?_⟩
    have hclosed : IsClosed {t : ℝ | -L i t - t^2 / Real.sqrt 2 ∈ Icc b B} :=
      isClosed_Icc.preimage ((L i).continuous.neg.sub ((continuous_id.pow 2).div_const _))
    exact closure_minimal (show s ⊆ {u : ℝ | -L i u - u^2 / Real.sqrt 2 ∈ Icc b B} from h) hclosed (hcl ht)
  rw [hE]
  exact MeasurableSet.biInter hs fun t _ =>
    measurableSet_Icc.preimage ((measurable_eval i t).neg.sub measurable_const)

theorem measurableSet_topEvent (b : ℝ) (D : Set ℝ) : MeasurableSet (topEvent b D) :=
  measurableSet_mediumEvent 0 (-b) b D

/-- The two mesoscopic powers are related by squaring the time scale. -/
def onScaleTime (k : ℕ) : ℝ := (k : ℝ) ^ (1 / 3 : ℝ)

theorem onScaleTime_pos {k : ℕ} (hk : 0 < k) : 0 < onScaleTime k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) _

theorem onScaleTime_sq (k : ℕ) : onScaleTime k ^ 2 = (k : ℝ) ^ (2 / 3 : ℝ) := by
  rw [onScaleTime, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  norm_num

/-- Integer indices of the mesh, independent of the scale. -/
def meshIndices (ε B : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊B/ε⌋) ⌊B/ε⌋

def meshPoint (ε : ℝ) (k : ℕ) (j : ℤ) : ℝ :=
  (j : ℝ) * (ε * onScaleTime k)

/-- The time mesh of Definition 3.1. -/
def parabolicMesh (ε B : ℝ) (k : ℕ) : Set ℝ :=
  meshPoint ε k '' (↑(meshIndices ε B) : Set ℤ)

theorem mem_meshIndices {ε B : ℝ} (hε : 0 < ε) (j : ℤ) :
    j ∈ meshIndices ε B ↔ |(j : ℝ)| * ε ≤ B := by
  have hflip : -⌊B/ε⌋ ≤ j ↔ -j ≤ ⌊B/ε⌋ := by omega
  rw [meshIndices, Finset.mem_Icc, hflip, Int.le_floor, Int.le_floor,
    Int.cast_neg, ← le_div_iff₀ hε, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem mem_parabolicMesh {ε B : ℝ} {k : ℕ} (hε : 0 < ε) (hk : 0 < k) (t : ℝ) :
    t ∈ parabolicMesh ε B k ↔
      |t| ≤ B * onScaleTime k ∧ ∃ j : ℤ, meshPoint ε k j = t := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, j, rfl⟩
    rw [meshPoint, abs_mul, abs_of_pos (mul_pos hε (onScaleTime_pos hk)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mem_meshIndices hε j).mp hj) (onScaleTime_pos hk).le
  · rintro ⟨ht, j, rfl⟩
    refine ⟨j, (mem_meshIndices hε j).mpr ?_, rfl⟩
    rw [meshPoint, abs_mul, abs_of_pos (mul_pos hε (onScaleTime_pos hk)), ← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht (onScaleTime_pos hk)

theorem exists_meshPoint_near {ε B : ℝ} {k : ℕ} (hε : 0 < ε) (hk : 0 < k)
    {t : ℝ} (ht : |t| ≤ B * onScaleTime k) :
    ∃ j ∈ meshIndices ε B, |t - meshPoint ε k j| ≤ ε * onScaleTime k := by
  let S := ε * onScaleTime k
  have hS : 0 < S := mul_pos hε (onScaleTime_pos hk)
  let j : ℤ := ⌊|t| / S⌋
  have hj₀ : 0 ≤ j := Int.floor_nonneg.mpr (by positivity)
  have hj₁ : (j : ℝ) * S ≤ |t| := (le_div_iff₀ hS).mp (Int.floor_le _)
  have hj₂ : |t| < ((j : ℝ) + 1) * S := (div_lt_iff₀ hS).mp (Int.lt_floor_add_one _)
  have hj : ∀ i : ℤ, |(i : ℝ)| = j → i ∈ meshIndices ε B := by
    intro i hi
    apply (mem_meshIndices hε i).mpr
    rw [hi]
    apply le_of_mul_le_mul_right _ (onScaleTime_pos hk)
    rw [mul_assoc]
    exact hj₁.trans ht
  by_cases ht₀ : 0 ≤ t
  · rw [abs_of_nonneg ht₀] at hj₁ hj₂
    refine ⟨j, hj j (abs_of_nonneg (by exact_mod_cast hj₀)), ?_⟩
    change |t - (j : ℝ) * S| ≤ S
    rw [abs_of_nonneg (sub_nonneg.mpr hj₁)]
    linarith only [hj₂]
  · rw [abs_of_neg (lt_of_not_ge ht₀)] at hj₁ hj₂
    have h := hj (-j) (by simp [abs_of_nonneg (show 0 ≤ (j : ℝ) by exact_mod_cast hj₀)])
    refine ⟨-j, h, ?_⟩
    change |t - ((-j : ℤ) : ℝ) * S| ≤ S
    rw [Int.cast_neg, neg_mul, abs_of_nonpos (by linarith only [hj₁])]
    linarith only [hj₂]

private theorem meshIndices_card_le {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) :
    ((meshIndices ε B).card : ℝ) ≤ 2*(B/ε) + 1 := by
  have hf : 0 ≤ ⌊B / ε⌋ := Int.floor_nonneg.mpr (div_nonneg hB hε.le)
  have hcard := Int.card_Icc_of_le (a := -⌊B/ε⌋) (b := ⌊B/ε⌋) (by omega)
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) hcard
  push_cast at hreal
  change ((meshIndices ε B).card : ℝ) ≤ _
  rw [meshIndices, hreal]
  linarith only [Int.floor_le (B/ε)]

/-- Equation (3.1), in the equivalent upper bound on the failure probability. -/
theorem eventually_parabolicMesh_compl_le
    {μ : Measure Ensemble} (h : HasParabolicDecay μ) {ε B ρ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop,
      μ (parabolicEvent ε (ε * onScaleTime k ^ 2) (parabolicMesh ε B k))ᶜ ≤
        ENNReal.ofReal ρ := by
  classical
  let K := (meshIndices ε B).card
  let η := min ε (ρ / (K + 1))
  have hη : 0 < η := lt_min hε (div_pos hρ (by positivity))
  obtain ⟨C, _, htail⟩ := h η hη
  have ht : Tendsto (fun k : ℕ => ε * onScaleTime k ^ 2) atTop atTop := by
    simp only [onScaleTime_sq]
    exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hε
  filter_upwards [ht.eventually_ge_atTop C] with k hk
  let E (j : ℤ) := {L : Ensemble | η * meshPoint ε k j ^ 2 + C <
    |parabolicResidual 0 (meshPoint ε k j) L|}
  have hs : (parabolicEvent ε (ε * onScaleTime k ^ 2) (parabolicMesh ε B k))ᶜ ⊆
      ⋃ j ∈ meshIndices ε B, E j := by
    intro L hL
    simp only [mem_compl_iff, parabolicEvent, mem_setOf_eq, not_forall, not_le] at hL
    obtain ⟨_, ⟨j, hj, rfl⟩, hL⟩ := hL
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, ?_⟩⟩
    exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) hk).trans_lt hL
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hsum := Finset.sum_le_sum (s := meshIndices ε B) fun j _ => htail (meshPoint ε k j)
  refine hsum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change (K : ℝ) * η ≤ ρ
  calc
    _ ≤ ((K : ℝ) + 1) * (ρ / ((K : ℝ) + 1)) := by
      exact mul_le_mul (by linarith) (min_le_right _ _) hη.le (by positivity)
    _ = ρ := mul_div_cancel₀ _ (by positivity)

/-- The three checkpoints in (6.1). -/
def topCheckpoints (T S : ℝ) : Set ℝ := {T - 5*S, T - 2*S, T + 3*S}

/-- The local comparison from Lemma 6.1, with constants that suffice for
the mesh argument. -/
def HasThreePointTopEstimate (μ : Measure Ensemble) (C c : ℝ) : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ {ε A : ℝ}, 0 < ε → ε < 1/4 → 1 ≤ A →
    ∀ T ∈ Icc (-10*A*onScaleTime k) (10*A*onScaleTime k),
      let S := ε * onScaleTime k
      μ (parabolicEvent ε (ε * onScaleTime k ^ 2) (topCheckpoints T S) ∩
        (topEvent (1000*A^2*ε*onScaleTime k^2) (Icc (T-S) (T+S)))ᶜ) ≤
        ENNReal.ofReal (C * Real.exp (-c * ε^3 * k))

private theorem topCheckpoints_subset_mesh {ε A : ℝ} {k : ℕ} (hk : 0 < k)
    (hε : 0 < ε) (hε' : ε < 1/4) (hA : 1 ≤ A) {j : ℤ} (hj : j ∈ meshIndices ε (10*A)) :
    topCheckpoints (meshPoint ε k j) (ε * onScaleTime k) ⊆ parabolicMesh ε (15*A) k := by
  let r := onScaleTime k
  let S := ε * r
  have hr : 0 < r := onScaleTime_pos hk
  have hS : 0 < S := mul_pos hε hr
  have hT := ((mem_parabolicMesh hε hk _).mp ⟨j, hj, rfl⟩).1
  intro t ht
  simp only [topCheckpoints, mem_insert_iff, mem_singleton_iff] at ht
  have hshift : ∀ d : ℤ, |(d : ℝ)| ≤ 5 →
      meshPoint ε k j + d*S ∈ parabolicMesh ε (15*A) k := by
    intro d hd
    apply (mem_parabolicMesh hε hk _).mpr
    refine ⟨(abs_add_le _ _).trans ?_, ⟨j+d, ?_⟩⟩
    · rw [abs_mul, abs_of_pos hS]
      have hclose := mul_le_mul_of_nonneg_right hd hS.le
      have hsmall : 5*S ≤ 5*A*r := by
        dsimp only [S]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hε', hA] : 5*ε ≤ 5*A) hr.le
      change |meshPoint ε k j| + |(d : ℝ)| * S ≤ 15*A*r
      linarith only [hclose, hsmall, hT]
    · simp only [meshPoint, Int.cast_add, add_mul, S, r]
  rcases ht with rfl | rfl | rfl
  · simpa only [Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, neg_mul, sub_eq_add_neg] using
      hshift (-5) (by norm_num)
  · simpa only [Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, neg_mul, sub_eq_add_neg] using
      hshift (-2) (by norm_num)
  · simpa only [Int.cast_ofNat] using hshift 3 (by norm_num)

/-- The union bound of Section 6.1. The explicit mesh count is one plus
twice the floor of its radius divided by its spacing. -/
theorem topEvent_compl_with_mesh_le {μ : Measure Ensemble} {C c : ℝ}
    (h : HasThreePointTopEstimate μ C c) {k : ℕ} (hk : 0 < k)
    {ε A : ℝ} (hε : 0 < ε) (hε' : ε < 1/4) (hA : 1 ≤ A) :
    μ (parabolicEvent ε (ε * onScaleTime k ^ 2) (parabolicMesh ε (15*A) k) ∩
      (topEvent (1000*A^2*ε*onScaleTime k^2)
        (Icc (-10*A*onScaleTime k) (10*A*onScaleTime k)))ᶜ) ≤
      ENNReal.ofReal (((meshIndices ε (10*A)).card : ℝ) * (C * Real.exp (-c * ε^3 * k))) := by
  classical
  let S := ε * onScaleTime k
  let b := 1000*A^2*ε*onScaleTime k^2
  let E (j : ℤ) := parabolicEvent ε (ε * onScaleTime k^2)
    (topCheckpoints (meshPoint ε k j) S) ∩
    (topEvent b (Icc (meshPoint ε k j - S) (meshPoint ε k j + S)))ᶜ
  have hE : ∀ j ∈ meshIndices ε (10*A), μ (E j) ≤ ENNReal.ofReal (C * Real.exp (-c * ε^3 * k)) := by
    intro j hj
    apply h hk hε hε' hA
    have hh := abs_le.mp (((mem_parabolicMesh hε hk _).mp ⟨j, hj, rfl⟩).1)
    exact ⟨by convert hh.1 using 1; ring, by simpa [mul_assoc] using hh.2⟩
  have hsub : parabolicEvent ε (ε * onScaleTime k ^ 2) (parabolicMesh ε (15*A) k) ∩
      (topEvent b (Icc (-10*A*onScaleTime k) (10*A*onScaleTime k)))ᶜ ⊆
        ⋃ j ∈ meshIndices ε (10*A), E j := by
    intro L hL
    have hbad : ¬ ∀ t ∈ Icc (-10*A*onScaleTime k) (10*A*onScaleTime k),
        |parabolicResidual 0 t L| ≤ b := fun g => hL.2 (mem_topEvent.mpr g)
    push_neg at hbad
    obtain ⟨t, ht, hbad⟩ := hbad
    have ht' : |t| ≤ (10*A) * onScaleTime k := abs_le.mpr ⟨by
      convert ht.1 using 1; ring, ht.2⟩
    obtain ⟨j, hj, hnear⟩ := exists_meshPoint_near hε hk ht'
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, ?_⟩⟩
    refine ⟨fun s hs => hL.1 s (topCheckpoints_subset_mesh hk hε hε' hA hj hs), fun g => ?_⟩
    have htn := abs_le.mp hnear
    exact (not_le_of_gt hbad) (mem_topEvent.mp g t ⟨by linarith [htn.1], by linarith [htn.2]⟩)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hE).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-- Proposition 3.3 follows from the three-point bound with any strictly
positive exponent constant. -/
theorem eventually_topEvent_compl_with_mesh_le {μ : Measure Ensemble} {C c : ℝ}
    (h : HasThreePointTopEstimate μ C c) (hc : 0 < c)
    {ε A ρ : ℝ} (hε : 0 < ε) (hε' : ε < 1/4) (hA : 1 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop,
      μ (parabolicEvent ε (ε * onScaleTime k ^ 2) (parabolicMesh ε (15*A) k) ∩
        (topEvent (1000*A^2*ε*onScaleTime k^2)
          (Icc (-10*A*onScaleTime k) (10*A*onScaleTime k)))ᶜ) ≤ ENNReal.ofReal ρ := by
  have harg : Tendsto (fun k : ℕ => -c * ε^3 * (k : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (pow_pos hε _))
      tendsto_natCast_atTop_atTop
  have hlim := ((Real.tendsto_exp_atBot.comp harg).const_mul C).const_mul
    ((meshIndices ε (10*A)).card : ℝ)
  simp only [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (gt_mem_nhds hρ)] with k hk hsmall
  exact (topEvent_compl_with_mesh_le h hk hε hε' hA).trans (ENNReal.ofReal_le_ofReal hsmall.le)

/-- Corollary 3.4 in terms of the upper bound on the failure probability. -/
theorem eventually_topEvent_compl_le {μ : Measure Ensemble} {C c : ℝ}
    (h : HasThreePointTopEstimate μ C c) (hc : 0 < c) (hμ : HasParabolicDecay μ)
    {B ϑ ρ : ℝ} (hϑ : 0 < ϑ) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop,
      μ (topEvent (ϑ * onScaleTime k^2) (Icc (-B*onScaleTime k) (B*onScaleTime k)))ᶜ ≤
        ENNReal.ofReal ρ := by
  let A := max 1 (B/10)
  have hA : 1 ≤ A := le_max_left _ _
  have hB : B ≤ 10*A := by linarith only [le_max_right (1 : ℝ) (B/10)]
  let D := 1000*A^2
  have hD : 0 < D := by dsimp only [D]; positivity
  let ε := min (1/8) (ϑ / D)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hϑ hD)
  have hε' : ε < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hεϑ : D * ε ≤ ϑ := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (min_le_right _ _)
  filter_upwards [eventually_parabolicMesh_compl_le hμ (B := 15*A) hε (half_pos hρ),
    eventually_topEvent_compl_with_mesh_le h hc hε hε' hA (half_pos hρ)] with k hmesh htop
  let P := parabolicEvent ε (ε * onScaleTime k ^ 2) (parabolicMesh ε (15*A) k)
  let Q := topEvent (D*ε*onScaleTime k^2) (Icc (-10*A*onScaleTime k) (10*A*onScaleTime k))
  have hsplit : Qᶜ ⊆ Pᶜ ∪ (P ∩ Qᶜ) := by
    intro L hL
    by_cases hP : L ∈ P
    · exact Or.inr ⟨hP, hL⟩
    · exact Or.inl hP
  have hsmall : μ Qᶜ ≤ ENNReal.ofReal ρ := calc
    _ ≤ μ Pᶜ + μ (P ∩ Qᶜ) := (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ρ/2) + ENNReal.ofReal (ρ/2) := add_le_add hmesh htop
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans hsmall
  apply topEvent_mono (mul_le_mul_of_nonneg_right hεϑ (sq_nonneg _))
  have hr : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hwidth := mul_le_mul_of_nonneg_right hB hr
  exact Icc_subset_Icc (by linarith only [hwidth]) hwidth

end

end AggarwalHuang

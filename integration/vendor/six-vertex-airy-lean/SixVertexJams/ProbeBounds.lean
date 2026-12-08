import SixVertexJams.ProbeWalk

/-!
# The one-row transform bound and exponential Markov inequality

The normalized finite walk and contact law represent the rejection
threshold exactly. For nonnegative Laplace parameters its truncated walk
Laplace transform is bounded below by the original walk transform.
-/

namespace SixVertexJams.Probe

open scoped BigOperators

/-- The conditional rejection transform of (2.11). -/
noncomputable def expRejectionTransform {n : ℕ} (σ : Configuration (n + 1))
    (W : Weights) (lam k : ℝ) : ℝ :=
  ∑ steps : Fin (n + 1) → Fin (n + 3), cappedWalkMass W lam (n + 1) steps *
    ∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool, markMass W.contactFactor mark *
      Real.exp (-k * (firstRejection σ (Walk.ofSteps fun i => (steps i).val)
        (fun r c => mark (r, c)) : ℝ))

theorem expRejectionTransform_eq_tail {n : ℕ} (σ : Configuration (n + 1))
    (W : Weights) {lam : ℝ} (hlam : 0 < lam) (k : ℝ) :
    expRejectionTransform σ W lam k =
    1 - (1 - Real.exp (-k)) * ∑ l ∈ Finset.range (n + 1), Real.exp (-k) ^ l *
      ∑ steps : Fin (n + 1) → Fin (n + 3), cappedWalkMass W lam (n + 1) steps *
        acceptanceMass σ (Walk.ofSteps fun i => (steps i).val) l W.contactFactor := by
  unfold expRejectionTransform
  have hPower (d : ℕ) : Real.exp (-k * (d : ℝ)) = Real.exp (-k) ^ d := by
    rw [mul_comm, Real.exp_nat_mul]
  simp_rw [hPower]
  exact rejection_transform σ W hlam (Real.exp (-k))

theorem expRejectionTransform_nonneg {n : ℕ} (σ : Configuration (n + 1))
    (W : Weights) (hW : W.admissible) {lam : ℝ} (hlam : 0 < lam) (k : ℝ) :
    0 ≤ expRejectionTransform σ W lam k := by
  apply Finset.sum_nonneg
  intro steps _
  apply mul_nonneg (cappedWalkMass_nonneg W hlam _ _)
  exact Finset.sum_nonneg fun mark _ => mul_nonneg
    (markMass_nonneg W.contactFactor_pos.le ((contactFactor_le_one_iff W).mpr hW.1) mark)
    (Real.exp_nonneg _)

/-- The minimum defining (2.9), restricted to the specified entry rows. -/
def restrictedContact {n : ℕ} (σ : Configuration (n + 1)) (walk : Walk (n + 1))
    (rows : Finset (Fin (n + 1))) (hne : rows.Nonempty) : ℤ :=
  (rows.image fun r => ((n + 1 : ℕ) : ℤ) - exitPosition σ r + walk.displacement r.castSucc).min'
    (hne.image _)

/-- The maximum transform on the clipped walk. For all entry rows the
maximum is clipping invariant; a restricted row set can detect clipping. -/
noncomputable def maximumTransform {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    (lam k : ℝ) (rows : Finset (Fin (n + 1))) (hne : rows.Nonempty) : ℝ :=
  ∑ steps : Fin (n + 1) → Fin (n + 3), cappedWalkMass W lam (n + 1) steps *
    Real.exp (-k * (restrictedContact σ (Walk.ofSteps fun i => (steps i).val) rows hne : ℝ))

theorem restrictedContact_ge_firstContact {n : ℕ} (σ : Configuration (n + 1))
    (walk : Walk (n + 1)) (rows : Finset (Fin (n + 1))) (hne : rows.Nonempty) :
    firstContact σ walk ≤ restrictedContact σ walk rows hne := by
  have hm := Finset.min'_mem
    (rows.image fun r => ((n + 1 : ℕ) : ℤ) - exitPosition σ r + walk.displacement r.castSucc)
    (hne.image _)
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
  unfold restrictedContact
  rw [← hr]
  exact firstContactOffset_le_row _ _ _ r

theorem maximumTransform_le_full {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (rows : Finset (Fin (n + 1))) (hne : rows.Nonempty) :
    maximumTransform σ W lam k rows hne ≤ maximumTransform σ W lam k _ Finset.univ_nonempty := by
  apply Finset.sum_le_sum
  intro steps _
  apply mul_le_mul_of_nonneg_left _ (cappedWalkMass_nonneg W hlam _ steps)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hk)
  exact_mod_cast restrictedContact_ge_firstContact σ (Walk.ofSteps fun i => (steps i).val) rows hne

private theorem compareTransforms {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    (hW : W.admissible) {lam k : ℝ} (hlam : 0 < lam) (lower upper : ℝ)
    (hPointwise : ∀ (walk : Walk (n + 1)) (mark : Fin (n + 1) → Fin (n + 1) → Bool),
      lower * Real.exp (-k * (firstContact σ walk : ℝ)) ≤
        Real.exp (-k * (firstRejection σ walk mark : ℝ)) ∧
      Real.exp (-k * (firstRejection σ walk mark : ℝ)) ≤
        upper * Real.exp (-k * (firstContact σ walk : ℝ))) :
    lower * maximumTransform σ W lam k _ Finset.univ_nonempty ≤ expRejectionTransform σ W lam k ∧
      expRejectionTransform σ W lam k ≤ upper * maximumTransform σ W lam k _ Finset.univ_nonempty := by
  classical
  have hn {mark : (Fin (n + 1) × Fin (n + 1)) → Bool} : 0 ≤ markMass W.contactFactor mark :=
    markMass_nonneg W.contactFactor_pos.le ((contactFactor_le_one_iff W).mpr hW.1) mark
  constructor
  · rw [maximumTransform, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro steps _
    rw [mul_left_comm lower]
    apply mul_le_mul_of_nonneg_left _ (cappedWalkMass_nonneg W hlam _ _)
    let walk := Walk.ofSteps fun i => (steps i).val
    change lower * Real.exp (-k * (firstContact σ walk : ℝ)) ≤ _
    calc
      _ = ∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool, markMass W.contactFactor mark *
          (lower * Real.exp (-k * (firstContact σ walk : ℝ))) := by
        rw [← Finset.sum_mul, sum_markMass, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun mark _ =>
        mul_le_mul_of_nonneg_left (hPointwise walk (fun r c => mark (r, c))).1 hn
  · rw [maximumTransform, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro steps _
    rw [mul_left_comm upper]
    apply mul_le_mul_of_nonneg_left _ (cappedWalkMass_nonneg W hlam _ _)
    let walk := Walk.ofSteps fun i => (steps i).val
    change _ ≤ upper * Real.exp (-k * (firstContact σ walk : ℝ))
    calc
      _ ≤ ∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool, markMass W.contactFactor mark *
          (upper * Real.exp (-k * (firstContact σ walk : ℝ))) :=
        Finset.sum_le_sum fun mark _ =>
          mul_le_mul_of_nonneg_left (hPointwise walk (fun r c => mark (r, c))).2 hn
      _ = _ := by rw [← Finset.sum_mul, sum_markMass, one_mul]

/-- The nonnegative-parameter case of Lemma 2.6(i). -/
theorem expRejection_bounds_pos {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    (hW : W.admissible) {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) :
    Real.exp (-k) * maximumTransform σ W lam k _ Finset.univ_nonempty ≤
      expRejectionTransform σ W lam k ∧
    expRejectionTransform σ W lam k ≤ maximumTransform σ W lam k _ Finset.univ_nonempty := by
  simpa only [one_mul] using compareTransforms σ W hW hlam (Real.exp (-k)) 1 (fun walk mark => by
    have h := firstRejection_bounds σ walk mark
    have he : ((firstContact σ walk).toNat : ℝ) = (firstContact σ walk : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (firstContact_bounds σ walk).1
    simpa only [he, one_mul] using exponential_bounds_pos k hk h.1 h.2)

/-- The nonpositive-parameter case of Lemma 2.6(i). -/
theorem expRejection_bounds_neg {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    (hW : W.admissible) {lam k : ℝ} (hlam : 0 < lam) (hk : k ≤ 0) :
    maximumTransform σ W lam k _ Finset.univ_nonempty ≤ expRejectionTransform σ W lam k ∧
      expRejectionTransform σ W lam k ≤
        Real.exp (-k) * maximumTransform σ W lam k _ Finset.univ_nonempty := by
  simpa only [one_mul] using compareTransforms σ W hW hlam 1 (Real.exp (-k)) (fun walk mark => by
    have h := firstRejection_bounds σ walk mark
    have he : ((firstContact σ walk).toNat : ℝ) = (firstContact σ walk : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (firstContact_bounds σ walk).1
    simpa only [he, one_mul] using exponential_bounds_neg k hk h.1 h.2)

/-- The comparison in Lemma 2.6(ii) for the clipped-walk restricted maximum. -/
theorem abs_rejection_sub_restricted {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    (hW : W.admissible) {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (rows : Finset (Fin (n + 1))) (hne : rows.Nonempty) :
    |expRejectionTransform σ W lam k - maximumTransform σ W lam k rows hne| ≤
      (1 - Real.exp (-k)) * maximumTransform σ W lam k _ Finset.univ_nonempty +
        maximumTransform σ W lam k _ Finset.univ_nonempty - maximumTransform σ W lam k rows hne := by
  have h := expRejection_bounds_pos σ W hW hlam hk
  have hs := maximumTransform_le_full σ W hlam hk rows hne
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, hs]

/-- The one-row lower bound of Lemma 2.6(iii), with the index of the
entry cut equal to one less than the paper's row number. -/
theorem expRejectionTransform_ge_row {n : ℕ} (σ : Configuration (n + 1))
    (W : Weights) (hW : W.admissible) {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k)
    (r : Fin (n + 1)) :
    Real.exp (-k - k * (n + 1 : ℝ) + k * (exitPosition σ r : ℝ) +
      (r.val : ℝ) * stepLogTransform W lam k) ≤ expRejectionTransform σ W lam k := by
  classical
  let A := Real.exp (-k - k * (n + 1 : ℝ) + k * (exitPosition σ r : ℝ))
  have hMark (walk : Walk (n + 1)) (mark : Fin (n + 1) → Fin (n + 1) → Bool) :
      A * Real.exp (-k * (walk.displacement r.castSucc : ℝ)) ≤
        Real.exp (-k * (firstRejection σ walk mark : ℝ)) := by
    have h₀ : firstContact σ walk ≤ ((n + 1 : ℕ) : ℤ) - exitPosition σ r +
        walk.displacement r.castSucc := firstContactOffset_le_row _ _ _ r
    have h₁ := (firstRejection_bounds σ walk mark).2
    have hNatCast := Int.toNat_of_nonneg (firstContact_bounds σ walk).1
    have hD : (firstRejection σ walk mark : ℤ) ≤ ((n + 1 : ℕ) : ℤ) -
        exitPosition σ r + walk.displacement r.castSucc + 1 := by omega
    have hD' : (firstRejection σ walk mark : ℝ) ≤ (n + 1 : ℝ) -
        (exitPosition σ r : ℝ) + (walk.displacement r.castSucc : ℝ) + 1 := by
      exact_mod_cast hD
    dsimp [A]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hD')]
  rw [Real.exp_add]
  change A * _ ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (laplace_le_cappedDisplacement W hlam hk r)
    (Real.exp_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro steps _
  let walk := Walk.ofSteps fun i => (steps i).val
  rw [mul_left_comm A]
  apply mul_le_mul_of_nonneg_left _ (cappedWalkMass_nonneg W hlam _ _)
  change A * Real.exp (-k * (walk.displacement r.castSucc : ℝ)) ≤
    ∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool,
      markMass W.contactFactor mark * Real.exp (-k * (firstRejection σ walk
        (fun r c => mark (r, c)) : ℝ))
  calc
    _ = ∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool,
        markMass W.contactFactor mark * (A * Real.exp (-k * (walk.displacement r.castSucc : ℝ))) := by
      rw [← Finset.sum_mul, sum_markMass, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun mark _ =>
      mul_le_mul_of_nonneg_left (hMark walk (fun r c => mark (r, c)))
        (markMass_nonneg W.contactFactor_pos.le ((contactFactor_le_one_iff W).mpr hW.1) mark)

/-- The finite domain-wall upper tail for the paper's one-based row
column, with a real threshold. -/
noncomputable def upperTailProbability {n : ℕ} (W : Weights)
    (r : Fin (n + 1)) (u : ℝ) : ℝ := by
  classical
  exact ∑ σ : Configuration (n + 1),
    if u ≤ (exitPosition σ r : ℝ) then σ.probability W else 0

noncomputable def meanRejectionTransform (W : Weights) (n : ℕ) (lam k : ℝ) : ℝ :=
  ∑ σ : Configuration (n + 1), σ.probability W * expRejectionTransform σ W lam k

/-- Exponential Markov inequality (2.14). The index `r` is the paper's
row number minus one. -/
theorem upperTail_le_meanRejection {n : ℕ} (W : Weights) (hW : W.admissible)
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) (r : Fin (n + 1)) (u : ℝ) :
    upperTailProbability W r u ≤
      Real.exp (k + k * ((n + 1 : ℝ) - u) -
        (r.val : ℝ) * stepLogTransform W lam k) * meanRejectionTransform W n lam k := by
  classical
  let z := -k - k * (n + 1 : ℝ) + k * u + (r.val : ℝ) * stepLogTransform W lam k
  have hzpos : 0 < Real.exp z := Real.exp_pos _
  have hMean : Real.exp z * upperTailProbability W r u ≤ meanRejectionTransform W n lam k := by
    unfold upperTailProbability meanRejectionTransform
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    split_ifs with h
    · rw [mul_comm (Real.exp z)]
      apply mul_le_mul_of_nonneg_left _ (σ.probability_pos W).le
      refine le_trans (Real.exp_le_exp.mpr ?_) (expRejectionTransform_ge_row σ W hW hlam hk r)
      dsimp [z]
      nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]
    · rw [mul_zero]
      exact mul_nonneg (σ.probability_pos W).le (expRejectionTransform_nonneg σ W hW hlam k)
  have he : k + k * ((n + 1 : ℝ) - u) - (r.val : ℝ) * stepLogTransform W lam k = -z := by
    dsimp [z]
    ring
  rw [he, Real.exp_neg, ← div_eq_inv_mul]
  exact (le_div_iff₀ hzpos).mpr (by simpa only [mul_comm] using hMean)

end SixVertexJams.Probe

import SixVertexJams.Gibbs

namespace SixVertexJams.Gibbs

open scoped BigOperators

noncomputable section

/-- Split a finite law into its base weight, a weight determined by the
observed collar, and a weight that can depend on the unobserved interior. -/
structure CollarWeights (Ω Exterior : Type*) where
  observe : Ω → Exterior
  base : Ω → ℝ
  outer : Exterior → ℝ
  inner : Ω → ℝ

namespace CollarWeights

variable {Ω Exterior : Type*} [Fintype Ω] (R : CollarWeights Ω Exterior)

def outerWeight (x : Ω) : ℝ := R.base x * R.outer (R.observe x)

def fullWeight (x : Ω) : ℝ := R.outerWeight x * R.inner x

def outerPartition : ℝ := ∑ x, R.outerWeight x

def fullPartition : ℝ := ∑ x, R.fullWeight x

/-- Conditional mean of the inner acceptance factor under the base law. -/
def acceptance (e : Exterior) : ℝ := by
  classical
  exact (∑ x ∈ @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e, R.base x * R.inner x) /
    ∑ x ∈ @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e, R.base x

def meanAcceptance : ℝ := R.fullPartition / R.outerPartition

def outerProbability (E : Ω → Prop) : ℝ := by
  classical
  exact Gibbs.probabilityOn Finset.univ R.outerWeight E

def fullProbability (E : Ω → Prop) : ℝ := by
  classical
  exact Gibbs.probabilityOn Finset.univ R.fullWeight E

private theorem acceptance_mul_fiberMass (hb : ∀ x, 0 ≤ R.base x) (e : Exterior) :
    R.acceptance e * (∑ x ∈ @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e, R.base x) =
      ∑ x ∈ @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e, R.base x * R.inner x := by
  classical
  let S := @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e
  let d := ∑ x ∈ S, R.base x
  change (∑ x ∈ S, R.base x * R.inner x) / d * d = _
  by_cases hd : d = 0
  · rw [hd, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hle : R.base x ≤ d := Finset.single_le_sum (fun y _ => hb y) hx
    have hx0 := le_antisymm (hle.trans_eq hd) (hb x)
    rw [hx0, zero_mul]
  · exact div_mul_cancel₀ _ hd

private theorem sum_fiberwise (h : Ω → ℝ) :
    (∑ e ∈ @Finset.image _ _ (Classical.decEq _) R.observe Finset.univ,
      ∑ x ∈ @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e, h x) = ∑ x, h x := by
  classical
  exact @Finset.sum_fiberwise_of_maps_to _ _ _ _ _ _ (Classical.decEq _) R.observe
    (fun x hx => Finset.mem_image_of_mem R.observe hx) h

/-- Integrating over the interior reweights the collar mass by its conditional
acceptance. This includes fibers of zero base mass. -/
theorem sum_observed_full_eq_acceptance (hb : ∀ x, 0 ≤ R.base x) (E : Exterior → Prop) :
    (by classical exact ∑ x, if E (R.observe x) then R.fullWeight x else 0) =
      (by classical exact ∑ x, if E (R.observe x) then R.acceptance (R.observe x) * R.outerWeight x else 0) := by
  classical
  rw [← R.sum_fiberwise (fun x => if E (R.observe x) then R.fullWeight x else 0),
    ← R.sum_fiberwise (fun x => if E (R.observe x) then R.acceptance (R.observe x) * R.outerWeight x else 0)]
  apply Finset.sum_congr rfl
  intro e _
  let S := @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e
  have hExt (x : Ω) (hx : x ∈ S) : R.observe x = e :=
    (@Gibbs.mem_fiber _ _ _ (Classical.decEq _) R.observe e x).mp hx
  by_cases he : E e
  · calc
      _ = R.outer e * ∑ x ∈ S, R.base x * R.inner x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [hExt x hx, if_pos he, fullWeight, outerWeight]
        ring
      _ = (R.acceptance e * R.outer e) * ∑ x ∈ S, R.base x := by
        rw [← R.acceptance_mul_fiberMass hb e]
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [hExt x hx, if_pos he, outerWeight]
        ring
  · have lhs : (∑ x ∈ S, if E (R.observe x) then R.fullWeight x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact if_neg (fun h => he (hExt x hx ▸ h))
    have rhs : (∑ x ∈ S, if E (R.observe x) then R.acceptance (R.observe x) * R.outerWeight x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact if_neg (fun h => he (hExt x hx ▸ h))
    exact lhs.trans rhs.symm

theorem fullPartition_eq_sum_acceptance (hb : ∀ x, 0 ≤ R.base x) :
    R.fullPartition = ∑ x, R.acceptance (R.observe x) * R.outerWeight x := by
  simpa only [fullPartition, if_true] using R.sum_observed_full_eq_acceptance hb (fun _ => True)

theorem meanAcceptance_eq_outer_expectation (hb : ∀ x, 0 ≤ R.base x) :
    R.meanAcceptance = (∑ x, R.acceptance (R.observe x) * R.outerWeight x) / R.outerPartition := by
  unfold meanAcceptance
  rw [R.fullPartition_eq_sum_acceptance hb]

/-- The collar Radon–Nikodym identity of Lemma 6.4 on all collar events. -/
theorem fullProbability_observed_eq (hb : ∀ x, 0 ≤ R.base x) (hOut : 0 < R.outerPartition)
    (E : Exterior → Prop) :
    R.fullProbability (fun x => E (R.observe x)) =
      (by classical
        exact (∑ x, if E (R.observe x) then
          R.acceptance (R.observe x) * (R.outerWeight x / R.outerPartition) else 0) / R.meanAcceptance) := by
  classical
  unfold fullProbability Gibbs.probabilityOn
  rw [Finset.sum_filter, R.sum_observed_full_eq_acceptance hb E]
  have hSum : (∑ x, if E (R.observe x) then
      R.acceptance (R.observe x) * (R.outerWeight x / R.outerPartition) else 0) =
      (∑ x, if E (R.observe x) then R.acceptance (R.observe x) * R.outerWeight x else 0) /
        R.outerPartition := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : E (R.observe x) <;> simp [he, mul_div_assoc]
  rw [hSum, meanAcceptance, div_div_div_cancel_right₀ hOut.ne']
  rfl

/-- A bound for the full-law probability that the accepted collar has a
small conditional acceptance. -/
theorem fullProbability_small_acceptance_le (hb : ∀ x, 0 ≤ R.base x)
    (ho : ∀ e, 0 ≤ R.outer e) (hOut : 0 < R.outerPartition)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) (hLower : κ ≤ R.meanAcceptance) :
    R.fullProbability (fun x => R.acceptance (R.observe x) ≤ δ) ≤ δ / κ := by
  classical
  rw [R.fullProbability_observed_eq hb hOut (fun e => R.acceptance e ≤ δ)]
  have hMean := hκ.trans_le hLower
  have hWeight (x : Ω) : 0 ≤ R.outerWeight x / R.outerPartition :=
    div_nonneg (mul_nonneg (hb x) (ho _)) hOut.le
  have hSum : (∑ x, R.outerWeight x / R.outerPartition) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hOut.ne'
  have hPart : (∑ x, if R.acceptance (R.observe x) ≤ δ then
      R.acceptance (R.observe x) * (R.outerWeight x / R.outerPartition) else 0) ≤ δ := by
    calc
      _ ≤ ∑ x, δ * (R.outerWeight x / R.outerPartition) := by
        apply Finset.sum_le_sum
        intro x _
        split
        · exact mul_le_mul_of_nonneg_right ‹_› (hWeight x)
        · exact mul_nonneg hδ (hWeight x)
      _ = _ := by rw [← Finset.mul_sum, hSum, mul_one]
  exact (div_le_div_of_nonneg_right hPart hMean.le).trans
    (div_le_div_of_nonneg_left hδ hκ hLower)

/-- A region of full inner acceptance gives a lower bound on the average
acceptance after the exterior tilt. -/
theorem outerProbability_le_mean_of_inner_eq_one (hb : ∀ x, 0 ≤ R.base x)
    (ho : ∀ e, 0 ≤ R.outer e) (hi : ∀ x, 0 ≤ R.inner x)
    (hOut : 0 < R.outerPartition) (E : Ω → Prop) (hE : ∀ x, E x → R.inner x = 1) :
    R.outerProbability E ≤ R.meanAcceptance := by
  classical
  unfold outerProbability Gibbs.probabilityOn meanAcceptance
  rw [Finset.sum_filter]
  apply div_le_div_of_nonneg_right _ hOut.le
  apply Finset.sum_le_sum
  intro x _
  split
  · rw [fullWeight, hE x ‹_›, mul_one]
  · exact mul_nonneg (mul_nonneg (hb x) (ho _)) (hi x)

/-- The base conditional law on a collar fiber is unchanged by a nonzero
tilt determined by that collar. -/
theorem outer_given_observation_eq_base (e : Exterior) (he : R.outer e ≠ 0)
    (E : Ω → Prop) [DecidablePred E] :
    let S := @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e
    Gibbs.probabilityOn S R.outerWeight E = Gibbs.probabilityOn S R.base E := by
  intro S
  have hSum (T : Finset Ω) (hT : T ⊆ S) : (∑ x ∈ T, R.outerWeight x) =
      (∑ x ∈ T, R.base x) * R.outer e := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have heq : R.observe x = e := (@Gibbs.mem_fiber _ _ _ (Classical.decEq _) R.observe e x).mp (hT hx)
    simp only [outerWeight, heq]
  unfold Gibbs.probabilityOn
  rw [hSum (S.filter E) (Finset.filter_subset _ _), hSum S (Finset.Subset.refl _),
    mul_div_mul_right _ _ he]

/-- Conditional on a collar with positive acceptance, its full interior
probability is bounded by the base probability divided by the acceptance. -/
theorem full_given_observation_le_base_div_acceptance
    (hb : ∀ x, 0 ≤ R.base x) (hi : ∀ x, R.inner x ≤ 1)
    (e : Exterior) (he : R.outer e ≠ 0) (hA : 0 < R.acceptance e)
    (E : Ω → Prop) [DecidablePred E] :
    let S := @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e
    Gibbs.probabilityOn S R.fullWeight E ≤ Gibbs.probabilityOn S R.base E / R.acceptance e := by
  intro S
  let p := ∑ x ∈ S, R.base x
  let q := ∑ x ∈ S, R.base x * R.inner x
  have hp : 0 < p := by
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun x _ => hb x))
    intro h
    have hp0 : 0 = p := h
    change 0 < q / p at hA
    rw [← hp0, div_zero] at hA
    exact (lt_irrefl 0) hA
  have hq : 0 < q := (div_pos_iff_of_pos_right hp).mp hA
  have hSum (T : Finset Ω) (hT : T ⊆ S) : (∑ x ∈ T, R.fullWeight x) =
      (∑ x ∈ T, R.base x * R.inner x) * R.outer e := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have heq : R.observe x = e := (@Gibbs.mem_fiber _ _ _ (Classical.decEq _) R.observe e x).mp (hT hx)
    simp only [fullWeight, outerWeight, heq]
    ring
  unfold Gibbs.probabilityOn
  rw [hSum (S.filter E) (Finset.filter_subset _ _), hSum S (Finset.Subset.refl _),
    mul_div_mul_right _ _ he]
  change (∑ x ∈ S.filter E, R.base x * R.inner x) / q ≤ ((∑ x ∈ S.filter E, R.base x) / p) / (q / p)
  rw [div_div_div_cancel_right₀ hp.ne']
  apply div_le_div_of_nonneg_right _ hq.le
  exact Finset.sum_le_sum fun x _ => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hi x) (hb x)

/-- Average the conditional probability bound over good collars and pay for
the low-acceptance collars with their exact reweighting bound. -/
theorem fullProbability_le_uniform_base_bound
    (hb : ∀ x, 0 ≤ R.base x) (ho : ∀ e, 0 ≤ R.outer e)
    (hi₀ : ∀ x, 0 ≤ R.inner x) (hi₁ : ∀ x, R.inner x ≤ 1)
    (hOut : 0 < R.outerPartition) {κ δ K : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hK : 0 ≤ K) (hLower : κ ≤ R.meanAcceptance)
    (E : Ω → Prop)
    (hBase : ∀ e, δ < R.acceptance e →
      @Gibbs.probabilityOn _ (@Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e)
        R.base E (Classical.decPred E) ≤ K) :
    R.fullProbability E ≤ δ / κ + K / δ := by
  classical
  letI : DecidablePred E := Classical.decPred E
  let good (e : Exterior) := δ < R.acceptance e
  let bad (x : Ω) := R.acceptance (R.observe x) ≤ δ
  let keys := @Finset.image _ _ (Classical.decEq _) R.observe Finset.univ
  let T (x : Ω) := if E x then R.fullWeight x else 0
  let U (x : Ω) := (if bad x then R.fullWeight x else 0) + (K / δ) * R.fullWeight x
  have hZ : 0 < R.fullPartition := (div_pos_iff_of_pos_right hOut).mp (hκ.trans_le hLower)
  have hW (x : Ω) : 0 ≤ R.fullWeight x := mul_nonneg (mul_nonneg (hb x) (ho _)) (hi₀ x)
  have hLocal : ∀ e ∈ keys,
      (∑ x ∈ @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e, T x) ≤
        ∑ x ∈ @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e, U x := by
    intro e _
    let S := @Gibbs.fiber _ _ _ (Classical.decEq _) R.observe e
    have hObs (x : Ω) (hx : x ∈ S) : R.observe x = e :=
      (@Gibbs.mem_fiber _ _ _ (Classical.decEq _) R.observe e x).mp hx
    have hSmall : (∑ x ∈ S, T x) ≤ ∑ x ∈ S, R.fullWeight x := by
      apply Finset.sum_le_sum
      intro x _
      unfold T
      split
      · exact le_rfl
      · exact hW x
    by_cases hg : good e
    · have hNo : ¬R.acceptance e ≤ δ := not_le_of_gt hg
      have hUSum : (∑ x ∈ S, U x) = (K / δ) * ∑ x ∈ S, R.fullWeight x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [U, bad, hObs x hx, if_neg hNo, zero_add]
      change (∑ x ∈ S, T x) ≤ ∑ x ∈ S, U x
      rw [hUSum]
      rcases (Finset.sum_nonneg (fun x (_ : x ∈ S) => hW x)).lt_or_eq with hPos | hZero
      · have hOuter : R.outer e ≠ 0 := by
          intro he
          have hSum : (∑ x ∈ S, R.fullWeight x) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            simp [fullWeight, outerWeight, hObs x hx, he]
          rw [hSum] at hPos
          exact (lt_irrefl 0) hPos
        have hCond := R.full_given_observation_le_base_div_acceptance hb hi₁ e hOuter
          (hδ.trans hg) E
        have hC := hCond.trans ((div_le_div_of_nonneg_right (hBase e hg) (hδ.trans hg).le).trans
          (div_le_div_of_nonneg_left hK hδ hg.le))
        apply (div_le_iff₀ hPos).mp
        simpa only [probabilityOn, Finset.sum_filter, T] using hC
      · rw [← hZero, mul_zero]
        exact hSmall.trans_eq hZero.symm
    · have he : R.acceptance e ≤ δ := not_lt.mp hg
      apply hSmall.trans
      apply Finset.sum_le_sum
      intro x hx
      have hh : R.fullWeight x ≤ R.fullWeight x + (K / δ) * R.fullWeight x :=
        le_add_of_nonneg_right (mul_nonneg (div_nonneg hK hδ.le) (hW x))
      simpa only [U, bad, hObs x hx, if_pos he] using hh
  have hAll : (∑ x, T x) ≤ ∑ x, U x := by
    rw [← R.sum_fiberwise T, ← R.sum_fiberwise U]
    exact Finset.sum_le_sum hLocal
  have hP : R.fullProbability E ≤ R.fullProbability bad + K / δ := by
    unfold fullProbability probabilityOn
    change _ ≤ _ / R.fullPartition + _
    apply (div_le_iff₀ hZ).mpr
    rw [add_mul, div_mul_cancel₀ _ hZ.ne']
    simpa only [Finset.sum_filter, T, U, Finset.sum_add_distrib, ← Finset.mul_sum, fullPartition] using hAll
  exact hP.trans (add_le_add_left (R.fullProbability_small_acceptance_le hb ho hOut hκ hδ.le hLower) _)

end CollarWeights

end

end SixVertexJams.Gibbs

import SixVertexJams.DeletionWeights
import SixVertexJams.TraceWeight
import SixVertexJams.TraceExpectation
import SixVertexJams.ProbeBounds

/-!
# The two-shift partition function

The two corner states split the sum over enlarged configurations into an
unperturbed bulk contribution and the sum over admissible traces.
-/

namespace SixVertexJams.Deletion

open Set
open scoped BigOperators

noncomputable section

instance {N : ℕ} : Fintype (Extension N) :=
  Fintype.ofEquiv (Configuration (N + 1)) (configurationEquiv N)

instance {N : ℕ} : Fintype (AdmissibleTrace N) := by
  let f : AdmissibleTrace N → Configuration N × Trace N := fun Q => (Q.base,Q.trace)
  letI : Finite (AdmissibleTrace N) := Finite.of_injective f fun _ _ h =>
    AdmissibleTrace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Fintype.ofFinite (AdmissibleTrace N)

abbrev RightExtension (N : ℕ) := { E : Extension N // E.outer 0 = Fin.last N }

/-- An outer path which turns at the added corner is forced to run along
the right column for the rest of the grid. -/
def extendRight {N : ℕ} (σ : Configuration N) : RightExtension N :=
  ⟨⟨Configuration.pathCoordinatesEquiv N σ, fun _ => Fin.last N, monotone_const, rfl,
    fun _ => Fin.castSucc_lt_last _, fun _ => Fin.le_last _⟩, rfl⟩

def rightExtensionEquiv (N : ℕ) : RightExtension N ≃ Configuration N where
  toFun E := E.val.baseConfiguration
  invFun := extendRight
  left_inv E := by
    apply Subtype.ext
    apply Extension.ext
    · exact E.val.coordinates_baseConfiguration
    · funext k
      exact (E.val.constant_outer_of_startsRight E.prop k).symm
  right_inv σ := (Configuration.pathCoordinatesEquiv N).symm_apply_apply σ

private theorem not_startsRight_iff {N : ℕ} (E : Extension N) :
    ¬ E.outer 0 = Fin.last N ↔ (E.outer 0).val < N := by
  rw [Fin.ext_iff]
  have h := (E.outer 0).isLt
  change (¬ (E.outer 0).val = N) ↔ (E.outer 0).val < N
  omega

def branchEquiv (n : ℕ) : Configuration (n + 2) ≃
    Configuration (n + 1) ⊕ AdmissibleTrace (n + 1) :=
  (configurationEquiv (n + 1)).trans <|
    (Equiv.sumCompl (fun E : Extension (n + 1) => E.outer 0 = Fin.last (n + 1))).symm.trans <|
    Equiv.sumCongr (rightExtensionEquiv (n + 1))
      ((Equiv.subtypeEquivRight not_startsRight_iff).trans (emptyExtensionEquivAdmissibleTrace n))

theorem AdmissibleTrace.baseConfiguration_extension {n : ℕ} (Q : AdmissibleTrace (n + 1)) :
    Q.extension.baseConfiguration = Q.base :=
  (Configuration.pathCoordinatesEquiv (n + 1)).symm_apply_apply Q.base

theorem AdmissibleTrace.trace_extension {n : ℕ} (Q : AdmissibleTrace (n + 1)) :
    Q.extension.trace Q.trace.startsInside = Q.trace := by
  apply Trace.ext
  rfl

/-- Split any sum on the enlarged grid according to its corner state. -/
theorem sum_branch {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Configuration (n + 2) → M) :
    (∑ σ, f σ) = (∑ σ : Configuration (n + 1), f (extendRight σ).val.enlarged) +
      ∑ Q : AdmissibleTrace (n + 1), f Q.extension.enlarged := by
  classical
  let g : Configuration (n + 1) ⊕ AdmissibleTrace (n + 1) → M :=
    Sum.elim (fun σ => f (extendRight σ).val.enlarged) (fun Q => f Q.extension.enlarged)
  change (∑ σ, f σ) = (∑ a, g (Sum.inl a)) + ∑ b, g (Sum.inr b)
  rw [← Fintype.sum_sum_type g]
  apply Fintype.sum_equiv (branchEquiv n) f g
  intro σ
  suffices h : g = f ∘ (branchEquiv n).symm by
    rw [h, Function.comp_apply, Equiv.symm_apply_apply]
  funext b
  cases b <;> rfl

def deletionNormalizer (N : ℕ) (P : Spectral.Parameters) (ξ ζ : ℝ) : ℝ :=
  P.c * (P.bAt ξ * P.bAt ζ) ^ N

theorem deletionNormalizer_pos (N : ℕ) (P : Spectral.Parameters) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus) : 0 < deletionNormalizer N P ξ ζ :=
  mul_pos P.c_pos (pow_pos (mul_pos (P.bAt_pos hξ) (P.bAt_pos hζ)) _)

private theorem emptyStrip_ratio {N : ℕ} (P : Spectral.Parameters) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (T : Trace N) :
    P.aAt (ξ + ζ) * (P.bAt ξ ^ (T.column 0).val * P.c * P.aAt ξ ^ T.offset) *
      (P.aAt ζ ^ T.exitRow.val * P.c * P.bAt ζ ^ (N - 1 - T.exitRow.val)) /
      deletionNormalizer N P ξ ζ =
    (P.c * P.aAt (ξ + ζ) / (P.bAt ξ * P.bAt ζ)) *
      (P.aAt ξ / P.bAt ξ) ^ T.offset * (P.aAt ζ / P.bAt ζ) ^ T.exitRow.val := by
  have hStart := T.startsInside
  have hExit := T.exitRow.isLt
  have hℓ : N = (T.column 0).val + T.offset + 1 := by unfold Trace.offset; omega
  have hl : N = (N - 1 - T.exitRow.val) + T.exitRow.val + 1 := by omega
  have hbξ : P.bAt ξ ^ N = P.bAt ξ ^ (T.column 0).val * P.bAt ξ ^ T.offset * P.bAt ξ := by
    conv_lhs => rw [hℓ]
    rw [pow_succ, pow_add]
  have hbζ : P.bAt ζ ^ N = P.bAt ζ ^ (N - 1 - T.exitRow.val) * P.bAt ζ ^ T.exitRow.val *
      P.bAt ζ := by
    conv_lhs => rw [hl]
    rw [pow_succ, pow_add]
  unfold deletionNormalizer
  rw [mul_pow, hbξ, hbζ]
  simp only [div_pow]
  field_simp [(P.bAt_pos hξ).ne', (P.bAt_pos hζ).ne', P.c_pos.ne']

theorem twoShiftWeight_trace_ratio {n : ℕ} (P : Spectral.Parameters) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (Q : AdmissibleTrace (n + 1)) :
    twoShiftWeight P ξ ζ Q.extension.enlarged / deletionNormalizer (n + 1) P ξ ζ =
      (P.c * P.aAt (ξ + ζ) / (P.bAt ξ * P.bAt ζ)) *
        (P.aAt ξ / P.bAt ξ) ^ Q.trace.offset * (P.aAt ζ / P.bAt ζ) ^ Q.trace.exitRow.val *
        Q.trace.isolatedWeight P.weights *
        Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset P.weights.contactFactor *
        Configuration.weight P.weights Q.base := by
  let E := Q.extension
  let h : (E.outer 0).val < n + 1 := Q.trace.startsInside
  have he : E.trace h = Q.trace := Q.trace_extension
  have hb : E.baseConfiguration = Q.base := Q.baseConfiguration_extension
  change twoShiftWeight P ξ ζ E.enlarged / _ = _
  rw [twoShiftWeight_factor, cornerFactor, E.corner_empty_of_startsInside h,
    spectralWeight_empty, E.bottomFactor_startsInside h P hξ, E.rightFactor_startsInside h P ζ,
    E.bulkFactor_startsInside h, he, hb, Q.trace.bulkWeight_eq_isolatedWeight,
    Probe.acceptanceMass_eq_of_admissible _ _ _ _ Q.admissible]
  have hStart : E.outer 0 = Q.trace.column 0 := rfl
  rw [hStart]
  calc
    _ = (P.aAt (ξ + ζ) * (P.bAt ξ ^ (Q.trace.column 0).val * P.c * P.aAt ξ ^ Q.trace.offset) *
          (P.aAt ζ ^ Q.trace.exitRow.val * P.c *
            P.bAt ζ ^ (n + 1 - 1 - Q.trace.exitRow.val)) /
        deletionNormalizer (n + 1) P ξ ζ) * Q.trace.isolatedWeight P.weights *
        P.weights.contactFactor ^ (Probe.contactSites Q.base Q.trace.walk Q.trace.offset).card *
        Configuration.weight P.weights Q.base := by ring
    _ = _ := by rw [emptyStrip_ratio P hξ hζ]

/-- The contribution of the empty corner under the actual two tilts,
expressed as a walk probability and acceptance factor. -/
theorem twoShiftWeight_trace_probe {n : ℕ} (P : Spectral.Parameters) {lam k : ℝ}
    (hlam : 0 < lam) (hlamk : 0 < lam + k) (Q : AdmissibleTrace (n + 1)) :
    let ξ := P.inverse (lam + k)
    let ζ := P.gammaMinus - P.inverse lam
    twoShiftWeight P ξ ζ Q.extension.enlarged / deletionNormalizer (n + 1) P ξ ζ =
      -(1 - Real.exp (-k)) * Real.exp (-k * (Q.trace.offset : ℝ)) *
        Q.trace.matchingProbability P.weights lam *
        Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset P.weights.contactFactor *
        Configuration.weight P.weights Q.base := by
  dsimp only
  let ξ := P.inverse (lam + k)
  let ζ := P.gammaMinus - P.inverse lam
  let W := P.weights
  change twoShiftWeight P ξ ζ Q.extension.enlarged / _ = _
  have hξ := P.inverse_mem_open hlamk
  have hζ := P.complement_mem (P.inverse_mem_open hlam)
  have hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hζ' : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hζ.1, hζ.2⟩
  have hU : P.aAt ξ / P.bAt ξ = W.straightRatio⁻¹ * Real.exp (-(lam + k)) := by
    rw [P.aAt_div_bAt hξ', P.tilt_inverse hlamk.le]
    simp [W, Spectral.Parameters.weights, Weights.straightRatio, div_eq_mul_inv, mul_comm]
  have hTiltζ : P.tilt ζ = rowFreeEnergy W lam := by
    dsimp [ζ]
    rw [P.tilt_complement (P.inverse_mem_open hlam), P.tilt_inverse hlam.le]
  have hV : P.aAt ζ / P.bAt ζ = Real.exp (-rowFreeEnergy W lam) / W.straightRatio := by
    rw [P.aAt_div_bAt hζ', hTiltζ]
    simp [W, Spectral.Parameters.weights, Weights.straightRatio, div_eq_mul_inv, mul_comm]
  have hCorner := P.probe_corner_prefactor hlam hlamk
  change P.c * P.aAt (ξ + ζ) / (P.bAt ξ * P.bAt ζ) =
    -(1 - Real.exp (-rowFreeEnergy W lam)) * (1 - Real.exp (-k)) / W.turnRatio at hCorner
  rw [twoShiftWeight_trace_ratio P hξ' hζ', hU, hV, hCorner]
  have hIso := Q.trace.isolatedWeight_transform W hlam k
  linear_combination -(1 - Real.exp (-k)) *
    Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset W.contactFactor *
    Configuration.weight W Q.base * hIso

/-- Sum the frozen-corner contribution and the exact normalized
contribution of all admissible traces. -/
theorem twoShiftPartition_trace_sum {n : ℕ} (P : Spectral.Parameters) {lam k : ℝ}
    (hlam : 0 < lam) (hlamk : 0 < lam + k) :
    let ξ := P.inverse (lam + k)
    let ζ := P.gammaMinus - P.inverse lam
    twoShiftPartition (n + 1) P ξ ζ / deletionNormalizer (n + 1) P ξ ζ =
      Configuration.partition (n + 1) P.weights -
        (1 - Real.exp (-k)) * ∑ Q : AdmissibleTrace (n + 1),
          Real.exp (-k * (Q.trace.offset : ℝ)) * Q.trace.matchingProbability P.weights lam *
          Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset P.weights.contactFactor *
          Configuration.weight P.weights Q.base := by
  dsimp only
  let ξ := P.inverse (lam + k)
  let ζ := P.gammaMinus - P.inverse lam
  change twoShiftPartition (n + 1) P ξ ζ / _ = _
  have hξ := P.inverse_mem_open hlamk
  have hζ := P.complement_mem (P.inverse_mem_open hlam)
  have hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hζ' : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hζ.1, hζ.2⟩
  unfold twoShiftPartition
  rw [Finset.sum_div, sum_branch]
  have hTurn (σ : Configuration (n + 1)) :
      twoShiftWeight P ξ ζ (extendRight σ).val.enlarged / deletionNormalizer (n + 1) P ξ ζ =
        Configuration.weight P.weights σ := by
    rw [(extendRight σ).val.twoShiftWeight_startsRight (extendRight σ).prop P hξ']
    have hBase : (extendRight σ).val.baseConfiguration = σ :=
      (rightExtensionEquiv (n + 1)).apply_symm_apply σ
    rw [hBase]
    change deletionNormalizer (n + 1) P ξ ζ * _ / _ = _
    exact mul_div_cancel_left₀ _ (deletionNormalizer_pos _ P hξ' hζ').ne'
  have hTrace (Q : AdmissibleTrace (n + 1)) :
      twoShiftWeight P ξ ζ Q.extension.enlarged / deletionNormalizer (n + 1) P ξ ζ =
        -(1 - Real.exp (-k)) * Real.exp (-k * (Q.trace.offset : ℝ)) *
          Q.trace.matchingProbability P.weights lam *
          Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset P.weights.contactFactor *
          Configuration.weight P.weights Q.base := twoShiftWeight_trace_probe P hlam hlamk Q
  change (∑ σ : Configuration (n + 1),
    twoShiftWeight P ξ ζ (extendRight σ).val.enlarged / deletionNormalizer (n + 1) P ξ ζ) +
    (∑ Q : AdmissibleTrace (n + 1),
      twoShiftWeight P ξ ζ Q.extension.enlarged / deletionNormalizer (n + 1) P ξ ζ) = _
  simp only [hTurn, hTrace]
  unfold Configuration.partition
  let f (Q : AdmissibleTrace (n + 1)) :=
    Real.exp (-k * (Q.trace.offset : ℝ)) * Q.trace.matchingProbability P.weights lam *
      Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset P.weights.contactFactor *
      Configuration.weight P.weights Q.base
  let a := 1 - Real.exp (-k)
  have hSum :
      (∑ Q : AdmissibleTrace (n + 1), -a * Real.exp (-k * (Q.trace.offset : ℝ)) *
        Q.trace.matchingProbability P.weights lam *
        Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset P.weights.contactFactor *
          Configuration.weight P.weights Q.base) = -(a * ∑ Q, f Q) := by
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    unfold f
    ring
  change (∑ σ, Configuration.weight P.weights σ) + _ =
    (∑ σ, Configuration.weight P.weights σ) - a * ∑ Q, f Q
  rw [hSum, sub_eq_add_neg]

/-- Changing between an admissible trace and its base-indexed form. -/
def admissibleTraceSigma (N : ℕ) : AdmissibleTrace N ≃
    (Σ σ : Configuration N, AllowedTrace σ) where
  toFun Q := ⟨Q.base, Q.trace, Q.admissible⟩
  invFun Q := ⟨Q.1, Q.2.val, Q.2.prop⟩
  left_inv Q := by cases Q; rfl
  right_inv Q := by rcases Q with ⟨_,⟨_,_⟩⟩; rfl

private theorem exp_offset (k : ℝ) (l : ℕ) :
    Real.exp (-k * (l : ℝ)) = Real.exp (-k) ^ l := by
  rw [mul_comm, Real.exp_nat_mul]

/-- The unnormalized mean rejection transform written as the base
partition function minus its total accepted-trace contribution. -/
theorem weightedRejection_eq_trace_sum {n : ℕ} (W : Weights) {lam : ℝ}
    (hlam : 0 < lam) (k : ℝ) :
    (∑ σ : Configuration (n + 1), Configuration.weight W σ *
      Probe.expRejectionTransform σ W lam k) =
    Configuration.partition (n + 1) W -
      (1 - Real.exp (-k)) * ∑ Q : AdmissibleTrace (n + 1),
        Real.exp (-k * (Q.trace.offset : ℝ)) * Q.trace.matchingProbability W lam *
        Probe.acceptanceMass Q.base Q.trace.walk Q.trace.offset W.contactFactor *
        Configuration.weight W Q.base := by
  classical
  have hOne (σ : Configuration (n + 1)) :
      Probe.expRejectionTransform σ W lam k = 1 - (1 - Real.exp (-k)) *
        ∑ T : AllowedTrace σ, Real.exp (-k * (T.val.offset : ℝ)) *
          T.val.matchingProbability W lam *
          Probe.acceptanceMass σ T.val.walk T.val.offset W.contactFactor := by
    rw [Probe.expRejectionTransform_eq_tail σ W hlam]
    simp only [exp_offset]
    rw [sum_offsets_expectation_eq_trace_sum σ W lam W.contactFactor
      (fun l => Real.exp (-k) ^ l)]
    apply congrArg (fun x : ℝ => 1 - (1 - Real.exp (-k)) * x)
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Probe.acceptanceMass_eq_of_admissible _ _ _ _ T.prop]
  simp_rw [hOne, mul_sub, mul_one, mul_left_comm (Configuration.weight W _) (1 - Real.exp (-k))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change Configuration.partition (n + 1) W - _ =
    Configuration.partition (n + 1) W - _
  congr 2
  simp_rw [Finset.mul_sum]
  let g (u : Σ σ : Configuration (n + 1), AllowedTrace σ) :=
    Configuration.weight W u.1 *
      (Real.exp (-k * (u.2.val.offset : ℝ)) * u.2.val.matchingProbability W lam *
        Probe.acceptanceMass u.1 u.2.val.walk u.2.val.offset W.contactFactor)
  change (∑ σ : Configuration (n + 1), ∑ T : AllowedTrace σ, g ⟨σ,T⟩) = _
  rw [← Fintype.sum_sigma g]
  apply Fintype.sum_equiv (admissibleTraceSigma (n + 1)).symm
  rintro ⟨σ, ⟨T, hT⟩⟩
  dsimp [admissibleTraceSigma,g]
  ring

/-- Proposition 2.7, equation (2.26), with (N=n+1). The finite capped
walk represents the original law because clipping preserves acceptance. -/
theorem twoShiftPartition_eq_meanRejection {n : ℕ} (P : Spectral.Parameters)
    {lam k : ℝ} (hlam : 0 < lam) (hlamk : 0 < lam + k) :
    let ξ := P.inverse (lam + k)
    let ζ := P.gammaMinus - P.inverse lam
    twoShiftPartition (n + 1) P ξ ζ /
      (deletionNormalizer (n + 1) P ξ ζ * Configuration.partition (n + 1) P.weights) =
        Probe.meanRejectionTransform P.weights n lam k := by
  dsimp only
  rw [div_mul_eq_div_div, twoShiftPartition_trace_sum P hlam hlamk,
    ← weightedRejection_eq_trace_sum P.weights hlam, Finset.sum_div]
  unfold Probe.meanRejectionTransform
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold Configuration.probability
  ring

end

end SixVertexJams.Deletion

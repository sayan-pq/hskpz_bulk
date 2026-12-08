import SixVertexJams.ProbeBridgeBrownianPrefix

/-!
# Continuous completion of a conditioned prefix

The path on the discarded terminal interval is replaced by the straight
segment to the prescribed endpoint.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Brownian
open scoped Topology ENNReal BigOperators

noncomputable section

/-- Constrain a real parameter to a unit time. -/
def clippedTime (x : ℝ) : UnitTime := ⟨clipUnit x, clipUnit_nonneg x, clipUnit_le_one x⟩

theorem continuous_clippedTime : Continuous clippedTime := by
  apply Continuous.subtype_mk
  unfold clipUnit
  exact continuous_const.min (continuous_const.max continuous_id)

theorem continuous_clipUnit : Continuous clipUnit :=
  continuous_subtype_val.comp continuous_clippedTime

/-- On `[0,a]` follow the normalized prefix, then interpolate to `b` on `[a,1]`. -/
def completePrefix (a b : ℝ) (p : UnitPath) : UnitPath :=
  ⟨fun s => p (clippedTime ((s : ℝ) / a)) +
    (b - p unitTimeOne) * clipUnit (((s : ℝ) - a) / (1 - a)), by
    exact (p.continuous.comp (continuous_clippedTime.comp (continuous_subtype_val.div_const _))).add
      (continuous_const.mul (continuous_clipUnit.comp ((continuous_subtype_val.sub continuous_const).div_const _)))⟩

theorem continuous_completePrefix : Continuous
    (fun x : (Ioo (0 : ℝ) 1) × ℝ × UnitPath => completePrefix x.1 x.2.1 x.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := ((Ioo (0 : ℝ) 1) × ℝ × UnitPath) × UnitTime
  let t (x : X) := (x.2 : ℝ)
  let a (x : X) := (x.1.1 : ℝ)
  let b (x : X) := x.1.2.1
  let p (x : X) := x.1.2.2
  have ht : Continuous t := continuous_subtype_val.comp continuous_snd
  have ha : Continuous a := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hb : Continuous b := by fun_prop
  have hp : Continuous p := by fun_prop
  have ha₀ (x : X) : a x ≠ 0 := x.1.1.property.1.ne'
  have ha₁ (x : X) : 1 - a x ≠ 0 := (sub_pos.mpr x.1.1.property.2).ne'
  change Continuous (fun x : X => p x (clippedTime (t x / a x)) +
    (b x - p x unitTimeOne) * clipUnit ((t x - a x) / (1 - a x)))
  apply Continuous.add
  · exact continuous_eval.comp (hp.prodMk
      (continuous_clippedTime.comp (ht.div ha ha₀)))
  · exact (hb.sub ((continuous_eval_const (x := unitTimeOne)).comp hp)).mul
      (continuous_clipUnit.comp ((ht.sub ha).div (continuous_const.sub ha) ha₁))

theorem completePrefix_apply_le {a b : ℝ} (ha : a ∈ Ioo 0 1) (p : UnitPath)
    (s : UnitTime) (hs : (s : ℝ) ≤ a) :
    completePrefix a b p s = p ⟨(s : ℝ) / a, div_nonneg s.property.1 ha.1.le,
      (div_le_one ha.1).mpr hs⟩ := by
  change p (clippedTime ((s : ℝ) / a)) +
      (b - p unitTimeOne) * clipUnit (((s : ℝ) - a) / (1 - a)) = _
  rw [clipUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (sub_nonneg.mpr ha.2.le)), mul_zero, add_zero]
  exact congrArg p (Subtype.ext (clipUnit_of_unit (div_nonneg s.property.1 ha.1.le)
    ((div_le_one ha.1).mpr hs)))

theorem completePrefix_apply_ge {a b : ℝ} (ha : a ∈ Ioo 0 1) (p : UnitPath)
    (s : UnitTime) (hs : a ≤ (s : ℝ)) :
    completePrefix a b p s =
      let w := ((s : ℝ) - a) / (1 - a)
      (1 - w) * p unitTimeOne + w * b := by
  have hw := (sub_nonneg.mpr ha.2.le)
  have h₀ : 0 ≤ ((s : ℝ) - a) / (1 - a) := div_nonneg (sub_nonneg.mpr hs) hw
  have h₁ : ((s : ℝ) - a) / (1 - a) ≤ 1 := by
    apply (div_le_one (sub_pos.mpr ha.2)).mpr
    exact sub_le_sub_right s.property.2 _
  have hT : clippedTime ((s : ℝ) / a) = unitTimeOne :=
    Subtype.ext (clipUnit_of_one_le ((le_div_iff₀ ha.1).mpr (by rwa [one_mul])))
  change p (clippedTime ((s : ℝ) / a)) +
      (b - p unitTimeOne) * clipUnit (((s : ℝ) - a) / (1 - a)) = _
  rw [hT, clipUnit_of_unit h₀ h₁]
  dsimp only
  ring

theorem completePrefix_prefixPath_apply_le {a b : ℝ} (ha : a ∈ Ioo 0 1) (p : UnitPath)
    (s : UnitTime) (hs : (s : ℝ) ≤ a) :
    completePrefix a b (brownianPrefixPath a ha.1.le ha.2.le p) s = p s := by
  rw [completePrefix_apply_le ha _ s hs]
  apply congrArg p
  apply Subtype.ext
  change a * ((s : ℝ) / a) = (s : ℝ)
  field_simp [ha.1.ne']

theorem brownianPrefixPath_apply_one {a : ℝ} (ha : a ∈ Ioo 0 1) (p : UnitPath) :
    brownianPrefixPath a ha.1.le ha.2.le p unitTimeOne =
      p ⟨a, ha.1.le, ha.2.le⟩ := by
  apply congrArg p
  exact Subtype.ext (mul_one a)

/-- A uniform terminal oscillation bound controls the loss from a linear completion. -/
theorem dist_completePrefix_prefixPath_le {a b : ℝ} (ha : a ∈ Ioo 0 1) (p : UnitPath)
    {U : ℝ} (hU : 0 ≤ U) (hOsc : ∀ s : UnitTime, a ≤ (s : ℝ) → |p s - b| ≤ U) :
    dist p (completePrefix a b (brownianPrefixPath a ha.1.le ha.2.le p)) ≤ 2 * U := by
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2 * U)).mpr
  intro s
  simp only [ContinuousMap.sub_apply, Real.norm_eq_abs]
  by_cases hs : (s : ℝ) ≤ a
  · rw [completePrefix_prefixPath_apply_le ha p s hs, sub_self, abs_zero]
    positivity
  have hs' : a ≤ (s : ℝ) := le_of_not_ge hs
  have hX : |completePrefix a b (brownianPrefixPath a ha.1.le ha.2.le p) s - b| ≤ U := by
    rw [completePrefix_apply_ge ha _ s hs', brownianPrefixPath_apply_one ha]
    let w := ((s : ℝ) - a) / (1 - a)
    have hW : w ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha.2.le),
      (div_le_one (sub_pos.mpr ha.2)).mpr (sub_le_sub_right s.property.2 _)⟩
    change |(1 - w) * p ⟨a, ha.1.le, ha.2.le⟩ + w * b - b| ≤ U
    rw [show (1 - w) * p ⟨a, ha.1.le, ha.2.le⟩ + w * b - b =
      (1 - w) * (p ⟨a, ha.1.le, ha.2.le⟩ - b) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hW.2)]
    exact (mul_le_mul_of_nonneg_left (hOsc _ le_rfl) (sub_nonneg.mpr hW.2)).trans
      (mul_le_of_le_one_left hU (sub_le_self _ hW.1))
  exact (abs_sub_le _ b _).trans ((add_le_add (hOsc s hs')
    (by simpa only [abs_sub_comm] using hX)).trans_eq (by ring))

theorem walkInterpolation_prefix {l m : ℕ} (hl : 0 < l) (z : Fin (l + m) → ℝ) (t : UnitTime) :
    walkInterpolation z
      (prefixTime ((l : ℝ) / ((l + m : ℕ) : ℝ)) (by positivity)
        ((div_le_one (by exact_mod_cast (by omega : 0 < l + m))).mpr
          (by exact_mod_cast Nat.le_add_right l m)) t) =
    walkInterpolation (fun i : Fin l => z (Fin.castAdd m i)) t := by
  have hN : (((l + m : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (by omega : l + m ≠ 0)
  unfold walkInterpolation
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_add]
  have hHead (i : Fin l) : walkInterpolationWeight (l + m) (Fin.castAdd m i)
      (prefixTime ((l : ℝ) / ((l + m : ℕ) : ℝ)) (by positivity)
        ((div_le_one (by exact_mod_cast (by omega : 0 < l + m))).mpr
          (by exact_mod_cast Nat.le_add_right l m)) t) = walkInterpolationWeight l i t := by
    change clipUnit (((l + m : ℕ) : ℝ) * ((l : ℝ) / ((l + m : ℕ) : ℝ) * (t : ℝ)) - (i.val : ℝ)) = _
    congr 1
    change (((l + m : ℕ) : ℝ) * ((l : ℝ) / ((l + m : ℕ) : ℝ) * (t : ℝ)) - (i.val : ℝ)) =
      (l : ℝ) * (t : ℝ) - (i.val : ℝ)
    field_simp [hN]
  have hTail (i : Fin m) : walkInterpolationWeight (l + m) (Fin.natAdd l i)
      (prefixTime ((l : ℝ) / ((l + m : ℕ) : ℝ)) (by positivity)
        ((div_le_one (by exact_mod_cast (by omega : 0 < l + m))).mpr
          (by exact_mod_cast Nat.le_add_right l m)) t) = 0 := by
    change clipUnit (((l + m : ℕ) : ℝ) * ((l : ℝ) / ((l + m : ℕ) : ℝ) * (t : ℝ)) -
      ((l + i.val : ℕ) : ℝ)) = 0
    apply clipUnit_of_nonpos
    rw [show (((l + m : ℕ) : ℝ) * ((l : ℝ) / ((l + m : ℕ) : ℝ) * (t : ℝ))) =
      (l : ℝ) * (t : ℝ) by field_simp [hN]]
    exact sub_nonpos.mpr <| (mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2).trans
      (by exact_mod_cast Nat.le_add_right _ _)
  simp only [hHead, hTail, mul_zero, Finset.sum_const_zero, add_zero]

/-- A mesh-aligned prefix of the full path agrees with the standardized
prefix multiplied by the square root of its duration. -/
theorem scaledProbePath_prefix (W : Weights) {lam : ℝ} (hlam : 0 < lam) {l m : ℕ}
    (hl : 0 < l) (x : Fin (l + m) → ℕ) :
    brownianPrefixPath ((l : ℝ) / ((l + m : ℕ) : ℝ)) (by positivity)
      ((div_le_one (by exact_mod_cast (by omega : 0 < l + m))).mpr
        (by exact_mod_cast Nat.le_add_right l m)) (scaledProbePath W lam x) =
    Real.sqrt ((l : ℝ) / ((l + m : ℕ) : ℝ)) • scaledProbePath W lam
      (fun i : Fin l => x (Fin.castAdd m i)) := by
  ext t
  let ν := rowVariance ((W.c / W.b) ^ 2) lam
  let z (i : Fin (l + m)) := (x i : ℝ) - stepMean W lam
  have hν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr
    (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hlam)
  have hl₀ : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hl)
  have hN : 0 < Real.sqrt ((l + m : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < l + m))
  change (probeBlockScale W lam (l + m))⁻¹ * walkInterpolation z
      (prefixTime ((l : ℝ) / ((l + m : ℕ) : ℝ)) _ _ t) =
    Real.sqrt ((l : ℝ) / ((l + m : ℕ) : ℝ)) * ((probeBlockScale W lam l)⁻¹ *
      walkInterpolation (fun i : Fin l => z (Fin.castAdd m i)) t)
  rw [walkInterpolation_prefix hl, ← mul_assoc]
  congr 1
  change (Real.sqrt ν * Real.sqrt ((l + m : ℕ) : ℝ))⁻¹ =
    Real.sqrt ((l : ℝ) / ((l + m : ℕ) : ℝ)) * (Real.sqrt ν * Real.sqrt (l : ℝ))⁻¹
  rw [Real.sqrt_div (Nat.cast_nonneg l)]
  field_simp [hν.ne', hl₀.ne', hN.ne']

end

end SixVertexJams.Probe

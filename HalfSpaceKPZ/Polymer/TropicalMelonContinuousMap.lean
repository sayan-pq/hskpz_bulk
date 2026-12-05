module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeContinuousMap
public import HalfSpaceKPZ.Polymer.TropicalRankThreePathTransforms

/-! # Continuity and exact coordinate changes of the finite tropical melon -/

noncomputable section
public section

namespace HalfSpaceKPZ.Polymer

/-- An adjacent Pitman transform is continuous in the input paths. -/
theorem continuous_lineEnsembleTropicalPitmanPair (a : ℝ) (base : ℕ) :
    Continuous (fun f ↦ lineEnsembleTropicalPitmanPair f base a) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := (ℕ → C(ℝ,ℝ)) × ℝ
  have hf (j : ℕ) : Continuous (fun p : P ↦ p.1 j) := (continuous_apply j).comp continuous_fst
  have he : Continuous (fun p : P ↦ p.1 i p.2) :=
    continuous_eval.comp ((hf i).prodMk continuous_snd)
  have hMax : Continuous (fun p : P ↦ pitmanRunningMaximum (p.1 (base+1)-p.1 base) a p.2) :=
    (continuous_pitmanRunningMaximum_uncurry a).comp (((hf (base+1)).sub (hf base)).prodMk continuous_snd)
  change Continuous (fun p : P ↦ p.1 i p.2+
    (if i=base then pitmanRunningMaximum (p.1 (base+1)-p.1 base) a p.2
      else if i=base+1 then -(pitmanRunningMaximum (p.1 (base+1)-p.1 base) a p.2) else 0))
  split_ifs
  · exact he.add hMax
  · exact he.add hMax.neg
  · exact he.add continuous_const

theorem continuous_lineEnsembleTropicalPitmanSequence (a : ℝ) (order : List ℕ) :
    Continuous (fun f ↦ lineEnsembleTropicalPitmanSequence f a order) := by
  induction order with
  | nil => exact continuous_id
  | cons k order ih => exact ih.comp (continuous_lineEnsembleTropicalPitmanPair a k)

/-- At every finite width, the native tropical melon is continuous for
the product of the compact-open topologies. -/
theorem continuous_lineEnsembleTropicalMelon (a : ℝ) (base n : ℕ) :
    Continuous (fun f ↦ lineEnsembleTropicalMelon f base n a) :=
  continuous_lineEnsembleTropicalPitmanSequence a _

theorem lineEnsembleTropicalPitmanPair_comp (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (a : ℝ)
    (φ : C(ℝ,ℝ)) (hφ : Monotone φ) :
    lineEnsembleTropicalPitmanPair (fun i ↦ (f i).comp φ) base a =
      fun i ↦ (lineEnsembleTropicalPitmanPair f base (φ a) i).comp φ := by
  have hgap : (f (base+1)).comp φ-(f base).comp φ = (f (base+1)-f base).comp φ := by
    ext t
    rfl
  funext i
  ext t
  simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,ContinuousMap.comp_apply,hgap,
    pitmanRunningMaximum_comp _ _ hφ]

theorem lineEnsembleTropicalPitmanSequence_comp (f : ℕ → C(ℝ,ℝ)) (order : List ℕ)
    (a : ℝ) (φ : C(ℝ,ℝ)) (hφ : Monotone φ) :
    lineEnsembleTropicalPitmanSequence (fun i ↦ (f i).comp φ) a order =
      fun i ↦ (lineEnsembleTropicalPitmanSequence f (φ a) order i).comp φ := by
  induction order generalizing f with
  | nil => rfl
  | cons base order ih =>
    change lineEnsembleTropicalPitmanSequence
      (lineEnsembleTropicalPitmanPair (fun i ↦ (f i).comp φ) base a) a order = _
    rw [lineEnsembleTropicalPitmanPair_comp _ _ _ _ hφ]
    exact ih _

/-- A nondecreasing continuous time change commutes with the melon. -/
theorem lineEnsembleTropicalMelon_comp (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (a : ℝ)
    (φ : C(ℝ,ℝ)) (hφ : Monotone φ) :
    lineEnsembleTropicalMelon (fun i ↦ (f i).comp φ) base n a =
      fun i ↦ (lineEnsembleTropicalMelon f base n (φ a) i).comp φ :=
  lineEnsembleTropicalPitmanSequence_comp f _ a φ hφ

theorem lineEnsembleTropicalPitmanPair_affine (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (a : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : C(ℝ,ℝ)) :
    lineEnsembleTropicalPitmanPair (fun i ↦ c • f i+h) base a =
      fun i ↦ c • lineEnsembleTropicalPitmanPair f base a i+h := by
  have hgap : (c • f (base+1)+h)-(c • f base+h) = c • (f (base+1)-f base) := by
    ext t
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  funext i
  ext t
  simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,add_apply,smul_apply,smul_eq_mul,
    hgap,pitmanRunningMaximum_smul _ hc]
  split_ifs <;> ring

theorem lineEnsembleTropicalPitmanSequence_affine (f : ℕ → C(ℝ,ℝ)) (order : List ℕ)
    (a : ℝ) {c : ℝ} (hc : 0 ≤ c) (h : C(ℝ,ℝ)) :
    lineEnsembleTropicalPitmanSequence (fun i ↦ c • f i+h) a order =
      fun i ↦ c • lineEnsembleTropicalPitmanSequence f a order i+h := by
  induction order generalizing f with
  | nil => rfl
  | cons base order ih =>
    change lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair (fun i ↦ c • f i+h) base a)
      a order = _
    rw [lineEnsembleTropicalPitmanPair_affine _ _ _ hc h]
    exact ih _

/-- A common continuous trend and positive rescaling commute with the melon. -/
theorem lineEnsembleTropicalMelon_affine (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (a : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : C(ℝ,ℝ)) :
    lineEnsembleTropicalMelon (fun i ↦ c • f i+h) base n a =
      fun i ↦ c • lineEnsembleTropicalMelon f base n a i+h :=
  lineEnsembleTropicalPitmanSequence_affine f _ a hc h

end HalfSpaceKPZ.Polymer

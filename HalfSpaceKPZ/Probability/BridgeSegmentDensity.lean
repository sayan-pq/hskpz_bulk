module

public import HalfSpaceKPZ.Probability.InhomogeneousBridge
public import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Factoring a bridge density at a prescribed location -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

private theorem bridgeChain_cast (K : SpaceTime → SpaceTime → ℝ≥0∞) {m n : ℕ}
    (h : m = n) (a b : SpaceTime) (z : Fin n → SpaceTime) :
    bridgeChain K m a b (z ∘ Fin.cast h) = bridgeChain K n a b z := by
  subst n
  rfl

/-- Cutting a finite kernel chain at a specified interior vertex factors it
into the two chains on either side of that vertex. -/
theorem bridgeChain_append_cut (K : SpaceTime → SpaceTime → ℝ≥0∞) {m n : ℕ}
    (a b w : SpaceTime) (x : Fin m → SpaceTime) (y : Fin n → SpaceTime) :
    bridgeChain K (m+(n+1)) a b
        (Fin.append x (Fin.cons (α := fun _ ↦ SpaceTime) w y)) =
      bridgeChain K m a w x * bridgeChain K n w b y := by
  induction m generalizing a with
  | zero =>
    rw [Fin.append_left_nil _ _ rfl, bridgeChain_cast]
    simp [bridgeChain, Function.comp_def]
  | succ m ih =>
    let Y : Fin (n+1) → SpaceTime := Fin.cons w y
    change bridgeChain K (m+1+(n+1)) a b (Fin.append x Y) =
      bridgeChain K (m+1) a w x * bridgeChain K n w b y
    have hAppend : Fin.append x Y = Fin.cons (α := fun _ ↦ SpaceTime) (x 0) (Fin.append (Fin.tail x) Y) ∘
        Fin.cast (Nat.add_right_comm m 1 (n+1)) := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      exact Fin.append_cons _ _ _
    rw [hAppend, bridgeChain_cast]
    have hTail : Fin.cons (α := fun _ ↦ SpaceTime) (x 0) (Fin.append (Fin.tail x) Y) ∘ Fin.succ =
        Fin.append (Fin.tail x) Y := by
      funext i
      exact Fin.cons_succ _ _ _
    change K a (Fin.cons (α := fun _ ↦ SpaceTime) (x 0) (Fin.append (Fin.tail x) Y) 0) *
        bridgeChain K (m+(n+1)) (Fin.cons (α := fun _ ↦ SpaceTime) (x 0) (Fin.append (Fin.tail x) Y) 0) b
          (Fin.cons (α := fun _ ↦ SpaceTime) (x 0) (Fin.append (Fin.tail x) Y) ∘ Fin.succ) =
      (K a (x 0) * bridgeChain K m (x 0) w (Fin.tail x)) * bridgeChain K n w b y
    have hh := ih (x 0) (Fin.tail x)
    change bridgeChain K (m+(n+1)) (x 0) b (Fin.append (Fin.tail x) Y) = _ at hh
    rw [Fin.cons_zero, hTail, hh, mul_assoc]

/-- At a specified cut location, the joint density is the density of the
cut location times the normalized densities in its two adjacent segments. -/
theorem inhomogeneousBridgeDensity_append_cut (K : SpaceTime → SpaceTime → ℝ≥0∞)
    {m n : ℕ} (a b : SpaceTime) (r u : ℝ) (τ : Fin m → ℝ) (σ : Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hLeft : K a (u,r) ≠ 0) (hRight : K (u,r) b ≠ 0)
    (hLeftTop : K a (u,r) ≠ ⊤) (hRightTop : K (u,r) b ≠ ⊤) :
    inhomogeneousBridgeDensity K a b (Fin.append τ (Fin.cons (α := fun _ ↦ ℝ) r σ))
        (Fin.append x (Fin.cons (α := fun _ ↦ ℝ) u y)) =
      inhomogeneousBridgeDensity K a b (fun _ : Fin 1 ↦ r) (fun _ ↦ u) *
        (inhomogeneousBridgeDensity K a (u,r) τ x * inhomogeneousBridgeDensity K (u,r) b σ y) := by
  have hPair : (fun i ↦ (Fin.append x (Fin.cons (α := fun _ ↦ ℝ) u y) i,
      Fin.append τ (Fin.cons (α := fun _ ↦ ℝ) r σ) i)) =
      Fin.append (fun i ↦ (x i,τ i)) (Fin.cons (α := fun _ ↦ SpaceTime) (u,r)
        (fun i ↦ (y i,σ i))) := by
    funext i
    refine Fin.addCases ?_ (fun j ↦ ?_) i
    · intro j
      simp
    · refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  simp only [inhomogeneousBridgeDensity, hPair, bridgeChain_append_cut]
  rw [bridgeChain, bridgeChain]
  rw [show K a (u,r) * K (u,r) b / K a b *
        (bridgeChain K m a (u,r) (fun i ↦ (x i,τ i)) / K a (u,r) *
          (bridgeChain K n (u,r) b (fun i ↦ (y i,σ i)) / K (u,r) b)) =
      ((K a (u,r) * (K a (u,r))⁻¹) * (K (u,r) b * (K (u,r) b)⁻¹)) *
        ((bridgeChain K m a (u,r) (fun i ↦ (x i,τ i)) *
          bridgeChain K n (u,r) b (fun i ↦ (y i,σ i))) / K a b) by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]]
  rw [ENNReal.mul_inv_cancel hLeft hLeftTop, ENNReal.mul_inv_cancel hRight hRightTop,
    mul_one, one_mul]

/-- The cut position, the positions before it, and the positions after it,
in that order. -/
@[expose] def bridgeCutCoordinates (m n : ℕ) :
    (Fin (m+(n+1)) → ℝ) ≃ᵐ (ℝ × ((Fin m → ℝ) × (Fin n → ℝ))) :=
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin (n+1) ↦ ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (n+1) ↦ ℝ))
  let e₂ := (MeasurableEquiv.refl (Fin m → ℝ)).prodCongr
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0)
  let e₃ := MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Fin n → ℝ))).trans MeasurableEquiv.prodAssoc)
  e₁.trans (e₂.trans e₃)

private theorem piCongrConstant_apply {A B : Type*} (e : A ≃ B) (z : A → ℝ) (i : B) :
    MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e z i = z (e.symm i) := by
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]

theorem bridgeCutCoordinates_symm_apply {m n : ℕ} (q : ℝ × ((Fin m → ℝ) × (Fin n → ℝ))) :
    (bridgeCutCoordinates m n).symm q =
      Fin.append q.2.1 (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2.2) := by
  apply (bridgeCutCoordinates m n).injective
  rw [MeasurableEquiv.apply_symm_apply]
  ext
  · simp [bridgeCutCoordinates, piCongrConstant_apply, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm,
      MeasurableEquiv.piFinSuccAbove_apply]
  · simp [bridgeCutCoordinates, piCongrConstant_apply, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm]
  · simp [bridgeCutCoordinates, piCongrConstant_apply, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm,
      MeasurableEquiv.piFinSuccAbove_apply]

theorem measurePreserving_bridgeCutCoordinates (m n : ℕ) :
    MeasurePreserving (bridgeCutCoordinates m n) volume (volume.prod (volume.prod volume)) := by
  have h₁ := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (n+1) ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin (n+1) ↦ ℝ) finSumFinEquiv.symm)
  have h₂ := (MeasurePreserving.id (volume : Measure (Fin m → ℝ))).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0)
  have h₃ := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Fin m → ℝ))
    (volume : Measure (Fin n → ℝ))).comp
      (((Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ))) (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure (Fin n → ℝ)))).comp
        ((measurePreserving_prodAssoc (volume : Measure (Fin m → ℝ)) (volume : Measure ℝ)
          (volume : Measure (Fin n → ℝ))).symm MeasurableEquiv.prodAssoc))
  exact h₃.comp (h₂.comp h₁)

theorem measurable_inhomogeneousBridgeDensity_endpoints
    {E : Type*} [MeasurableSpace E] {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {a b : E → SpaceTime} (ha : Measurable a) (hb : Measurable b)
    {n : ℕ} (τ : Fin n → ℝ) :
    Measurable (fun p : E × (Fin n → ℝ) ↦ inhomogeneousBridgeDensity K (a p.1) (b p.1) τ p.2) := by
  exact ((measurable_bridgeChain (Ω := Unit) (K := fun _ ↦ K) (hK.comp measurable_snd) n).comp
    ((measurable_const (a := ())).prodMk ((ha.comp measurable_fst).prodMk
      ((hb.comp measurable_fst).prodMk (Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))))).div
      (hK.comp ((ha.comp measurable_fst).prodMk (hb.comp measurable_fst)))

/-- The finite bridge laws depend measurably on their variable endpoints. -/
@[expose] def inhomogeneousBridgeKernel
    {E : Type*} [MeasurableSpace E] (K : SpaceTime → SpaceTime → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (a b : E → SpaceTime) (ha : Measurable a) (hb : Measurable b)
    {n : ℕ} (τ : Fin n → ℝ) : Kernel E (Fin n → ℝ) :=
  ⟨fun u ↦ inhomogeneousBridgeSkeletonLaw K (a u) (b u) τ,
    measurable_withDensity (μ := volume) (measurable_inhomogeneousBridgeDensity_endpoints hK ha hb τ)⟩

end HalfSpaceKPZ

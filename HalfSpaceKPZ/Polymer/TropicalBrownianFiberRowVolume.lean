module

public import HalfSpaceKPZ.Polymer.TropicalBrownianFiberKernel
public import HalfSpaceKPZ.Polymer.GelfandTsetlinInterlacingIntegral

/-! # Split one row from the real terminal interlacing fiber -/

noncomputable section
public section

open Filter MeasureTheory Set HalfSpaceKPZ
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Separate the first hidden row in increasing coordinates from the
remaining hidden coordinates. -/
@[expose] def tropicalHiddenSplitRow (n : ℕ) :
    (TropicalHiddenIndex (n+1) → ℝ) ≃ᵐ ((Fin n → ℝ) × (TropicalHiddenIndex n → ℝ)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : TropicalHiddenIndex n ⊕ Fin n ↦ ℝ)).trans
    (MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm).prodCongr (MeasurableEquiv.refl _)))

theorem measurePreserving_tropicalHiddenSplitRow (n : ℕ) :
    MeasurePreserving (tropicalHiddenSplitRow n) volume volume := by
  exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm).prod
    (MeasurePreserving.id _)).comp
      ((Measure.measurePreserving_swap
        (μ := (volume : Measure (TropicalHiddenIndex n → ℝ)))
        (ν := (volume : Measure (Fin n → ℝ)))).comp
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : TropicalHiddenIndex n ⊕ Fin n ↦ ℝ)))

theorem tropicalHiddenSplitRow_fst_apply {n : ℕ} (z : TropicalHiddenIndex (n+1) → ℝ) (i : Fin n) :
    (tropicalHiddenSplitRow n z).1 i = z (.inr i.rev) := by
  let w (j : Fin n) := z (.inr j)
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm w) i = w i.rev
  have he := MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ : Fin n ↦ ℝ) w i.rev
  rwa [show Fin.revPerm i.rev = i from Fin.rev_rev i] at he

/-- The weak inequalities for a single row in increasing coordinates. -/
@[expose] def tropicalWeakInterlacingRow {n : ℕ} (x : Fin (n+1) → ℝ) : Set (Fin n → ℝ) :=
  univ.pi (fun i ↦ Icc (x i.castSucc) (x i.succ))

theorem closed_tropicalWeakInterlacingRow {n : ℕ} (x : Fin (n+1) → ℝ) :
    IsClosed (tropicalWeakInterlacingRow x) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem ae_tropicalWeakInterlacingRow_iff {n : ℕ} (x : Fin (n+1) → ℝ) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
      y ∈ tropicalWeakInterlacingRow x ↔ y ∈ gelfandTsetlinInterlacingRow x := by
  have hNe (i : Fin n) : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
      y i ≠ x i.castSucc ∧ y i ≠ x i.succ := by
    rw [volume_pi]
    exact (Measure.ae_eval_ne (fun _ ↦ (volume : Measure ℝ)) i (x i.castSucc)).and
      (Measure.ae_eval_ne (fun _ ↦ (volume : Measure ℝ)) i (x i.succ))
  filter_upwards [ae_all_iff.mpr hNe] with y hy
  change y ∈ univ.pi (fun i ↦ Icc (x i.castSucc) (x i.succ)) ↔
    y ∈ univ.pi (fun i ↦ Ioo (x i.castSucc) (x i.succ))
  simp only [mem_univ_pi,mem_Icc,mem_Ioo]
  constructor
  · intro hw i
    exact ⟨lt_of_le_of_ne (hw i).1 (hy i).1.symm,lt_of_le_of_ne (hw i).2 (hy i).2⟩
  · exact fun h i ↦ ⟨(h i).1.le,(h i).2.le⟩

theorem mem_tropicalHiddenFiber_split {n : ℕ} (x : Fin (n+1) → ℝ)
    (z : TropicalHiddenIndex (n+1) → ℝ) :
    z ∈ tropicalHiddenFiber (fun i ↦ x i.rev) ↔
      let p := tropicalHiddenSplitRow n z
      p.1 ∈ tropicalWeakInterlacingRow x ∧ p.2 ∈ tropicalHiddenFiber (fun i ↦ p.1 i.rev) := by
  have hY : (fun i : Fin n ↦ (tropicalHiddenSplitRow n z).1 i.rev) = fun i ↦ z (.inr i) := by
    funext i
    rw [tropicalHiddenSplitRow_fst_apply,Fin.rev_rev]
  change ((_ : Prop) ∧ tropicalHiddenInterlaces n (fun i ↦ z (.inr i)) (fun i ↦ z (.inl i))) ↔ _
  rw [show (fun i : TropicalHiddenIndex n ↦ z (.inl i)) = (tropicalHiddenSplitRow n z).2 from rfl]
  change _ ↔ (tropicalHiddenSplitRow n z).1 ∈ tropicalWeakInterlacingRow x ∧
    tropicalHiddenInterlaces n (fun i ↦ (tropicalHiddenSplitRow n z).1 i.rev) (tropicalHiddenSplitRow n z).2
  rw [hY,tropicalWeakInterlacingRow,mem_univ_pi]
  apply and_congr_left
  intro _
  constructor
  · intro h i
    have hi := h i.rev
    change x i.rev.succ.rev ≤ z (.inr i.rev) ∧ z (.inr i.rev) ≤ x i.rev.castSucc.rev at hi
    simpa only [tropicalHiddenSplitRow_fst_apply,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev,mem_Icc] using hi
  · intro h i
    have hi := h i.rev
    change x i.rev.castSucc ≤ (tropicalHiddenSplitRow n z).1 i.rev ∧
      (tropicalHiddenSplitRow n z).1 i.rev ≤ x i.rev.succ at hi
    simpa only [tropicalHiddenSplitRow_fst_apply,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] using hi

/-- Ignore null equality faces in the first hidden row when splitting a
Lebesgue fiber. -/
theorem map_restrict_tropicalHiddenFiber_split {n : ℕ} (x : Fin (n+1) → ℝ) :
    (volume.restrict (tropicalHiddenFiber (fun i ↦ x i.rev))).map (tropicalHiddenSplitRow n) =
      volume.restrict {p : (Fin n → ℝ) × (TropicalHiddenIndex n → ℝ) |
        p.1 ∈ gelfandTsetlinInterlacingRow x ∧ p.2 ∈ tropicalHiddenFiber (fun i ↦ p.1 i.rev)} := by
  let Y := Fin n → ℝ
  let Z := TropicalHiddenIndex n → ℝ
  let A : Set (Y × Z) := {p | p.1 ∈ tropicalWeakInterlacingRow x ∧
    p.2 ∈ tropicalHiddenFiber (fun i ↦ p.1 i.rev)}
  let B : Set (Y × Z) := {p | p.1 ∈ gelfandTsetlinInterlacingRow x ∧
    p.2 ∈ tropicalHiddenFiber (fun i ↦ p.1 i.rev)}
  have hJoint : MeasurableSet {p : Y × Z | p.2 ∈ tropicalHiddenFiber (fun i ↦ p.1 i.rev)} :=
    ((isClosed_tropicalHiddenInterlaces_joint n).preimage
      ((continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_fst).prodMk continuous_snd)).measurableSet
  have hA : MeasurableSet A := (measurable_fst (closed_tropicalWeakInterlacingRow x).measurableSet).inter hJoint
  have hE : tropicalHiddenFiber (fun i ↦ x i.rev) = tropicalHiddenSplitRow n ⁻¹' A := by
    ext z
    exact mem_tropicalHiddenFiber_split x z
  rw [hE,← Measure.restrict_map (tropicalHiddenSplitRow n).measurable hA,
    (measurePreserving_tropicalHiddenSplitRow n).map_eq]
  change volume.restrict A = volume.restrict B
  apply Measure.restrict_congr_set
  rw [Measure.volume_eq_prod]
  let W := tropicalWeakInterlacingRow x
  let O := gelfandTsetlinInterlacingRow x
  have mW : MeasurableSet W := (closed_tropicalWeakInterlacingRow x).measurableSet
  have mO : MeasurableSet O := measurableSet_gelfandTsetlinInterlacingRow x
  have mWO : MeasurableSet {y : Y | y ∈ W ↔ y ∈ O} := by
    rw [show {y : Y | y ∈ W ↔ y ∈ O} = (W ∩ O) ∪ (Wᶜ ∩ Oᶜ) by
      ext y
      by_cases hy : y ∈ W <;> by_cases hy' : y ∈ O <;> simp [hy,hy']]
    exact (mW.inter mO).union (mW.compl.inter mO.compl)
  have hAE : ∀ᵐ p : Y × Z ∂volume.prod volume, p.1 ∈ W ↔ p.1 ∈ O :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst mWO)).mpr
      ((ae_tropicalWeakInterlacingRow_iff x).mono fun _ hy ↦ Eventually.of_forall fun _ ↦ hy)
  filter_upwards [hAE] with p hp
  exact and_congr hp Iff.rfl

/-- The volume of a real hidden triangle is the row integral of the
volumes of its conditional lower fibers. -/
theorem volumeReal_tropicalHiddenFiber_split {n : ℕ} (x : Fin (n+1) → ℝ) :
    volume.real (tropicalHiddenFiber (fun i ↦ x i.rev)) =
      ∫ y in gelfandTsetlinInterlacingRow x, volume.real
        (tropicalHiddenFiber (fun i ↦ y i.rev)) := by
  let Y := Fin n → ℝ
  let Z := TropicalHiddenIndex n → ℝ
  let S : Set (Y × Z) := {p | p.1 ∈ gelfandTsetlinInterlacingRow x ∧
    p.2 ∈ tropicalHiddenFiber (fun i ↦ p.1 i.rev)}
  let mS : MeasurableSet S := (measurable_fst (measurableSet_gelfandTsetlinInterlacingRow x)).inter
    (((isClosed_tropicalHiddenInterlaces_joint n).preimage
      ((continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_fst).prodMk
        continuous_snd)).measurableSet)
  have hSplit := congrArg (fun (μ : Measure (Y × Z)) ↦ μ univ)
    (map_restrict_tropicalHiddenFiber_split x)
  change ((volume.restrict (tropicalHiddenFiber (fun i ↦ x i.rev))).map
    (tropicalHiddenSplitRow n)) univ = (volume.restrict S) univ at hSplit
  rw [Measure.map_apply (tropicalHiddenSplitRow n).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at hSplit
  have hVol : volume S ≠ ⊤ := by
    rw [← hSplit]
    exact volume_tropicalHiddenFiber_rev_ne_top x
  have hInt : Integrable (S.indicator (fun _ : Y × Z ↦ (1:ℝ))) :=
    (integrable_indicator_iff mS).mpr (integrableOn_const hVol)
  rw [measureReal_def,hSplit]
  have he : (volume S).toReal = ∫ p, S.indicator (fun _ : Y × Z ↦ (1:ℝ)) p := by
    rw [integral_indicator_const _ mS,measureReal_def,smul_eq_mul,mul_one]
  rw [he,Measure.volume_eq_prod,integral_prod _ hInt,
    ← integral_indicator (measurableSet_gelfandTsetlinInterlacingRow x)]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    by_cases hy : y ∈ gelfandTsetlinInterlacingRow x
    · rw [indicator_of_mem hy]
      have hI : (fun z ↦ S.indicator (fun _ : Y × Z ↦ (1:ℝ)) (y,z)) =
          (tropicalHiddenFiber (fun i ↦ y i.rev)).indicator (fun _ : Z ↦ (1:ℝ)) := by
        funext z
        by_cases hz : z ∈ tropicalHiddenFiber (fun i ↦ y i.rev)
        · rw [indicator_of_mem (show (y,z) ∈ S from ⟨hy,hz⟩),indicator_of_mem hz]
        · rw [indicator_of_notMem (show (y,z) ∉ S from fun h ↦ hz h.2),indicator_of_notMem hz]
      change (∫ z : Z, S.indicator (fun _ : Y × Z ↦ (1:ℝ)) (y,z)) = _
      rw [hI,integral_indicator_const _ (isClosed_tropicalHiddenFiber _).measurableSet,smul_eq_mul,mul_one]
    · rw [indicator_of_notMem hy]
      have hI : (fun z ↦ S.indicator (fun _ : Y × Z ↦ (1:ℝ)) (y,z)) = fun _ : Z ↦ 0 := by
        funext z
        rw [indicator_of_notMem (show (y,z) ∉ S from fun h ↦ hy h.1)]
      simp only [hI,integral_zero]

/-- Lebesgue measure in the native terminal triangle has exactly the
classical iterated Gelfand–Tsetlin volume. -/
theorem volumeReal_tropicalHiddenFiber_eq_gelfandTsetlin {n : ℕ} (x : Fin (n+1) → ℝ) :
    volume.real (tropicalHiddenFiber (fun i ↦ x i.rev)) = gelfandTsetlinFiberVolume n x := by
  induction n with
  | zero =>
    have : IsEmpty (TropicalHiddenIndex 1) := inferInstanceAs (IsEmpty (Empty ⊕ Fin 0))
    have hS : tropicalHiddenFiber (fun i ↦ x i.rev) = Set.univ := by
      ext z
      exact ⟨fun _ ↦ mem_univ _,fun _ ↦ ⟨fun i ↦ Fin.elim0 i,trivial⟩⟩
    rw [hS,measureReal_def,Measure.volume_pi_eq_dirac 0,measure_univ,ENNReal.toReal_one]
    rfl
  | succ n ih =>
    rw [volumeReal_tropicalHiddenFiber_split,gelfandTsetlinFiberVolume]
    exact setIntegral_congr_fun (measurableSet_gelfandTsetlinInterlacingRow x) fun y _ ↦ ih y

end HalfSpaceKPZ.Polymer

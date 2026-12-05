module

public import HalfSpaceKPZ.Polymer.OConnellYorWickChaos
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonTimeEnvelope
import HalfSpaceKPZ.Polymer.QuenchedBridgeOneCut
import Mathlib.Algebra.BigOperators.Fin

/-! # Exact joint cut counts of the uniform O'Connell–Yor bridge -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private abbrev oyHeadCount {m : ℕ} (a : Fin (m+1) → ℕ) := a 0

private abbrev oyTailCounts {m : ℕ} (a : Fin (m+1) → ℕ) := a ∘ Fin.succ

private abbrev oyTailTotal {m : ℕ} (a : Fin (m+1) → ℕ) := ∑ i, oyTailCounts a i

private theorem oyHeadTailTotal {m : ℕ} (a : Fin (m+1) → ℕ) :
    oyHeadCount a+oyTailTotal a = ∑ i, a i := (Fin.sum_univ_succ a).symm

private def oyMultiCutAppendEquiv {m : ℕ} (a : Fin (m+1) → ℕ) :
    ((Fin (oyHeadCount a) → ℝ) × (Fin (oyTailTotal a) → ℝ)) ≃ᵐ (Fin (∑ i, a i) → ℝ) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (oyHeadCount a) ⊕ Fin (oyTailTotal a) ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (oyHeadCount a+oyTailTotal a) ↦ ℝ) finSumFinEquiv)).trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (∑ i, a i) ↦ ℝ) (finCongr (oyHeadTailTotal a)))

private theorem measurePreserving_oyMultiCutAppendEquiv {m : ℕ} (a : Fin (m+1) → ℕ) :
    MeasurePreserving (oyMultiCutAppendEquiv a) ((volume : Measure (Fin (oyHeadCount a) → ℝ)).prod volume)
      volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (∑ i, a i) ↦ ℝ) (finCongr (oyHeadTailTotal a))).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (oyHeadCount a+oyTailTotal a) ↦ ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (oyHeadCount a) ⊕ Fin (oyTailTotal a) ↦ ℝ)))

private theorem oyMultiCutAppendEquiv_apply {m : ℕ} (a : Fin (m+1) → ℕ)
    (p : (Fin (oyHeadCount a) → ℝ) × (Fin (oyTailTotal a) → ℝ)) (i : Fin (oyHeadCount a+oyTailTotal a)) :
    oyMultiCutAppendEquiv a p (Fin.cast (oyHeadTailTotal a) i) = Fin.append p.1 p.2 i := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [oyMultiCutAppendEquiv,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Fin.append_left,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm,finCongr]
  · simp [oyMultiCutAppendEquiv,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Fin.append_right,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm,finCongr]

/-- The ordered path cylinders with exactly the prescribed jump counts in
the consecutive open intervals of a cut sequence. The definition groups
the ordered coordinates into consecutive blocks. -/
def oyMultiCutEvent : (m : ℕ) → (Fin (m+1) → ℝ) → (a : Fin m → ℕ) →
    Set (Fin (∑ i, a i) → ℝ)
  | 0, _, _ => Set.univ
  | m+1, τ, a => (oyMultiCutAppendEquiv a).symm ⁻¹'
      (oyJumpSimplex (oyHeadCount a) (τ 0) (τ (Fin.succ 0)) ×ˢ
        oyMultiCutEvent m (τ ∘ Fin.succ) (oyTailCounts a))

theorem measurableSet_oyMultiCutEvent (m : ℕ) (τ : Fin (m+1) → ℝ) (a : Fin m → ℕ) :
    MeasurableSet (oyMultiCutEvent m τ a) := by
  induction m with
  | zero => exact MeasurableSet.univ
  | succ m ih =>
    exact ((isOpen_oyJumpSimplex _ _ _).measurableSet.prod (ih _ _)).preimage (oyMultiCutAppendEquiv a).symm.measurable

/-- Each prescribed consecutive block contributes its own ordered-simplex
volume. -/
theorem volumeReal_oyMultiCutEvent (m : ℕ) (τ : Fin (m+1) → ℝ) (hτ : StrictMono τ)
    (a : Fin m → ℕ) :
    volume.real (oyMultiCutEvent m τ a) =
      ∏ i, (τ i.succ-τ i.castSucc)^(a i)/((a i).factorial:ℝ) := by
  induction m with
  | zero =>
    have h : (∑ i : Fin 0, a i) = 0 := Fintype.sum_empty _
    have : IsEmpty (Fin (∑ i : Fin 0, a i)) := by rw [h]; infer_instance
    have hw : volume (Set.univ : Set (Fin (∑ i : Fin 0, a i) → ℝ)) = 1 :=
      Measure.pi_empty_univ (fun _ ↦ volume)
    change volume.real (Set.univ : Set (Fin (∑ i : Fin 0, a i) → ℝ)) = _
    simp [hw,measureReal_def]
  | succ m ih =>
    let E := oyMultiCutAppendEquiv a
    let L := oyJumpSimplex (oyHeadCount a) (τ 0) (τ (Fin.succ 0))
    let R := oyMultiCutEvent m (τ ∘ Fin.succ) (oyTailCounts a)
    have hE := measurePreserving_oyMultiCutAppendEquiv a
    have h₀ : E ⁻¹' oyMultiCutEvent (m+1) τ a = L ×ˢ R := by
      change E ⁻¹' (E.symm ⁻¹' (L ×ˢ R)) = _
      ext p
      simp only [Set.mem_preimage,MeasurableEquiv.symm_apply_apply]
    have hVol := hE.measure_preimage (measurableSet_oyMultiCutEvent (m+1) τ a).nullMeasurableSet
    change ((volume : Measure (Fin (oyHeadCount a) → ℝ)).prod volume)
      (E ⁻¹' oyMultiCutEvent (m+1) τ a) = _ at hVol
    rw [h₀] at hVol
    rw [measureReal_def,← hVol,← measureReal_def,measureReal_prod_prod]
    have ht : τ 0 < τ (Fin.succ 0) := hτ (show (0:Fin (m+2)) < Fin.succ 0 by change (0:ℕ) < 1; exact Nat.zero_lt_one)
    unfold L R
    rw [volumeReal_oyJumpSimplex _ ht.le,ih (τ ∘ Fin.succ) (hτ.comp Fin.strictMono_succ)]
    simp only [Fin.prod_univ_succ,Fin.castSucc_zero,Function.comp_apply,Fin.castSucc_succ,oyHeadCount,oyTailCounts]

private theorem oyMultiCutAppendEquiv_mem_jump {m : ℕ} (a : Fin (m+1) → ℕ)
    (p : (Fin (oyHeadCount a) → ℝ) × (Fin (oyTailTotal a) → ℝ)) {s q t : ℝ}
    (hsq : s < q) (hqt : q ≤ t) (hL : p.1 ∈ oyJumpSimplex (oyHeadCount a) s q)
    (hR : p.2 ∈ oyJumpSimplex (oyTailTotal a) q t) :
    oyMultiCutAppendEquiv a p ∈ oyJumpSimplex (∑ i, a i) s t := by
  have hAppend : Fin.append p.1 p.2 ∈ oyJumpSimplex (oyHeadCount a+oyTailTotal a) s t := by
    refine ⟨strictMono_append_of_lt p.1 p.2 hL.1 hR.1 (fun i j ↦ (hL.2 i).2.trans (hR.2 j).1),?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simpa only [Fin.append_left] using
        (show p.1 i ∈ Ioo s t from ⟨(hL.2 i).1,(hL.2 i).2.trans_le hqt⟩)
    · simpa only [Fin.append_right] using
        (show p.2 j ∈ Ioo s t from ⟨hsq.trans (hR.2 j).1,(hR.2 j).2⟩)
  have hCast (i : Fin (∑ i, a i)) :
      Fin.cast (oyHeadTailTotal a) (Fin.cast (oyHeadTailTotal a).symm i) = i := Fin.ext rfl
  have hAt (i : Fin (∑ i, a i)) :
      oyMultiCutAppendEquiv a p i = Fin.append p.1 p.2 (Fin.cast (oyHeadTailTotal a).symm i) := by
    have h := oyMultiCutAppendEquiv_apply a p (Fin.cast (oyHeadTailTotal a).symm i)
    rwa [hCast i] at h
  refine ⟨fun i j hij ↦ ?_,fun i ↦ ?_⟩
  · rw [hAt i,hAt j]
    exact hAppend.1 (show Fin.cast (oyHeadTailTotal a).symm i < Fin.cast (oyHeadTailTotal a).symm j from hij)
  · rw [hAt i]
    exact hAppend.2 _

/-- The consecutive blocks of an admissible count cylinder give a path
in the full ordered simplex. -/
theorem oyMultiCutEvent_subset_jumpSimplex (m : ℕ) {τ : Fin (m+1) → ℝ} (hτ : StrictMono τ)
    (a : Fin m → ℕ) :
    oyMultiCutEvent m τ a ⊆ oyJumpSimplex (∑ i, a i) (τ 0) (τ (Fin.last m)) := by
  induction m with
  | zero =>
    have h : (∑ i : Fin 0, a i) = 0 := Fintype.sum_empty _
    intro u _
    have he (i : Fin (∑ i : Fin 0, a i)) : False := by
      exact Nat.not_lt_zero _ (i.isLt.trans_le h.le)
    exact ⟨fun i ↦ (he i).elim,fun i ↦ (he i).elim⟩
  | succ m ih =>
    intro u hu
    let E := oyMultiCutAppendEquiv a
    let p := E.symm u
    have hL : p.1 ∈ oyJumpSimplex (oyHeadCount a) (τ 0) (τ (Fin.succ 0)) := hu.1
    have hcut : p.2 ∈ oyMultiCutEvent m (τ ∘ Fin.succ) (oyTailCounts a) := hu.2
    have hR := ih (hτ.comp Fin.strictMono_succ) (oyTailCounts a) hcut
    simp only [Function.comp_apply,Fin.succ_last] at hR
    have hU := oyMultiCutAppendEquiv_mem_jump a p (hτ (show (0:Fin (m+2)) < Fin.succ 0 by change (0:ℕ) < 1; exact Nat.zero_lt_one))
      (hτ.monotone (Fin.le_last (Fin.succ 0))) hL hR
    change E p ∈ _ at hU
    simpa only [p,MeasurableEquiv.apply_symm_apply] using hU

/-- Consecutive gap lengths as fractions of the total bridge duration. -/
@[expose] def oyMultiCutFractions {m : ℕ} (τ : Fin (m+1) → ℝ) (i : Fin m) : ℝ≥0 :=
  ((τ i.succ-τ i.castSucc)/(τ (Fin.last m)-τ 0)).toNNReal

/-- The exact joint count mass on the uniform O'Connell–Yor time simplex. -/
theorem measureReal_oyJumpLaw_multiCutEvent (m : ℕ) (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ)
    (a : Fin (m+1) → ℕ) :
    (oyJumpLaw (∑ i, a i) (τ 0) (τ (Fin.last (m+1)))).real (oyMultiCutEvent (m+1) τ a) =
      oyPoissonBridgeCountMass (∑ i, a i) (oyMultiCutFractions τ) a := by
  let s := τ 0
  let t := τ (Fin.last (m+1))
  let k := ∑ i, a i
  have hst : s < t := hτ Fin.last_pos
  have hSub : oyMultiCutEvent (m+1) τ a ⊆ oyJumpSimplex k s t :=
    oyMultiCutEvent_subset_jumpSimplex (m+1) hτ a
  change (oyJumpLaw k s t).real (oyMultiCutEvent (m+1) τ a) = _
  rw [oyJumpLaw,measureReal_def,smul_apply,smul_eq_mul,Measure.restrict_apply
    (measurableSet_oyMultiCutEvent (m+1) τ a),inter_eq_left.mpr hSub,
    ENNReal.toReal_mul,ENNReal.toReal_inv,← measureReal_def,← measureReal_def,
    volumeReal_oyJumpSimplex k hst.le,volumeReal_oyMultiCutEvent (m+1) τ hτ a,inv_div]
  have hP (i : Fin (m+1)) :
      (oyMultiCutFractions τ i:ℝ)^(a i)/((a i).factorial:ℝ) =
        ((τ i.succ-τ i.castSucc)^(a i)/((a i).factorial:ℝ))/((t-s)^(a i)) := by
    unfold oyMultiCutFractions
    rw [Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (hτ.monotone i.castSucc_le_succ))
      (sub_nonneg.mpr hst.le)),div_pow,div_right_comm]
  unfold oyPoissonBridgeCountMass
  simp_rw [hP]
  have hE : (∏ i, ((τ i.succ-τ i.castSucc)^(a i)/((a i).factorial:ℝ))/((t-s)^(a i))) =
      (∏ i, (τ i.succ-τ i.castSucc)^(a i)/((a i).factorial:ℝ))/(t-s)^k := by
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
  rw [hE]
  change ((k.factorial:ℝ)/(t-s)^k)*_ = (k.factorial:ℝ)*(_/(t-s)^k)
  ring

/-- On the block cylinder, the number of coordinates inside every one of
the open cut intervals is exactly the prescribed count. -/
theorem card_oyMultiCutEvent_in_gap (m : ℕ) {τ : Fin (m+1) → ℝ} (hτ : StrictMono τ)
    (a : Fin m → ℕ) {u : Fin (∑ i, a i) → ℝ} (hu : u ∈ oyMultiCutEvent m τ a) (i : Fin m) :
    (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card = a i := by
  classical
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    let E := oyMultiCutAppendEquiv a
    let p := E.symm u
    have hL : p.1 ∈ oyJumpSimplex (oyHeadCount a) (τ 0) (τ (Fin.succ 0)) := hu.1
    have hcut : p.2 ∈ oyMultiCutEvent m (τ ∘ Fin.succ) (oyTailCounts a) := hu.2
    have hR := oyMultiCutEvent_subset_jumpSimplex m (hτ.comp Fin.strictMono_succ) (oyTailCounts a) hcut
    simp only [Function.comp_apply,Fin.succ_last] at hR
    have hU (i : Fin (oyHeadCount a+oyTailTotal a)) :
        u (Fin.cast (oyHeadTailTotal a) i) = Fin.append p.1 p.2 i := by
      have h := oyMultiCutAppendEquiv_apply a p i
      change E p _ = _ at h
      simpa only [p,MeasurableEquiv.apply_symm_apply] using h
    have hSum (P : ℝ → Prop) [DecidablePred P] :
        (∑ j, if P (u j) then 1 else 0) =
          (∑ j, if P (p.1 j) then 1 else 0)+(∑ j, if P (p.2 j) then 1 else 0) := by
      have h := (Fintype.sum_equiv (finCongr (oyHeadTailTotal a))
        (fun j ↦ if P (Fin.append p.1 p.2 j) then (1:ℕ) else 0)
        (fun j ↦ if P (u j) then (1:ℕ) else 0) (fun j ↦ by
          change (if P (Fin.append p.1 p.2 j) then 1 else 0) =
            (if P (u (Fin.cast (oyHeadTailTotal a) j)) then 1 else 0)
          rw [hU])).symm
      rw [h,Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right]
    have hCountSum (P : ℝ → Prop) [DecidablePred P] :
        (Finset.univ.filter (fun j ↦ P (u j))).card =
        (Finset.univ.filter (fun j ↦ P (p.1 j))).card+
          (Finset.univ.filter (fun j ↦ P (p.2 j))).card := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      exact hSum P
    revert i
    refine Fin.cases ?_ (fun i ↦ ?_)
    · change (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ 0) (τ (Fin.succ 0)))).card = a 0
      rw [hCountSum (fun x ↦ x ∈ Ioo (τ 0) (τ (Fin.succ 0)))]
      have h₁ : (Finset.univ.filter (fun j : Fin (oyHeadCount a) ↦ p.1 j ∈ Ioo (τ 0) (τ (Fin.succ 0)))) =
          Finset.univ := by
        ext j
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true] using hL.2 j
      have h₂ : (Finset.univ.filter (fun j : Fin (oyTailTotal a) ↦ p.2 j ∈ Ioo (τ 0) (τ (Fin.succ 0)))) =
          ∅ := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact fun hn ↦ lt_asymm hn.2 (hR.2 j).1
      rw [h₁,h₂,Finset.card_empty,add_zero,Finset.card_univ,Fintype.card_fin]
    · rw [hCountSum (fun x ↦ x ∈ Ioo (τ i.succ.castSucc) (τ i.succ.succ))]
      have hi₀ : τ (Fin.succ 0) ≤ τ i.succ.castSucc :=
        hτ.monotone (show Fin.succ 0 ≤ i.succ.castSucc by
          change (1:ℕ) ≤ i.val+1
          omega)
      have h₁ : (Finset.univ.filter (fun j : Fin (oyHeadCount a) ↦ p.1 j ∈
          Ioo (τ i.succ.castSucc) (τ i.succ.succ))) = ∅ := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact fun hn ↦ lt_asymm ((hL.2 j).2.trans_le hi₀) hn.1
      have h₂ : (Finset.univ.filter (fun j : Fin (oyTailTotal a) ↦ p.2 j ∈
          Ioo (τ i.succ.castSucc) (τ i.succ.succ))) =
          Finset.univ.filter (fun j ↦ p.2 j ∈ Ioo
            ((τ ∘ Fin.succ) i.castSucc) ((τ ∘ Fin.succ) i.succ)) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Fin.castSucc_succ]
      rw [h₁,Finset.card_empty,zero_add,h₂]
      exact ih (hτ.comp Fin.strictMono_succ) (oyTailCounts a) hcut i

/-- The length fractions of a strictly ordered cut sequence sum to one. -/
theorem sum_oyMultiCutFractions (m : ℕ) (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ) :
    ∑ i, oyMultiCutFractions τ i = 1 := by
  let d := τ (Fin.last (m+1))-τ 0
  have hd : 0 < d := sub_pos.mpr (hτ Fin.last_pos)
  have hR (i : Fin (m+1)) :
      (oyMultiCutFractions τ i:ℝ) = (τ i.succ-τ i.castSucc)/d :=
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (hτ.monotone i.castSucc_le_succ)) hd.le)
  apply NNReal.eq
  simp only [NNReal.coe_sum,NNReal.coe_one,hR,← Finset.sum_div]
  apply (div_eq_one_iff_eq hd.ne').mpr
  have h₁ := Fin.sum_univ_succ τ
  have h₂ := Fin.sum_univ_castSucc τ
  rw [Finset.sum_sub_distrib]
  unfold d
  linarith

/-- The count cylinder on the bridge of fixed total width. -/
def oyMultiCutCountEvent (m k : ℕ) (τ : Fin (m+2) → ℝ) (a : Fin (m+1) → ℕ)
    (ha : ∑ i, a i = k) : Set (Fin k → ℝ) :=
  (fun u ↦ u ∘ Fin.cast ha) ⁻¹' oyMultiCutEvent (m+1) τ a

theorem measurableSet_oyMultiCutCountEvent (m k : ℕ) (τ : Fin (m+2) → ℝ)
    (a : Fin (m+1) → ℕ) (ha : ∑ i, a i = k) :
    MeasurableSet (oyMultiCutCountEvent m k τ a ha) :=
  (measurableSet_oyMultiCutEvent (m+1) τ a).preimage
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.cast ha i))

/-- Written on the bridge with the fixed total count, the count cylinder has
its specified multinomial probability. -/
theorem measureReal_oyJumpLaw_multiCutCountEvent (m k : ℕ) (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ)
    (a : Fin (m+1) → ℕ) (ha : ∑ i, a i = k) :
    (oyJumpLaw k (τ 0) (τ (Fin.last (m+1)))).real (oyMultiCutCountEvent m k τ a ha) =
      oyPoissonBridgeCountMass k (oyMultiCutFractions τ) a := by
  subst k
  have hE : oyMultiCutCountEvent m (∑ i, a i) τ a rfl = oyMultiCutEvent (m+1) τ a := by
    ext u
    simp [oyMultiCutCountEvent]
  rw [hE]
  exact measureReal_oyJumpLaw_multiCutEvent m τ hτ a

theorem card_oyMultiCutCountEvent_in_gap (m k : ℕ) (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ)
    (a : Fin (m+1) → ℕ) (ha : ∑ i, a i = k) {u : Fin k → ℝ}
    (hu : u ∈ oyMultiCutCountEvent m k τ a ha) (i : Fin (m+1)) :
    (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card = a i := by
  subst k
  have hE : oyMultiCutCountEvent m (∑ i, a i) τ a rfl = oyMultiCutEvent (m+1) τ a := by
    ext u
    simp [oyMultiCutCountEvent]
  rw [hE] at hu
  exact card_oyMultiCutEvent_in_gap (m+1) hτ a hu i

/-- The count cylinders of total count k form a partition up to a null set
under the uniform bridge law. -/
theorem ae_exists_oyMultiCutCountEvent (m k : ℕ) (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ) :
    ∀ᵐ u ∂oyJumpLaw k (τ 0) (τ (Fin.last (m+1))),
      ∃ (a : Fin (m+1) → ℕ) (ha : ∑ i, a i = k), u ∈ oyMultiCutCountEvent m k τ a ha := by
  classical
  let μ := oyJumpLaw k (τ 0) (τ (Fin.last (m+1)))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k (hτ Fin.last_pos)
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin (m+1))) k
  let A (a : S) := oyMultiCutCountEvent m k τ a (Finset.mem_piAntidiag.mp a.property).1
  have hA (a : S) : MeasurableSet (A a) := measurableSet_oyMultiCutCountEvent m k τ a _
  have hD : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro u hua hub
    apply hab
    apply Subtype.ext
    funext i
    exact (card_oyMultiCutCountEvent_in_gap m k τ hτ a _ hua i).symm.trans
      (card_oyMultiCutCountEvent_in_gap m k τ hτ b _ hub i)
  have hMass : μ (⋃ a, A a) = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    rw [measure_iUnion hD hA,tsum_fintype,ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    change (∑ a : S, μ.real (A a)) = 1
    simp only [show ∀ a : S, μ.real (A a) = oyPoissonBridgeCountMass k (oyMultiCutFractions τ) a
      from fun a ↦ measureReal_oyJumpLaw_multiCutCountEvent m k τ hτ a _]
    rw [Finset.sum_coe_sort]
    exact sum_oyPoissonBridgeCountMass k (oyMultiCutFractions τ) (sum_oyMultiCutFractions m τ hτ)
  have hCover : ∀ᵐ u ∂μ, u ∈ ⋃ a, A a := by
    rw [ae_iff]
    change μ ((⋃ a, A a)ᶜ) = 0
    rw [measure_compl (MeasurableSet.iUnion hA) (measure_ne_top _ _), hMass, measure_univ, tsub_self]
  filter_upwards [hCover] with u hu
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
  exact ⟨a,(Finset.mem_piAntidiag.mp a.property).1,ha⟩

/-- The joint law of the actual gap counts under the uniform O'Connell–Yor
bridge is the exact multinomial law. -/
theorem measureReal_oyJumpLaw_gapCounts (m k : ℕ) (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ)
    (a : Fin (m+1) → ℕ) (ha : ∑ i, a i = k) :
    (oyJumpLaw k (τ 0) (τ (Fin.last (m+1)))).real
      {u | ∀ i : Fin (m+1), (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card = a i} =
      oyPoissonBridgeCountMass k (oyMultiCutFractions τ) a := by
  rw [← measureReal_oyJumpLaw_multiCutCountEvent m k τ hτ a ha]
  apply measureReal_congr
  filter_upwards [ae_exists_oyMultiCutCountEvent m k τ hτ] with u hu
  constructor
  · intro h
    obtain ⟨b,hb,hu⟩ := hu
    have he : b = a := by
      funext i
      exact (card_oyMultiCutCountEvent_in_gap m k τ hτ b hb hu i).symm.trans (h i)
    subst b
    exact hu
  · intro h
    exact card_oyMultiCutCountEvent_in_gap m k τ hτ a ha h

/-- Two jump vectors agree in their counts on all consecutive open gaps. -/
@[expose] def oyBridgeGapCountAgreement (m k : ℕ) (τ : Fin (m+2) → ℝ) :
    Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  {uv | ∀ i : Fin (m+1),
    (Finset.univ.filter (fun j ↦ uv.1 j ∈ Ioo (τ i.castSucc) (τ i.succ))).card =
      (Finset.univ.filter (fun j ↦ uv.2 j ∈ Ioo (τ i.castSucc) (τ i.succ))).card}

/-- The probability that the two actual independent replicas have equal
counts in every gap is the sum of squared multinomial masses. -/
theorem measureReal_oyJumpLaw_prod_gapCountAgreement (m k : ℕ) (τ : Fin (m+2) → ℝ) (hτ : StrictMono τ) :
    let μ := oyJumpLaw k (τ 0) (τ (Fin.last (m+1)))
    (μ.prod μ).real (oyBridgeGapCountAgreement m k τ) =
      ∑ a ∈ Finset.piAntidiag Finset.univ k, (oyPoissonBridgeCountMass k (oyMultiCutFractions τ) a)^2 := by
  intro μ
  classical
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k (hτ Fin.last_pos)
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin (m+1))) k
  let A (a : S) := oyMultiCutCountEvent m k τ a (Finset.mem_piAntidiag.mp a.property).1
  have hA (a : S) : MeasurableSet (A a) := measurableSet_oyMultiCutCountEvent m k τ a _
  have hCount (a : S) (u : Fin k → ℝ) (hu : u ∈ A a) (i : Fin (m+1)) :
      (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card = a.val i :=
    card_oyMultiCutCountEvent_in_gap m k τ hτ a _ hu i
  have hD : Pairwise (fun a b ↦ Disjoint (A a ×ˢ A a) (A b ×ˢ A b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro uv huv₁ huv₂
    apply hab
    apply Subtype.ext
    funext i
    exact (hCount a uv.1 huv₁.1 i).symm.trans (hCount b uv.1 huv₂.1 i)
  have hCover : ∀ᵐ u ∂μ, ∃ a : S, u ∈ A a := by
    filter_upwards [ae_exists_oyMultiCutCountEvent m k τ hτ] with u hu
    obtain ⟨a,ha,hu⟩ := hu
    exact ⟨⟨a,Finset.mem_piAntidiag.mpr ⟨ha,fun _ _ ↦ Finset.mem_univ _⟩⟩,hu⟩
  have hAgree : oyBridgeGapCountAgreement m k τ =ᵐ[μ.prod μ] ⋃ a : S, A a ×ˢ A a := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hCover,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hCover] with uv hu hv
    constructor
    · intro h
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      have hab : a = b := Subtype.ext (funext fun i ↦
        ((hCount a uv.1 ha i).symm.trans (h i)).trans (hCount b uv.2 hb i))
      exact Set.mem_iUnion.mpr ⟨a,ha,hab ▸ hb⟩
    · intro h
      obtain ⟨a,ha,hb⟩ := Set.mem_iUnion.mp h
      exact fun i ↦ (hCount a uv.1 ha i).trans (hCount a uv.2 hb i).symm
  have hMass (a : S) : μ.real (A a) = oyPoissonBridgeCountMass k (oyMultiCutFractions τ) a :=
    measureReal_oyJumpLaw_multiCutCountEvent m k τ hτ a _
  rw [measureReal_congr hAgree,measureReal_def,measure_iUnion hD (fun a ↦ (hA a).prod (hA a)),
    tsum_fintype,ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  change (∑ a : S, (μ.prod μ).real (A a ×ˢ A a)) = _
  simp_rw [measureReal_prod_prod,hMass,← pow_two]
  exact Finset.sum_coe_sort S (fun a ↦ (oyPoissonBridgeCountMass k (oyMultiCutFractions τ) a)^2)

/-- Actual two-replica coincidence at the consecutive time gaps of an
ordered collection of cuts obeys the integrable Poisson bridge envelope. -/
theorem exists_oyJumpLaw_prod_gapCountAgreement_le_timeEnvelope :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ), 0 < k → ∀ {s t : ℝ}, s < t →
      ∀ u ∈ oyJumpSimplex m s t,
        let μ := oyJumpLaw k s t
        (μ.prod μ).real (oyBridgeGapCountAgreement m k (oyPathTimes s t u)) ≤
          oyPoissonBridgeTimeEnvelope C k s t u := by
  obtain ⟨C,hC,hB⟩ := exists_oyPoissonBridgeCollision_le_timeEnvelope
  refine ⟨C,hC,?_⟩
  intro m k hk s t hst u hu
  let τ := oyPathTimes s t u
  have hτ : StrictMono τ := oyPathTimes_strictMono_of_mem hst hu
  have hp := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  have h₁ : τ 0 = s := hp.2.1
  have h₂ : τ (Fin.last (m+1)) = t := hp.2.2
  have hE : oyMultiCutFractions τ = oyCutFractions s t u := by
    funext i
    unfold oyMultiCutFractions
    rw [h₁,h₂]
    rfl
  have he := measureReal_oyJumpLaw_prod_gapCountAgreement m k τ hτ
  dsimp only at he
  rw [h₁,h₂,hE] at he
  change ((oyJumpLaw k s t).prod (oyJumpLaw k s t)).real (oyBridgeGapCountAgreement m k τ) ≤ _
  rw [he]
  exact hB m k hk hst u hu

end HalfSpaceKPZ.Polymer

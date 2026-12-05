module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalPairPathTransport
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalPairInverse

/-! # Adjacent insertion on an arbitrary stopped pair of real paths -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def oyGiventalRightLink (a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-exp (b-a)))

theorem measurable_oyGiventalRightLink :
    Measurable (fun q : ℝ × ℝ ↦ oyGiventalRightLink q.1 q.2) :=
  (measurable_snd.sub measurable_fst).exp.neg.exp.ennreal_ofReal

/-- The adjacent insertion observes two stopped real paths and the
actual lower terminal location. -/
@[expose] def oyGiventalPairWindow (T : ℝ≥0) (a b : ℝ) (d y : C(ℝ,ℝ)) :
    (Fin 2 → C(ℝ,ℝ)) × ℝ :=
  (fun i ↦ oyPathWindowStop T (oyGiventalFiniteInsertion 1 ![a,b] (fun _ ↦ y) d i),y T)

theorem measurable_oyGiventalPairWindow (T : ℝ≥0) (a b : ℝ) :
    Measurable (fun p : C(ℝ,ℝ) × C(ℝ,ℝ) ↦ oyGiventalPairWindow T a b p.1 p.2) := by
  have h : Measurable (fun p : C(ℝ,ℝ) × C(ℝ,ℝ) ↦
      oyGiventalFiniteInsertion 1 ![a,b] (fun _ ↦ p.2) p.1) :=
    (continuous_oyGiventalFiniteInsertion 1).measurable.comp
      (measurable_const.prodMk ((Measurable.of_eval fun _ ↦ measurable_snd).prodMk measurable_fst))
  exact (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp
    ((measurable_pi_apply i).comp h)).prodMk ((ContinuousMap.measurable_eval _).comp measurable_snd)

theorem oyPathWindowStop_apply_of_mem (T : ℝ≥0) (p : C(ℝ,ℝ)) {s : ℝ}
    (hs : s ∈ Icc 0 (T:ℝ)) : oyPathWindowStop T p s = p s := by
  change p (min (max 0 s) (T:ℝ)) = p s
  rw [max_eq_right hs.1,min_eq_left hs.2]

theorem oyPathWindowStop_eq (T : ℝ≥0) (p q : C(ℝ,ℝ))
    (h : EqOn p q (Icc 0 (T:ℝ))) : oyPathWindowStop T p = oyPathWindowStop T q := by
  ext s
  exact h ⟨le_min (le_max_left _ _) T.coe_nonneg,min_le_right _ _⟩

theorem oyGiventalPairWindow_eq_of_eqOn (T : ℝ≥0) (a b : ℝ) (d d' y y' : C(ℝ,ℝ))
    (hd : EqOn d d' (Icc 0 (T:ℝ))) (hy : EqOn y y' (Icc 0 (T:ℝ))) :
    oyGiventalPairWindow T a b d y = oyGiventalPairWindow T a b d' y' := by
  have h0 : (0:ℝ) ∈ Icc 0 (T:ℝ) := ⟨le_rfl,T.coe_nonneg⟩
  apply Prod.ext
  · funext i
    apply oyPathWindowStop_eq
    exact fun s hs ↦ oyGiventalFiniteInsertion_eq_of_inputs 1 ![a,b] (fun _ ↦ y)
      (fun _ ↦ y') d d' (fun _ ↦ hy) (fun t ht ↦ by rw [hd ht, hd h0]) s hs i
  · exact hy ⟨T.coe_nonneg,le_rfl⟩

theorem oyGiventalPairWindow_stop_fresh (T : ℝ≥0) (a b : ℝ) (d y : C(ℝ,ℝ)) :
    oyGiventalPairWindow T a b (oyPathWindowStop T d) y = oyGiventalPairWindow T a b d y :=
  oyGiventalPairWindow_eq_of_eqOn T a b _ _ _ _
    (fun _ hs ↦ oyPathWindowStop_apply_of_mem T d hs) (fun _ _ ↦ rfl)

theorem oyGiventalPairWindow_zero (T : ℝ≥0) (a b : ℝ) (d y : C(ℝ,ℝ)) (i : Fin 2) :
    (oyGiventalPairWindow T a b d y).1 i 0 = (![a,b] : Fin 2 → ℝ) i := by
  change oyPathWindowStop T (oyGiventalFiniteInsertion 1 ![a,b] (fun _ ↦ y) d i) 0 = _
  rw [oyPathWindowStop_apply_of_mem T _ ⟨le_rfl,T.coe_nonneg⟩, oyGiventalFiniteInsertion_zero]

theorem oyGiventalPairWindow_paths (T : ℝ≥0) (a b : ℝ) (d y : C(ℝ,ℝ)) :
    let D := finiteInsertionDriver a d
    let L := finiteInsertionCorrection D y
    (oyGiventalPairWindow T a b d y).1 0 = oyPathWindowStop T (D+L) ∧
      (oyGiventalPairWindow T a b d y).1 1 =
        oyPathWindowStop T (finiteInsertionDriver b (y-L)) := by
  intro D L
  constructor
  · apply oyPathWindowStop_eq
    intro s _
    rw [oyGiventalFiniteInsertion_apply_head]
    rfl
  · apply oyPathWindowStop_eq
    intro s _
    have h := oyGiventalFiniteInsertion_apply_tail 0 (![a,b] : Fin 2 → ℝ)
      (fun _ ↦ y) d 0 s
    change oyGiventalFiniteInsertion 1 ![a,b] (fun _ ↦ y) d 1 s =
      oyGiventalFiniteInsertion 0 (Fin.tail ![a,b]) (Fin.tail (fun _ : Fin 1 ↦ y)) (y-L) 0 s at h
    rw [h,oyGiventalFiniteInsertion_apply_zero]
    rfl

private theorem oyGiventalPairInverseMass_stopped (T : ℝ≥0) (u v : C(ℝ,ℝ)) (y s : ℝ) :
    oyGiventalPairInverseMass T (oyPathWindowStop T u) (oyPathWindowStop T v) y s =
      oyGiventalPairInverseMass T u v y s := by
  rw [oyGiventalPairInverseMass,oyGiventalPairInverseMass,oyPathWindowStop_apply_of_mem T v
    ⟨T.coe_nonneg,le_rfl⟩]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (min_le_right (max 0 s) (T:ℝ))] at ht
  have h : t ∈ Icc 0 (T:ℝ) :=
    ⟨(le_min (le_max_left _ _) T.coe_nonneg).trans ht.1,ht.2⟩
  dsimp only
  rw [oyPathWindowStop_apply_of_mem T u h,oyPathWindowStop_apply_of_mem T v h]

theorem oyGiventalPairWindow_recover (T : ℝ≥0) (a b : ℝ) (d y : C(ℝ,ℝ))
    {s : ℝ} (hs : s ∈ Icc 0 (T:ℝ)) :
    let Q := oyGiventalPairWindow T a b d y
    oyGiventalPairRecoverLower T (Q.1 0) (Q.1 1) Q.2 s = y s ∧
      oyGiventalPairRecoverFresh T (Q.1 0) (Q.1 1) Q.2 s = finiteInsertionDriver a d s := by
  intro Q
  obtain ⟨h₀,h₁⟩ := oyGiventalPairWindow_paths T a b d y
  change Q.1 0 = _ at h₀
  change Q.1 1 = _ at h₁
  have h₂ : Q.2 = y T := rfl
  rw [h₀,h₁,h₂]
  let D := finiteInsertionDriver a d
  let U := D+finiteInsertionCorrection D y
  let V := finiteInsertionDriver b (y-finiteInsertionCorrection D y)
  change oyGiventalPairRecoverLower T (oyPathWindowStop T U) (oyPathWindowStop T V) (y T) s = y s ∧
    oyGiventalPairRecoverFresh T (oyPathWindowStop T U) (oyPathWindowStop T V) (y T) s = D s
  have h := oyGiventalPairRecover_forward T b D y hs
  change oyGiventalPairRecoverLower T U V (y T) s = _ ∧
    oyGiventalPairRecoverFresh T U V (y T) s = _ at h
  constructor
  · change oyPathWindowStop T V s-log (oyGiventalPairInverseMass T
      (oyPathWindowStop T U) (oyPathWindowStop T V) (y T) s) = _
    rw [oyPathWindowStop_apply_of_mem T V hs,oyGiventalPairInverseMass_stopped]
    exact h.1
  · change oyPathWindowStop T U s-log (oyGiventalPairInverseMass T
      (oyPathWindowStop T U) (oyPathWindowStop T V) (y T) 0 / oyGiventalPairInverseMass T
      (oyPathWindowStop T U) (oyPathWindowStop T V) (y T) s) = _
    rw [oyPathWindowStop_apply_of_mem T U hs,oyGiventalPairInverseMass_stopped,
      oyGiventalPairInverseMass_stopped]
    exact h.2

theorem measurable_oyBrownianStartedPath_joint :
    Measurable (fun q : ℝ × C(ℝ≥0,ℝ) ↦ oyBrownianStartedPath q.1 q.2) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ measurable_fst.add
    ((ContinuousMap.measurable_eval t.toNNReal).comp measurable_snd)

theorem lintegral_oyGiventalPairWindow_right {T : ℝ≥0} (hT : 0 < T) (a b : ℝ)
    (f : (Fin 2 → C(ℝ,ℝ)) × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z : ℝ, oyGiventalRightLink a z *
      ∫⁻ p, f (oyGiventalPairWindow T a b (oyBrownianStartedPath a p.1)
        (oyBrownianStartedPath z p.2)) ∂brownianPathLaw.prod brownianPathLaw) =
      ∫⁻ p, (∫⁻ y : ℝ, oyGiventalRightLink (oyBrownianStartedPath a p.1 T) y *
        f ((fun i ↦ oyPathWindowStop T (oyRankTwoFreeRows ![a,b] p i)),y))
        ∂brownianPathLaw.prod brownianPathLaw := by
  let Ω := C(ℝ≥0,ℝ)
  let c := (a+b)/2
  let x := (a-b)/2
  have ha : c+x = a := by unfold c x; ring
  have hb : c-x = b := by unfold c x; ring
  have hz : oyRankTwoRow c x = ![a,b] := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
  let G (z : ℝ) := oyGiventalRightLink a z *
    ∫⁻ p : Ω × Ω, f (oyGiventalPairWindow T a b (oyBrownianStartedPath a p.1)
      (oyBrownianStartedPath z p.2)) ∂brownianPathLaw.prod brownianPathLaw
  have mF : Measurable (fun q : ℝ × (Ω × Ω) ↦
      f (oyGiventalPairWindow T a b (oyBrownianStartedPath a q.2.1)
        (oyBrownianStartedPath q.1 q.2.2))) := mf.comp
    ((measurable_oyGiventalPairWindow T a b).comp
      (((measurable_oyBrownianStartedPath a).comp measurable_snd.fst).prodMk
        (measurable_oyBrownianStartedPath_joint.comp (measurable_fst.prodMk measurable_snd.snd))))
  have mG : Measurable G :=
    (measurable_oyGiventalRightLink.comp (measurable_const.prodMk measurable_id)).mul
      mF.lintegral_prod_right'
  change (∫⁻ z, G z) = _
  have hMap : (volume : Measure ℝ).map (fun z ↦ c+z) = volume :=
    (measurePreserving_add_left (volume : Measure ℝ) c).map_eq
  have mAdd : Measurable (fun z : ℝ ↦ c+z) := measurable_id.const_add _
  conv_lhs => rw [←hMap,lintegral_map mG mAdd]
  have h := lintegral_oyGiventalStoppedPair_right hT c x f mf
  rw [hz,ha] at h
  have hL (v : ℝ) : G (c+v) = ENNReal.ofReal (exp (-exp (v-x))) *
      ∫⁻ p : Ω × Ω, f (oyGiventalStoppedPair T c x v p) ∂brownianPathLaw.prod brownianPathLaw := by
    unfold G oyGiventalRightLink
    rw [show c+v-a = v-x by linarith [ha]]
    congr 1
    apply lintegral_congr
    intro p
    apply congrArg f
    apply Prod.ext
    · funext i
      apply oyPathWindowStop_eq
      rw [←hz]
      refine fun s hs ↦ oyGiventalFiniteInsertion_eq_of_inputs 1 (oyRankTwoRow c x) _ _ _ _
        (fun i t ht ↦ ?_) (fun t ht ↦ ?_) s hs i
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      · simp only [oyBrownianStartedPath, ContinuousMap.coe_mk, Real.toNNReal_zero]
        ring
    · simp only [oyGiventalPairWindow,oyGiventalStoppedPair,oyBrownianStartedPath,ContinuousMap.coe_mk,
        Real.toNNReal_coe]
  simp_rw [hL]
  simpa only [oyGiventalRightLink,oyBrownianStartedPath,ContinuousMap.coe_mk,Real.toNNReal_coe] using h

end HalfSpaceKPZ.Polymer

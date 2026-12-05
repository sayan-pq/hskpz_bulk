module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalStoppedInsertion

/-! # Product integral coordinates for arbitrary-width stopped transformations -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem lintegral_finCons {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ] (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p, f p ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) =
      ∫⁻ a, (∫⁻ p, f (Fin.cons a p) ∂Measure.pi (fun _ : Fin n ↦ μ)) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) 0
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm e
  have hE (p : A × (Fin n → A)) : e.symm p = Fin.cons p.1 p.2 := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_zero]
    congr 1
  have m : Measurable (fun p : A × (Fin n → A) ↦ f (e.symm p)) := mf.comp e.symm.measurable
  rw [←h.map_eq,lintegral_map mf e.symm.measurable,lintegral_prod _ m.aemeasurable]
  simp_rw [hE]

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private abbrev ObsPair := (Fin 2 → Path) × ℝ
private noncomputable abbrev P : Measure Driver := brownianPathLaw

/-- Apply the stopped adjacent Brownian transport with arbitrary
independently integrated auxiliary data. -/
theorem lintegral_oyGiventalFirstWindow_right {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] {T : ℝ≥0} (hT : 0 < T) (a b : ℝ)
    (f : S × ((Fin 2 → C(ℝ,ℝ)) × ℝ) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p₀ : C(ℝ≥0,ℝ), (∫⁻ z : ℝ × C(ℝ≥0,ℝ), (∫⁻ s : S, oyGiventalRightLink a z.1 *
      f (s,oyGiventalPairWindow T a b (oyBrownianStartedPath a p₀) (oyBrownianStartedPath z.1 z.2))
      ∂μ) ∂(volume : Measure ℝ).prod brownianPathLaw) ∂brownianPathLaw) =
    ∫⁻ q : C(ℝ≥0,ℝ) × ℝ, oyGiventalRightLink (oyBrownianStartedPath a q.1 T) q.2 *
      (∫⁻ p₁ : C(ℝ≥0,ℝ), (∫⁻ s : S, f
        (s,(![oyPathWindowStop T (oyBrownianStartedPath a q.1),
          oyPathWindowStop T (oyBrownianStartedPath b p₁)],q.2)) ∂μ)
        ∂brownianPathLaw) ∂brownianPathLaw.prod volume := by
  let M : Measure (ℝ × Driver) := (volume : Measure ℝ).prod P
  let g (q : ObsPair) := ∫⁻ s, f (s,q) ∂μ
  have mg : Measurable g := (mf.comp measurable_swap).lintegral_prod_right'
  let X (p₀ : Driver) (z : ℝ × Driver) :=
    oyGiventalPairWindow T a b (oyBrownianStartedPath a p₀) (oyBrownianStartedPath z.1 z.2)
  have mX : Measurable (fun q : Driver × (ℝ × Driver) ↦ X q.1 q.2) :=
    (measurable_oyGiventalPairWindow T a b).comp
      (((measurable_oyBrownianStartedPath a).comp measurable_fst).prodMk
        (measurable_oyBrownianStartedPath_joint.comp measurable_snd))
  let L (q : Driver × (ℝ × Driver)) := oyGiventalRightLink a q.2.1 * g (X q.1 q.2)
  have mL : Measurable L :=
    (measurable_oyGiventalRightLink.comp (measurable_const.prodMk measurable_snd.fst)).mul (mg.comp mX)
  have hPull (p₀ : Driver) (z : ℝ × Driver) :
      (∫⁻ s : S, oyGiventalRightLink a z.1*f (s,X p₀ z) ∂μ) = L (p₀,z) := by
    have m : Measurable (fun s : S ↦ f (s,X p₀ z)) := mf.comp measurable_prodMk_right
    exact lintegral_const_mul _ m
  change (∫⁻ p₀ : Driver, (∫⁻ z : ℝ × Driver, (∫⁻ s : S, oyGiventalRightLink a z.1*
    f (s,X p₀ z) ∂μ) ∂M) ∂P) = _
  simp_rw [hPull]
  have hSwap :
      (∫⁻ p₀ : Driver, ∫⁻ z : ℝ × Driver, L (p₀,z) ∂M ∂P) =
      ∫⁻ z : ℝ × Driver, ∫⁻ p₀ : Driver, L (p₀,z) ∂P ∂M :=
    lintegral_lintegral_swap mL.aemeasurable
  rw [hSwap]
  have mLi : Measurable (fun z : ℝ × Driver ↦ ∫⁻ p₀ : Driver, L (p₀,z) ∂P) :=
    (mL.comp measurable_swap).lintegral_prod_right'
  unfold M
  rw [lintegral_prod _ mLi.aemeasurable]
  have hL (a' : ℝ) (p₁ : Driver) :
      (∫⁻ p₀, L (p₀,(a',p₁)) ∂P) =
        oyGiventalRightLink a a' * ∫⁻ p₀, g (X p₀ (a',p₁)) ∂P := by
    have m : Measurable (fun p₀ : Driver ↦ g (X p₀ (a',p₁))) :=
      (mg.comp mX).comp (measurable_prodMk_right (y := (a',p₁)))
    exact lintegral_const_mul (μ := P) (oyGiventalRightLink a a') m
  simp_rw [hL]
  have mLi' (a' : ℝ) : Measurable (fun p₁ : Driver ↦ ∫⁻ p₀ : Driver, g (X p₀ (a',p₁)) ∂P) :=
    (show Measurable (fun q : Driver × Driver ↦ g (X q.2 (a',q.1))) from
      mg.comp (mX.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))).lintegral_prod_right'
  have hLin (a' : ℝ) :
      (∫⁻ p₁, oyGiventalRightLink a a' * ∫⁻ p₀, g (X p₀ (a',p₁)) ∂P ∂P) =
        oyGiventalRightLink a a' * ∫⁻ q : Driver × Driver, g (X q.1 (a',q.2)) ∂P.prod P := by
    rw [lintegral_const_mul _ (mLi' a')]
    congr 1
    have m : Measurable (fun q : Driver × Driver ↦ g (X q.1 (a',q.2))) :=
      mg.comp (mX.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    exact (lintegral_prod_symm _ m.aemeasurable).symm
  simp_rw [hLin]
  have h := lintegral_oyGiventalPairWindow_right hT a b g mg
  change (∫⁻ a' : ℝ, oyGiventalRightLink a a' * ∫⁻ q : Driver × Driver,
    g (X q.1 (a',q.2)) ∂P.prod P) = _
  rw [h]
  let R (p₀ p₁ : Driver) : Fin 2 → Path :=
    ![oyPathWindowStop T (oyBrownianStartedPath a p₀),oyPathWindowStop T (oyBrownianStartedPath b p₁)]
  have hR (q : Driver × Driver) : (fun i ↦ oyPathWindowStop T (oyRankTwoFreeRows ![a,b] q i)) =
      R q.1 q.2 := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hR]
  let K (q : (Driver × Driver) × ℝ) :=
    oyGiventalRightLink (oyBrownianStartedPath a q.1.1 T) q.2*g (R q.1.1 q.1.2,q.2)
  have mR : Measurable (fun q : Driver × Driver ↦ R q.1 q.2) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact (measurable_oyPathWindowStop T).comp
        ((measurable_oyBrownianStartedPath a).comp measurable_fst)
    · exact (measurable_oyPathWindowStop T).comp
        ((measurable_oyBrownianStartedPath b).comp measurable_snd)
  have mK : Measurable K := (measurable_oyGiventalRightLink.comp
    (((ContinuousMap.measurable_eval _).comp ((measurable_oyBrownianStartedPath a).comp
      measurable_fst.fst)).prodMk measurable_snd)).mul
      (mg.comp ((mR.comp measurable_fst).prodMk measurable_snd))
  have mKI : Measurable (fun q : Driver × Driver ↦ ∫⁻ y : ℝ, K (q,y)) :=
    mK.lintegral_prod_right'
  change (∫⁻ q, (∫⁻ y : ℝ, K (q,y)) ∂P.prod P) = _
  rw [lintegral_prod _ mKI.aemeasurable]
  have mOut : Measurable (fun q : Driver × ℝ ↦
      oyGiventalRightLink (oyBrownianStartedPath a q.1 T) q.2 *
        ∫⁻ p₁, g (R q.1 p₁,q.2) ∂P) := by
    have m : Measurable (fun q : (Driver × ℝ) × Driver ↦ g (R q.1.1 q.2,q.1.2)) :=
      mg.comp ((mR.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
    exact (measurable_oyGiventalRightLink.comp
      (((ContinuousMap.measurable_eval _).comp ((measurable_oyBrownianStartedPath a).comp
        measurable_fst)).prodMk measurable_snd)).mul m.lintegral_prod_right'
  change _ = ∫⁻ q : Driver × ℝ, oyGiventalRightLink (oyBrownianStartedPath a q.1 T) q.2 *
    (∫⁻ p₁, g (R q.1 p₁,q.2) ∂P) ∂P.prod volume
  rw [lintegral_prod _ mOut.aemeasurable]
  apply lintegral_congr
  intro p₀
  have m (y : ℝ) : Measurable (fun p₁ : Driver ↦ g (R p₀ p₁,y)) :=
    mg.comp ((mR.comp (measurable_prodMk_left (x := p₀))).prodMk measurable_const)
  have hK (y : ℝ) :
      (∫⁻ p₁ : Driver, K ((p₀,p₁),y) ∂P) =
        oyGiventalRightLink (oyBrownianStartedPath a p₀ T) y*(∫⁻ p₁, g (R p₀ p₁,y) ∂P) :=
    lintegral_const_mul (μ := P) (oyGiventalRightLink (oyBrownianStartedPath a p₀ T) y) (m y)
  simp_rw [←hK]
  have m' : Measurable (fun q : Driver × ℝ ↦ K ((p₀,q.1),q.2)) :=
    mK.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact lintegral_lintegral_swap m'.aemeasurable

end HalfSpaceKPZ.Polymer

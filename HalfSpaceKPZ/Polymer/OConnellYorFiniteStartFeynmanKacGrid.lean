module

public import HalfSpaceKPZ.Polymer.BrownianTodaPinnedWeightedTests
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankSemigroup

/-! # Finite grids of the weighted Brownian representation of Toda paths -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem hGrid_eq_joint (n : ℕ) {T : ℝ≥0} (hT : 0 < T) {k : ℕ}
    (τ : Fin k → ℝ≥0)
    (x y : Fin (n+1) → ℝ) (z : Fin k → Fin (n+1) → ℝ) :
    let t := Fin.snoc (α := fun _ ↦ ℝ≥0) τ T
    let q := Fin.snoc (α := fun _ ↦ Fin (n+1) → ℝ) z y
    brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x y *
      brownianTodaBridgeGridDensity T oyTodaHamiltonian τ x y z =
      brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState
        (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) x)
        (fun j ↦ (t j:ℝ)) q := by
  let H := oyTodaHamiltonian
  let h := oyTodaWhittakerGroundState (n := n)
  let t := Fin.snoc (α := fun _ ↦ ℝ≥0) τ T
  let q := Fin.snoc (α := fun _ ↦ Fin (n+1) → ℝ) z y
  let t' := augmentBridgeGrid 0 T τ
  let q' := augmentBridgeGrid x y z
  have hp : 0 < brownianTodaHTransition H h T x y := by
    unfold brownianTodaHTransition
    exact mul_pos (div_pos (oyTodaWhittakerGroundState_pos _) (oyTodaWhittakerGroundState_pos _))
      (brownianTodaTransitionDensity_pos hT H (fun q ↦ (exp_pos q).le) x y)
  change brownianTodaHTransition H h T x y*brownianTodaBridgeGridDensity T H τ x y z = _
  rw [← brownianTodaHTransition_bridgeGridDensity T H h oyTodaWhittakerGroundState_pos]
  rw [mul_div_cancel₀ _ hp.ne']
  change (∏ j : Fin (k+1), brownianTodaHTransition H h (t' j.succ-t' j.castSucc)
    (q' j.castSucc) (q' j.succ)) = _
  rw [Fin.prod_univ_succ]
  unfold brownianTodaHGridDensity
  congr 1
  change brownianTodaHTransition H h (t 0-0) x (q 0) = _
  rw [tsub_zero]

private theorem measurable_brownianTodaTransitionDensity_of_observations {A : Type*} [MeasurableSpace A]
    {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (f g : A → Fin (n+1) → ℝ) (mf : Measurable f) (mg : Measurable g) :
    Measurable (fun p ↦ brownianTodaTransitionDensity T H (f p) (g p)) := by
  let d (p : BrownianBridgeEndpointPair (n+1)) := brownianTodaTransitionDensity T H p.1 p.2
  have md : Measurable d := measurable_brownianTodaTransitionDensity (n := n) hT H
  change Measurable (d ∘ fun p ↦ (f p,g p))
  exact md.comp (mf.prodMk mg)

/-- Measurability of the positive-time finite-start transition density. -/
theorem measurable_oyFiniteTodaTransition_fixedStart {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (x : Fin (n+1) → ℝ) :
    Measurable (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x) := by
  unfold brownianTodaHTransition
  have mh := measurable_oyTodaWhittakerGroundState (n := n)
  have mD := measurable_brownianTodaTransitionDensity_of_observations hT oyTodaHamiltonian
    (fun _ : Fin (n+1) → ℝ ↦ x) id measurable_const measurable_id
  exact (mh.div measurable_const).mul mD

private theorem measurable_brownianTodaBridgeGrid_fixedStart {n k : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ j, τ j ∈ Ioo 0 T)
    (x : Fin (n+1) → ℝ) : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin k → Fin (n+1) → ℝ) ↦
      brownianTodaBridgeGridDensity T H τ x p.1 p.2) := by
  let X := Fin (n+1) → ℝ
  let Z := Fin k → X
  let u := augmentBridgeGrid 0 T τ
  have hu : StrictMono u := strictMono_augmentBridgeGrid hT τ hτ hBetween
  let Q (p : X × Z) (i : Fin (k+2)) := augmentBridgeGrid x p.1 p.2 i
  have mQ (i : Fin (k+2)) : Measurable (fun p : X × Z ↦ Q p i) := by
    refine Fin.cases measurable_const (fun i ↦ ?_) i
    refine Fin.lastCases ?_ (fun l ↦ ?_) i
    · have hLast : (fun p : X × Z ↦ Q p (Fin.last k).succ) = Prod.fst := by
        funext p
        simp [Q,augmentBridgeGrid]
      rw [hLast]
      exact measurable_fst
    · have hMid : (fun p : X × Z ↦ Q p l.castSucc.succ) = fun p ↦ p.2 l := by
        funext p
        exact augmentBridgeGrid_interior _ _ _ _
      rw [hMid]
      exact (measurable_pi_apply l).comp measurable_snd
  have mProd (j : Fin (k+1)) : Measurable (fun p : X × Z ↦
      brownianTodaTransitionDensity (u j.succ-u j.castSucc) H (Q p j.castSucc) (Q p j.succ)) := by
    let d := u j.succ-u j.castSucc
    have hd : 0 < d := tsub_pos_of_lt (hu Fin.castSucc_lt_succ)
    exact measurable_brownianTodaTransitionDensity_of_observations hd H _ _ (mQ j.castSucc) (mQ j.succ)
  have mNum : Measurable (fun p : X × Z ↦ ∏ j : Fin (k+1),
      brownianTodaTransitionDensity (u j.succ-u j.castSucc) H (Q p j.castSucc) (Q p j.succ)) :=
    Finset.measurable_prod _ fun j _ ↦ mProd j
  have mDen : Measurable (fun p : X × Z ↦ brownianTodaTransitionDensity T H x p.1) :=
    measurable_brownianTodaTransitionDensity_of_observations hT H _ _ measurable_const measurable_fst
  exact mNum.div mDen

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- At an ordered grid whose last observation is `T`, the Brownian
Toda weight and the terminal Whittaker ratio give the exact product
of finite-start Doob-transition densities. -/
theorem lintegral_brownianTodaFiniteStart_grid {n k : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (τ : Fin k → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ j, τ j ∈ Ioo 0 T)
    (x : Fin (n+1) → ℝ) (f : (Fin (k+1) → Fin (n+1) → ℝ) → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
    let w (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
    let t := Fin.snoc (α := fun _ ↦ ℝ≥0) τ T
    (ENNReal.ofReal (oyTodaWhittakerGroundState x))⁻¹ * (∫⁻ p,
      ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (w p))*
      (ENNReal.ofReal (oyTodaWhittakerGroundState (fun i ↦ x i+p i T))*f (fun j i ↦ w p i (t j))) ∂μ) =
      ∫⁻ q, ENNReal.ofReal (brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState
        (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) x)
        (fun j ↦ (t j:ℝ)) q)*f q := by
  let H := oyTodaHamiltonian
  let h := oyTodaWhittakerGroundState (n := n)
  let X := Fin (n+1) → ℝ
  let Z := Fin k → X
  let Q := Fin (k+1) → X
  let D := BrownianBridgeFamily (n+1)
  let μ : Measure D := Measure.pi fun _ ↦ brownianPathLaw
  let w (p : D) (i : Fin (n+1)) := brownianScaledTranslated (x i) 1 (p i)
  let t := Fin.snoc (α := fun _ ↦ ℝ≥0) τ T
  let R (p : D) (j : Fin k) (i : Fin (n+1)) := p i (τ j)
  let E : Q ≃ᵐ X × Z := MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) (Fin.last k)
  let G (p : X × Z) := Fin.snoc (α := fun _ ↦ X) p.2 p.1
  have hG : G = E.symm := by
    funext p
    apply E.injective
    rw [MeasurableEquiv.apply_symm_apply]
    change (G p (Fin.last k),fun j ↦ G p ((Fin.last k).succAbove j)) = p
    apply Prod.ext
    · change Fin.snoc (α := fun _ ↦ X) p.2 p.1 (Fin.last k) = p.1
      exact Fin.snoc_last _ _
    · funext j
      change Fin.snoc (α := fun _ ↦ X) p.2 p.1 ((Fin.last k).succAbove j) = p.2 j
      rw [Fin.succAbove_last_apply,Fin.snoc_castSucc]
  have mG : Measurable G := hG.symm ▸ E.symm.measurable
  have hMP : MeasurePreserving E volume ((volume : Measure X).prod volume) := by
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) ↦ X) (Fin.last k)
    change MeasurePreserving E volume _ at he
    rwa [Measure.volume_eq_prod] at he
  let F (p : X × D) := ENNReal.ofReal (h p.1)*f (G (p.1,R p.2))
  have mR : Measurable R := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (τ j)).comp (measurable_pi_apply i)
  have mF : Measurable F := (measurable_oyTodaWhittakerGroundState.comp measurable_fst).ennreal_ofReal.mul
    (mf.comp (mG.comp (measurable_fst.prodMk (mR.comp measurable_snd))))
  have hF (y : X) (u v : D) (he : ∀ i, EqOn (u i) (v i) (Iic T)) : F (y,u) = F (y,v) := by
    have hR : R u = R v := funext fun j ↦ funext fun i ↦ he i (hBetween j).2.le
    change ENNReal.ofReal (h y)*f (G (y,R u)) = _
    rw [hR]
  have hEval (p : D) : (fun j i ↦ w p i (t j)) = G ((fun i ↦ x i+p i T),R (w p)) := by
    funext j i
    refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp only [G,Fin.snoc_last,t]
      change x i+1*p i T = _
      rw [one_mul]
    · simp only [G,Fin.snoc_castSucc,t,R]
  change (ENNReal.ofReal (h x))⁻¹ * (∫⁻ p,
    ENNReal.ofReal (brownianTodaRealWeight T H (w p))*
      (ENNReal.ofReal (h (fun i ↦ x i+p i T))*f (fun j i ↦ w p i (t j))) ∂μ) = _
  simp_rw [hEval]
  change (ENNReal.ofReal (h x))⁻¹ * (∫⁻ p,
    ENNReal.ofReal (brownianTodaRealWeight T H (w p))*F ((fun i ↦ x i+p i T),w p) ∂μ) = _
  rw [lintegral_brownianTodaWeighted_window hT H x F mF hF]
  let d (p : X × Z) := brownianTodaBridgeGridDensity T H τ x p.1 p.2
  have md : Measurable (fun p : X × Z ↦ ENNReal.ofReal (d p)) :=
    (measurable_brownianTodaBridgeGrid_fixedStart hT H τ hτ hBetween x).ennreal_ofReal
  have hPin (y : X) : (∫⁻ p, ENNReal.ofReal (brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p))*
      F (y,brownianTodaPinnedPaths T x y p) ∂μ) =
      (ENNReal.ofReal (brownianTodaBridgeMass T H x y)*ENNReal.ofReal (h y)) *
        ∫⁻ z, ENNReal.ofReal (d (y,z))*f (G (y,z)) := by
    rw [lintegral_brownianTodaPinned_weighted H (fun q ↦ (exp_pos q).le) x y (fun u ↦ F (y,u))
      (mF.comp measurable_prodMk_left)]
    let g (z : Z) := f (G (y,z))
    let ρ := brownianSoftBridgeWindowLaw T H 1 x y
    have mTest : Measurable g := (mf.comp mG).comp measurable_prodMk_left
    have hMul : (∫⁻ p, ENNReal.ofReal (h y)*g (R p) ∂ρ) =
        ENNReal.ofReal (h y)*∫⁻ p, g (R p) ∂ρ := lintegral_const_mul _ (mTest.comp mR)
    have hRead : (∫⁻ p, g (R p) ∂ρ) = ∫⁻ z, ENNReal.ofReal (d (y,z))*g z := by
      have hMap : ρ.map R = volume.withDensity (fun z : Z ↦ ENNReal.ofReal (d (y,z))) :=
        map_brownianSoftBridgeWindowLaw_grid_eq_toda hT H (fun q ↦ (exp_pos q).le) τ hτ hBetween x y
      have mD : Measurable (fun z : Z ↦ ENNReal.ofReal (d (y,z))) := md.comp measurable_prodMk_left
      rw [← lintegral_map mTest mR,hMap,lintegral_withDensity_eq_lintegral_mul _ mD mTest]
      rfl
    change _ * (∫⁻ p, ENNReal.ofReal (h y)*g (R p) ∂ρ) = _
    rw [hMul,hRead,← mul_assoc]
  change _ * (∫⁻ y, ENNReal.ofReal (independentHeatDensity T x y)*
    (∫⁻ p, ENNReal.ofReal (brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p))*
      F (y,brownianTodaPinnedPaths T x y p) ∂μ)) = _
  simp_rw [hPin]
  let K (q : Q) := ENNReal.ofReal (brownianTodaHGridDensity H h
    (brownianTodaHTransition H h (t 0) x) (fun j ↦ (t j:ℝ)) q)*f q
  have ht' := strictMono_augmentBridgeGrid hT τ hτ hBetween
  have h₀ : 0 < t 0 := ht' (show (0 : Fin (k+2)) < (0 : Fin (k+1)).succ from Fin.succ_pos _)
  have ht : StrictMono (fun j ↦ (t j:ℝ)) := fun i j hij ↦
    NNReal.coe_lt_coe.mpr (ht' (Fin.succ_lt_succ_iff.mpr hij))
  have mα : Measurable (brownianTodaHTransition H h (t 0) x) :=
    measurable_oyFiniteTodaTransition_fixedStart h₀ x
  have mK : Measurable K := ((measurable_brownianTodaHGridDensity H
    measurable_oyTodaWhittakerGroundState mα _ ht).ennreal_ofReal).mul mf
  have he : (∫⁻ q, K q) = ∫⁻ p, K (G p) ∂(volume : Measure X).prod (volume : Measure Z) := by
    rw [hG,← lintegral_map mK E.symm.measurable]
    exact congrArg (fun m : Measure Q ↦ ∫⁻ q, K q ∂m) (hMP.symm E).map_eq.symm
  change _ = ∫⁻ q, K q
  have mKG : Measurable (fun p : X × Z ↦ K (G p)) := mK.comp mG
  rw [he,lintegral_prod _ mKG.aemeasurable]
  have mTest : Measurable (fun p : X × Z ↦ ENNReal.ofReal (d p)*f (G p)) := md.mul (mf.comp mG)
  have mOuter : Measurable (fun y : X ↦ ENNReal.ofReal (independentHeatDensity T x y)*
      ((ENNReal.ofReal (brownianTodaBridgeMass T H x y)*ENNReal.ofReal (h y))*
        ∫⁻ z, ENNReal.ofReal (d (y,z))*f (G (y,z)))) := by
    have mHeat : Measurable (fun y : X ↦ ENNReal.ofReal (independentHeatDensity T x y)) := by
      unfold independentHeatDensity
      apply Measurable.ennreal_ofReal
      simp_rw [heatKernel_apply]
      fun_prop
    let M (p : X × X) := brownianTodaBridgeMass T H p.1 p.2
    have mM : Measurable M := measurable_brownianTodaBridgeMass (n := n) hT H
    have mMass : Measurable (fun y : X ↦ brownianTodaBridgeMass T H x y) := by
      change Measurable (M ∘ (Prod.mk x : X → X × X))
      exact mM.comp measurable_prodMk_left
    exact mHeat.mul ((mMass.ennreal_ofReal.mul measurable_oyTodaWhittakerGroundState.ennreal_ofReal).mul
      mTest.lintegral_prod_right')
  rw [← lintegral_const_mul _ mOuter]
  apply lintegral_congr
  intro y
  let a := (ENNReal.ofReal (h x))⁻¹ * ENNReal.ofReal (independentHeatDensity T x y)*
    ENNReal.ofReal (brownianTodaBridgeMass T H x y)*ENNReal.ofReal (h y)
  change _ = ∫⁻ z, K (G (y,z))
  have hA : a = ENNReal.ofReal (brownianTodaHTransition H h T x y) := by
    have hF' : 0 ≤ independentHeatDensity T x y := Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
    have hB := (brownianTodaBridgeMass_pos T H (fun q ↦ (exp_pos q).le) x y).le
    have hX := oyTodaWhittakerGroundState_pos x
    have hY := oyTodaWhittakerGroundState_pos y
    unfold a brownianTodaHTransition brownianTodaTransitionDensity
    rw [← ENNReal.ofReal_inv_of_pos hX,← ENNReal.ofReal_mul (inv_nonneg.mpr hX.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hX.le) hF'),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (inv_nonneg.mpr hX.le) hF') hB)]
    congr 1
    ring
  simp only [← mul_assoc]
  change a*(∫⁻ z, ENNReal.ofReal (d (y,z))*f (G (y,z))) = _
  have mSection : Measurable (fun z : Z ↦ ENNReal.ofReal (d (y,z))*f (G (y,z))) :=
    mTest.comp measurable_prodMk_left
  rw [← lintegral_const_mul _ mSection]
  apply lintegral_congr fun z ↦ ?_
  have hPos : 0 ≤ brownianTodaHTransition H h T x y := by
    unfold brownianTodaHTransition
    exact mul_nonneg (div_nonneg (oyTodaWhittakerGroundState_pos _).le
      (oyTodaWhittakerGroundState_pos _).le)
      (brownianTodaTransitionDensity_pos hT H (fun q ↦ (exp_pos q).le) _ _).le
  rw [hA,← mul_assoc,← ENNReal.ofReal_mul hPos]
  change ENNReal.ofReal (brownianTodaHTransition H h T x y * d (y,z))*f (G (y,z)) = _
  rw [show brownianTodaHTransition H h T x y * d (y,z) = _ from hGrid_eq_joint n hT τ x y z]

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleProfiles
public import HalfSpaceKPZ.Polymer.BarraquandWangFiniteSpectral

/-! # Integration of the rectangular gRSK density along its full-width strip -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ENNReal

set_option linter.style.haveILetI false

set_option maxHeartbeats 500000

namespace HalfSpaceKPZ.Polymer

abbrev BWStrip (n h : ℕ) := (Fin (h+1) × Fin (n+1)) → ℝ

@[expose] def bwStripDiagonal {n h : ℕ} (z : BWStrip n h) (e : Fin (h+1)) :
    GRSKAnchorDiag (n+1) := fun j ↦ z (e,j)

@[expose] def bwStripWeight {n h : ℕ} (p : ℝ) (z : BWStrip n h) : ℂ :=
  ∏ e : Fin h, bwStripLink p (bwStripDiagonal z e.castSucc) (bwStripDiagonal z e.succ)

private def bwRectangleStripIndexEquiv (n h : ℕ) :
    (Fin (h+n+1) × Fin (n+1)) ≃
      (Fin (h+1) × Fin (n+1)) ⊕ (GRSKStrictLowerIndex (n+1) ⊕ GRSKStrictLowerIndex (n+1)) :=
  (bwRectangleCellEquiv n h).trans
    { toFun := fun
        | .inl q => .inr (.inl q)
        | .inr (.inl z) => .inl z
        | .inr (.inr q) => .inr (.inr q)
      invFun := fun
        | .inl z => .inr (.inl z)
        | .inr (.inl q) => .inl q
        | .inr (.inr q) => .inr (.inr q)
      left_inv := by rintro (q | (z | q)) <;> rfl
      right_inv := by rintro (z | (q | q)) <;> rfl }

private def bwRectangleStripCoordinates (n h : ℕ) :
    ((Fin (h+n+1) × Fin (n+1)) → ℝ) ≃ᵐ
      BWStrip n h × (GRSKAnchorOff (n+1) × GRSKAnchorOff (n+1)) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwRectangleStripIndexEquiv n h)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))))

private theorem measurePreserving_bwRectangleStripCoordinates (n h : ℕ) :
    MeasurePreserving (bwRectangleStripCoordinates n h) volume (volume.prod (volume.prod volume)) :=
  (((MeasurePreserving.id _).prod
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : GRSKStrictLowerIndex (n+1) ⊕
      GRSKStrictLowerIndex (n+1) ↦ ℝ))).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : (Fin (h+1) × Fin (n+1)) ⊕
        (GRSKStrictLowerIndex (n+1) ⊕ GRSKStrictLowerIndex (n+1)) ↦ ℝ))).comp
    (volume_measurePreserving_piCongrLeft _ (bwRectangleStripIndexEquiv n h))

private theorem bwRectangleStripCoordinates_diag {n h : ℕ}
    (x : (Fin (h+n+1) × Fin (n+1)) → ℝ) (e : Fin (h+1)) (j : Fin (n+1)) :
    (bwRectangleStripCoordinates n h x).1 (e,j) = x (bwRectangleStripCell e j) := by
  let E := bwRectangleStripIndexEquiv n h
  let b : (Fin (h+1) × Fin (n+1)) ⊕
    (GRSKStrictLowerIndex (n+1) ⊕ GRSKStrictLowerIndex (n+1)) := .inl (e,j)
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) E x b = _
  have he := MeasurableEquiv.piCongrLeft_apply_apply E (β := fun _ ↦ ℝ) x (E.symm b)
  rw [E.apply_symm_apply] at he
  exact he

private theorem bwRectangleStripCoordinates_left {n h : ℕ}
    (x : (Fin (h+n+1) × Fin (n+1)) → ℝ) (q : GRSKStrictLowerIndex (n+1)) :
    (bwRectangleStripCoordinates n h x).2.1 q = x (Fin.castLE (by omega) q.val.2,q.val.1) := by
  let E := bwRectangleStripIndexEquiv n h
  let b : (Fin (h+1) × Fin (n+1)) ⊕
    (GRSKStrictLowerIndex (n+1) ⊕ GRSKStrictLowerIndex (n+1)) := .inr (.inl q)
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) E x b = _
  have he := MeasurableEquiv.piCongrLeft_apply_apply E (β := fun _ ↦ ℝ) x (E.symm b)
  rw [E.apply_symm_apply] at he
  exact he

private theorem bwRectangleStripCoordinates_right {n h : ℕ}
    (x : (Fin (h+n+1) × Fin (n+1)) → ℝ) (q : GRSKStrictLowerIndex (n+1)) :
    (bwRectangleStripCoordinates n h x).2.2 q = x (⟨h+q.val.1.val,by have := q.val.1.isLt; omega⟩,q.val.2) := by
  let E := bwRectangleStripIndexEquiv n h
  let b : (Fin (h+1) × Fin (n+1)) ⊕
    (GRSKStrictLowerIndex (n+1) ⊕ GRSKStrictLowerIndex (n+1)) := .inr (.inr q)
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) E x b = _
  have he := MeasurableEquiv.piCongrLeft_apply_apply E (β := fun _ ↦ ℝ) x (E.symm b)
  rw [E.apply_symm_apply] at he
  exact he

private theorem bwRectangleStripCoordinates_pattern_left {n h : ℕ}
    (x : (Fin (h+n+1) × Fin (n+1)) → ℝ) (p : Fin (n+1) × Fin (n+1)) (hp : p.2 ≤ p.1) :
    grskExpandAnchorPattern (bwStripDiagonal (bwRectangleStripCoordinates n h x).1 0,
      (bwRectangleStripCoordinates n h x).2.1) p = bwRectangleLeftPattern (expArray x) p := by
  apply Subtype.ext
  rcases lt_or_eq_of_le hp with hp | hp
  · rw [grskExpandAnchorPattern_strict _ ⟨p,hp⟩]
    dsimp only
    rw [bwRectangleStripCoordinates_left]
    rfl
  · obtain ⟨i,j⟩ := p
    change j = i at hp
    subst j
    rw [grskExpandAnchorPattern_diag]
    dsimp only [bwStripDiagonal]
    rw [bwRectangleStripCoordinates_diag]
    exact congrArg (fun p ↦ exp (x p)) (Prod.ext (Fin.ext (zero_add _)) rfl)

private theorem bwRectangleStripCoordinates_pattern_right {n h : ℕ}
    (x : (Fin (h+n+1) × Fin (n+1)) → ℝ) (p : Fin (n+1) × Fin (n+1)) (hp : p.2 ≤ p.1) :
    grskExpandAnchorPattern (bwStripDiagonal (bwRectangleStripCoordinates n h x).1 (Fin.last h),
      (bwRectangleStripCoordinates n h x).2.2) p = bwRectangleRightPattern (expArray x) p := by
  apply Subtype.ext
  rcases lt_or_eq_of_le hp with hp | hp
  · rw [grskExpandAnchorPattern_strict _ ⟨p,hp⟩]
    dsimp only
    rw [bwRectangleStripCoordinates_right]
    rfl
  · obtain ⟨i,j⟩ := p
    change j = i at hp
    subst j
    rw [grskExpandAnchorPattern_diag]
    dsimp only [bwStripDiagonal]
    rw [bwRectangleStripCoordinates_diag]
    rfl

theorem measurable_bwStripDiagonal {n h : ℕ} (e : Fin (h+1)) :
    Measurable (fun z : BWStrip n h ↦ bwStripDiagonal z e) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (e,j)

theorem measurable_bwStripLink {n : ℕ} (p : ℝ) :
    Measurable (fun z : GRSKAnchorDiag (n+1) × GRSKAnchorDiag (n+1) ↦ bwStripLink p z.1 z.2) := by
  unfold bwStripLink whittakerBaxterKernel whittakerLogCoordinates
  apply Complex.continuous_exp.measurable.comp
  apply Measurable.sub
  · apply measurable_const.mul
    apply Complex.continuous_ofReal.measurable.comp
    fun_prop
  · apply Complex.continuous_ofReal.measurable.comp
    apply Finset.measurable_sum
    intro i _
    split_ifs <;> fun_prop

theorem measurable_bwStripWeight {n h : ℕ} (p : ℝ) :
    Measurable (bwStripWeight (n := n) (h := h) p) := by
  let F (e : Fin h) (z : BWStrip n h) :=
    bwStripLink p (bwStripDiagonal z e.castSucc) (bwStripDiagonal z e.succ)
  have hF (e : Fin h) : Measurable (F e) := by
    have hm : Measurable (fun z : BWStrip n h ↦
        (bwStripDiagonal z e.castSucc,bwStripDiagonal z e.succ)) :=
      (measurable_bwStripDiagonal (n := n) e.castSucc).prodMk (measurable_bwStripDiagonal e.succ)
    change Measurable ((fun xy : GRSKAnchorDiag (n+1) × GRSKAnchorDiag (n+1) ↦
      bwStripLink p xy.1 xy.2) ∘ (fun z : BWStrip n h ↦
        (bwStripDiagonal z e.castSucc,bwStripDiagonal z e.succ)))
    exact (measurable_bwStripLink (n := n) p).comp hm
  exact Finset.measurable_prod (f := F) univ (fun e _ ↦ hF e)

private theorem bwRectangleRowParameter_add (r : ℕ) (θ a : ℝ) (i : Fin (r+1)) :
    wallTailRectangleRowParameter r θ a i + θ = if i.val = 0 then a else 2*θ := by
  unfold wallTailRectangleRowParameter
  split_ifs <;> ring

private theorem bwRectangleGammaProduct {n h : ℕ} (θ α : ℝ) :
    (∏ p : Fin (h+n+1) × Fin (n+1),
      (Real.Gamma (wallTailRectangleRowParameter (h+n) θ (θ+α) p.1+θ))⁻¹ : ℝ) =
      ((Real.Gamma (θ+α))^(n+1)*(Real.Gamma (2*θ))^((h+n)*(n+1)))⁻¹ := by
  rw [Fintype.prod_prod_type,Fin.prod_univ_succ]
  simp only [bwRectangleRowParameter_add,Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,
    ite_false,prod_const,card_univ,Fintype.card_fin,← pow_mul,← mul_inv,inv_pow]
  rw [Nat.mul_comm (n+1) (h+n)]

private theorem bwRectangleDensity_mass {n h : ℕ} {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) :
    IsProbabilityMeasure
      (volume.withDensity (fun x : (Fin (h+n+1) × Fin (n+1)) → ℝ ↦
        grskRectangularSpectralDensity (wallTailRectangleRowParameter (h+n) θ (θ+α))
          (fun _ ↦ θ) (expArray x))) := by
  let a := wallTailRectangleRowParameter (h+n) θ (θ+α)
  have ha i : 0 < a i+θ := by
    unfold a
    rw [bwRectangleRowParameter_add]
    split_ifs <;> positivity
  let _ (p : Fin (h+n+1) × Fin (n+1)) : IsProbabilityMeasure (inverseGammaMeasure (a p.1+θ)) :=
    isProbabilityMeasure_inverseGammaMeasure (ha p.1)
  rw [← map_geometricRSK_rectangular_spectral_logGamma_density a (fun _ ↦ θ) (fun i _ ↦ ha i)]
  infer_instance

/-- The actual rectangular gRSK output density integrated to its two
Whittaker boundary profiles and the full-width strip. -/
theorem integral_bwRectangleDensity_eq_strip {n h : ℕ} {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ((∫ x : (Fin (h+n+1) × Fin (n+1)) → ℝ, exp (-(u*exp (x (Fin.last (h+n),Fin.last n)))) ∂
        (volume.withDensity (fun x ↦ grskRectangularSpectralDensity
          (wallTailRectangleRowParameter (h+n) θ (θ+α)) (fun _ ↦ θ) (expArray x)))):ℂ) =
      bwGammaNormalization (h+n) n θ α *
        ∫ z : BWStrip n h, bwRectangleLeftProfile θ α ρ (bwStripDiagonal z 0) *
          bwStripWeight (ρ+2*θ) z * bwRectangleRightProfile ρ u (bwStripDiagonal z (Fin.last h)) := by
  let X := (Fin (h+n+1) × Fin (n+1)) → ℝ
  let Q := GRSKAnchorOff (n+1)
  let D (x : X) := grskRectangularSpectralDensity (wallTailRectangleRowParameter (h+n) θ (θ+α))
    (fun _ ↦ θ) (expArray x)
  let H (x : X) := exp (-(u*exp (x (Fin.last (h+n),Fin.last n))))
  let C := ((Real.Gamma (θ+α))^(n+1)*(Real.Gamma (2*θ))^((h+n)*(n+1)))⁻¹
  let L (x : X) := grskRectangularSpectralLogWeight (wallTailRectangleRowParameter (h+n) θ (θ+α))
    (fun _ ↦ θ) (expArray x)
  let f (x : X) := Complex.exp ((L x-u*exp (x (Fin.last (h+n),Fin.last n)):ℝ):ℂ)
  let V (z : BWStrip n h) := Complex.exp ((-1/exp (z (0,0)):ℝ):ℂ) *
    bwStripWeight (ρ+2*θ) z * Complex.exp ((-u*exp (z (Fin.last h,Fin.last n)):ℝ):ℂ)
  let A := grskComplexSpectralAnchorWeight (bwRectangleNorthShape θ α ρ : Fin (n+1) → ℂ)
  let B := grskComplexSpectralAnchorWeight (fun _ : Fin (n+1) ↦ -(ρ:ℂ))
  let G (z : BWStrip n h × (Q × Q)) := V z.1 *
    (A (bwStripDiagonal z.1 0,z.2.1)*B (bwStripDiagonal z.1 (Fin.last h),z.2.2))
  let E := bwRectangleStripCoordinates n h
  letI := bwRectangleDensity_mass (n := n) (h := h) hθ hα
  have hC : 0 < C := by
    unfold C
    exact inv_pos.mpr (mul_pos (pow_pos (Real.Gamma_pos_of_pos hα) _)
      (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _))
  have mD : Measurable D := measurable_grskRectangularSpectralDensity_expArray _ _
  have mH : Measurable H := ((measurable_pi_apply _).exp.const_mul u).neg.exp
  have hH : Integrable H (volume.withDensity D) :=
    (integrable_const (1:ℝ)).mono' mH.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      unfold H
      rw [Real.norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hu (exp_nonneg _)))
  have hD (x : X) : D x = ENNReal.ofReal (C*exp (L x)) := by
    unfold D C L grskRectangularSpectralDensity
    rw [bwRectangleGammaProduct]
  have hDtop : ∀ᵐ x ∂(volume : Measure X), D x < ∞ :=
    ae_of_all _ fun x ↦ hD x ▸ ENNReal.ofReal_lt_top
  have hDH (x : X) : (((D x).toReal • H x : ℝ):ℂ) = (C:ℂ)*f x := by
    rw [hD,ENNReal.toReal_ofReal (mul_nonneg hC.le (exp_nonneg _)),smul_eq_mul,
      mul_assoc,← exp_add,← sub_eq_add_neg,Complex.ofReal_mul,Complex.ofReal_exp]
  have hf : Integrable f := by
    have hi := (integrable_withDensity_iff_integrable_smul' mD hDtop).mp hH
    have hiC := Complex.ofRealCLM.integrable_comp hi
    change Integrable (fun x ↦ (((D x).toReal • H x : ℝ):ℂ)) at hiC
    simp_rw [hDH] at hiC
    have he := hiC.const_mul (C:ℂ)⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne'),one_mul] using he
  have mV : Measurable V := by
    unfold V
    exact ((Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
      (by fun_prop))).mul (measurable_bwStripWeight _)).mul
      (Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp (by fun_prop)))
  have mG : Measurable G := (mV.comp measurable_fst).mul
    (((measurable_grskComplexSpectralAnchorWeight _).comp
      (((measurable_bwStripDiagonal _).comp measurable_fst).prodMk measurable_snd.fst)).mul
      ((measurable_grskComplexSpectralAnchorWeight _).comp
        (((measurable_bwStripDiagonal _).comp measurable_fst).prodMk measurable_snd.snd)))
  have hE : G ∘ E = f := by
    funext x
    have hd (e : Fin (h+1)) : bwStripDiagonal (E x).1 e = bwRectangleStripLog (expArray x) e := by
      funext j
      rw [bwStripDiagonal,bwRectangleStripCoordinates_diag]
      exact (log_exp _).symm
    have hL := grskComplexSpectralPatternExponent_congr (bwRectangleNorthShape θ α ρ)
      (bwRectangleStripCoordinates_pattern_left x)
    have hR := grskComplexSpectralPatternExponent_congr (fun _ ↦ -(ρ:ℂ))
      (bwRectangleStripCoordinates_pattern_right x)
    change G (E x) = f x
    unfold G V A B bwStripWeight grskComplexSpectralAnchorWeight
    rw [hL,hR,bwRectangleStripCoordinates_diag,bwRectangleStripCoordinates_diag]
    simp_rw [hd]
    rw [show bwRectangleStripCell (0 : Fin (h+1)) (0 : Fin (n+1)) = (0,0) from rfl,
      show bwRectangleStripCell (Fin.last h) (Fin.last n) = (Fin.last (h+n),Fin.last n) from rfl]
    unfold f L
    have he := bwRectangle_laplaceWeight_factorization (expArray x) θ α ρ u
    dsimp only [expArray] at he
    rw [he]
    ring
  have hMeasure := measurePreserving_bwRectangleStripCoordinates n h
  have hG : Integrable G (volume.prod (volume.prod volume)) := by
    rwa [← hMeasure.map_eq,integrable_map_measure mG.aestronglyMeasurable E.measurable.aemeasurable,hE]
  have hFiber (z : BWStrip n h) : (∫ q : Q × Q, G (z,q) ∂(volume.prod volume)) =
      bwRectangleLeftProfile θ α ρ (bwStripDiagonal z 0) *
        bwStripWeight (ρ+2*θ) z * bwRectangleRightProfile ρ u (bwStripDiagonal z (Fin.last h)) := by
    change (∫ q : Q × Q, V z * (A (bwStripDiagonal z 0,q.1)* B (bwStripDiagonal z (Fin.last h),q.2)) ∂
      (volume.prod volume)) = _
    have he := integral_prod_mul (μ := (volume : Measure Q)) (ν := (volume : Measure Q))
      (fun q ↦ A (bwStripDiagonal z 0,q)) (fun q ↦ B (bwStripDiagonal z (Fin.last h),q))
    rw [integral_const_mul,he]
    unfold V A B bwRectangleLeftProfile bwRectangleRightProfile grskWhittakerNorthProfile
      grskWhittakerSouthProfile grskComplexWhittakerIntegral bwStripDiagonal
    rw [Complex.ofReal_exp,Complex.ofReal_exp]
    ring
  have hFubini : (∫ x, f x) =
      ∫ z : BWStrip n h, bwRectangleLeftProfile θ α ρ (bwStripDiagonal z 0) *
        bwStripWeight (ρ+2*θ) z * bwRectangleRightProfile ρ u (bwStripDiagonal z (Fin.last h)) := by
    rw [← hE]
    change (∫ x, G (bwRectangleStripCoordinates n h x)) = _
    rw [hMeasure.integral_comp' G,integral_prod G hG]
    simp_rw [hFiber]
  change ((∫ x, H x ∂(volume.withDensity D)):ℂ) = _
  rw [integral_withDensity_eq_integral_toReal_smul mD hDtop (fun x : X ↦ (H x:ℂ))]
  have hDC (x : X) : (D x).toReal • (H x:ℂ) = (C:ℂ)*f x := by
    simpa only [Complex.real_smul,smul_eq_mul,Complex.ofReal_mul] using hDH x
  simp_rw [hDC]
  rw [integral_const_mul,hFubini]
  congr 1
  unfold C bwGammaNormalization
  push_cast
  have ha := Complex.Gamma_ofReal (θ+α)
  have hb := Complex.Gamma_ofReal (2*θ)
  push_cast at ha hb
  rw [ha,hb]

/-- The finite rectangular polymer Laplace transform with its exact
inverse-gamma normalization, after integrating the triangular boundaries. -/
theorem wallTailRectangleLaplace_eq_strip {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let n := (T-m).toNat
    let h := (2*m).toNat
    ((∫ w, exp (-(u*wallTailRectangleObservable T m w))
      ∂wallTailRectangleLaw T m θ (θ+α)):ℂ) =
      bwGammaNormalization (T+m).toNat n θ α *
        ∫ z : BWStrip n h, bwRectangleLeftProfile θ α ρ (bwStripDiagonal z 0) *
          bwStripWeight (ρ+2*θ) z * bwRectangleRightProfile ρ u (bwStripDiagonal z (Fin.last h)) := by
  dsimp only
  have hr : (T+m).toNat = (2*m).toNat+(T-m).toNat := by omega
  rw [integral_complex_ofReal,wallTailRectangleLaplace_eq_grsk_integral (sub_nonneg.mpr hT) (by omega) hθ hα u]
  generalize hrect : (T+m).toNat = r at hr ⊢
  clear hrect
  subst r
  simpa only [integral_complex_ofReal] using
    (integral_bwRectangleDensity_eq_strip (n := (T-m).toNat) (h := (2*m).toNat) hθ hα ρ hu)

end HalfSpaceKPZ.Polymer

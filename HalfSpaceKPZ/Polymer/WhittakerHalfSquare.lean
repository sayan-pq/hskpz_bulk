module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorLaw

/-! # Symmetric gRSK with inhomogeneous half-space parameters -/

public section

open MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Shapes on the independent half of the symmetric log-gamma square. -/
@[expose] def grskSymmetricSpectralShape {n : ℕ} (α : Fin n → ℝ) (b : ℝ) (p : GRSKLowerIndex n) : ℝ :=
  if p.val.1 = p.val.2 then α p.val.1 + b else α p.val.1 + α p.val.2

private theorem sum_grskSymmetricSpectralShape_mul {n : ℕ} (α : Fin n → ℝ) (b : ℝ) (f : Fin n × Fin n → ℝ)
    (hf : ∀ p, f p.swap = f p) :
    (∑ p : GRSKLowerIndex n, grskSymmetricSpectralShape α b p * f p.val) =
      (∑ p : Fin n × Fin n, α p.2*f p) + b*∑ i, f (i,i) := by
  let g (p : Fin n × Fin n) := (α p.1+α p.2)/2*f p
  have hg (p : Fin n × Fin n) : g p.swap = g p := by
    unfold g
    rw [hf]
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  have hp (p : GRSKLowerIndex n) : grskSymmetricSpectralShape α b p * f p.val =
      (if p.val.1 = p.val.2 then g p.val else 2*g p.val)+b*(if p.val.1 = p.val.2 then f p.val else 0) := by
    unfold grskSymmetricSpectralShape g
    split_ifs with h
    · rw [h]
      ring
    · ring
  simp_rw [hp,Finset.sum_add_distrib,← Finset.mul_sum,sum_symmetric_lower g hg,sum_lower_diagonal]
  congr 1
  have hSwap : (∑ p : Fin n × Fin n, α p.1*f p) = ∑ p : Fin n × Fin n, α p.2*f p := by
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro p
    change α p.1*f p = α p.1*f p.swap
    rw [hf]
  have hSplit (p : Fin n × Fin n) : g p = (α p.1*f p+α p.2*f p)/2 := by unfold g; ring
  simp_rw [hSplit]
  rw [← Finset.sum_div,Finset.sum_add_distrib,hSwap]
  ring

/-- The triangular Whittaker density with independent spectral parameters
and the symmetric alternating diagonal character. -/
@[expose] noncomputable def grskSymmetricSpectralOutputDensity {n : ℕ} (α : Fin (n+1) → ℝ) (b : ℝ)
    (T : GRSKRectangle (n+1) (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ p : GRSKLowerIndex (n+1),
      grskSymmetricScale p ^ grskSymmetricSpectralShape α b p / Real.Gamma (grskSymmetricSpectralShape α b p)) *
    Real.exp (-1 / (2 * (T (0,0)).val) + grskSpectralPatternLogDensity α T -
      b * (grskAlternatingLog T (Fin.last n) - 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))

private theorem measurable_grskSymmetricSpectralOutputDensity_expArray {n : ℕ} (α : Fin (n+1) → ℝ) (b : ℝ) :
    Measurable (fun x : GRSKLowerIndex (n+1) → ℝ ↦
      grskSymmetricSpectralOutputDensity α b (grskReflectLower (expArray x))) := by
  let F (x : (Fin (n+1) × Fin (n+1)) → ℝ) := grskSymmetricSpectralOutputDensity α b (expArray x)
  have hF : Measurable F := by
    unfold F grskSymmetricSpectralOutputDensity
    have hPattern := measurable_grskSpectralPatternLogDensity_expArray α
    have hDiag := measurable_grskAlternatingLog_expArray (n+1) (Fin.last n)
    have hNW : Measurable (fun x : (Fin (n+1) × Fin (n+1)) → ℝ ↦ -1 / (2 * (expArray x (0,0)).val)) := by
      simp only [expArray]
      fun_prop
    have hα := (measurable_const (a := b)).mul
      (hDiag.sub (measurable_const (a := 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))
    exact (measurable_const.mul ((hNW.add hPattern).sub hα).exp).ennreal_ofReal
  let g (x : GRSKLowerIndex (n+1) → ℝ) (p : Fin (n+1) × Fin (n+1)) := x (grskLowerRepresentative p)
  have hg : Measurable g := Measurable.of_eval fun p ↦ measurable_pi_apply (grskLowerRepresentative p)
  change Measurable (F ∘ g)
  exact hF.comp hg

private theorem symmetric_spectral_input_density_eq {n : ℕ} (α : Fin (n+1) → ℝ) (b : ℝ)
    (h : ∀ p, 0 < grskSymmetricSpectralShape α b p)
    (w : {w : GRSKRectangle (n+1) (n+1) // grskTranspose w = w}) :
    (∏ p, logInverseGammaDensity (grskSymmetricSpectralShape α b p) (grskSymmetricScale p)
        (logArray (grskRestrictLower w.val) p)) =
      grskSymmetricSpectralOutputDensity α b (geometricRSKSymmetric (n+1) w).val := by
  let T := (geometricRSKSymmetric (n+1) w).val
  let L (p : Fin (n+1) × Fin (n+1)) : ℝ := Real.log (w.val p).val
  let V (p : Fin (n+1) × Fin (n+1)) : ℝ := (w.val p).val⁻¹
  have hco p : w.val p.swap = w.val p := congrFun w.property p
  have hL p : L p.swap = L p := congrArg (fun a : PositiveWeight ↦ Real.log a.val) (hco p)
  have hV p : V p.swap = V p := congrArg (fun a : PositiveWeight ↦ a.val⁻¹) (hco p)
  have hlog (p : GRSKLowerIndex (n+1)) : logArray (grskRestrictLower w.val) p = L p.val := rfl
  have hinv (p : GRSKLowerIndex (n+1)) : Real.exp (-L p.val) = V p.val := by
    simp only [L,V,Real.exp_neg,Real.exp_log (w.val p.val).property]
  rw [logInverseGammaDensity_prod _ _ _ h grskSymmetricScale_pos]
  unfold grskSymmetricSpectralOutputDensity
  congr 2
  congr 1
  simp_rw [hlog,hinv,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    sum_grskSymmetricSpectralShape_mul α b L hL,sum_grskSymmetricScale_mul V hV]
  have hType : (∑ j, α j * Real.log (grskColumnType T j)) = ∑ p : Fin (n+1) × Fin (n+1), α p.2*L p :=
    grskSpectralPatternLogType_input α w.val
  have hDiag := geometricRSKSymmetric_alternating_log w
  change grskAlternatingLog T (Fin.last n) = (∑ i, L (i,i)) + _ at hDiag
  have hE := grskReciprocalEnergy_split T
  rw [(geometricRSKSymmetric (n+1) w).property] at hE
  have hInput : grskReciprocalEnergy T = ∑ p, V p := by
    change grskReciprocalEnergy (geometricRSKRectangle (n+1) (n+1) w.val) = _
    rw [grskReciprocalEnergy_geometricRSKRectangle]
    simp only [V,one_div]
  change -((∑ p : Fin (n+1) × Fin (n+1), α p.2*L p) + b*∑ i, L (i,i)) - (∑ p, V p)/2 =
    -1/(2*(T (0,0)).val) + grskSpectralPatternLogDensity α T -
      b*(grskAlternatingLog T (Fin.last n)-2*(((n+1)/2:ℕ):ℝ)*Real.log 2)
  unfold grskSpectralPatternLogDensity
  rw [hDiag,hType,← hInput,hE]
  ring

/-- The symmetric square pushforward with arbitrary real parameters and the
exact half-scale on diagonal sites. -/
theorem map_geometricRSK_symmetric_spectral_logGamma_density {n : ℕ}
    (α : Fin (n+1) → ℝ) (b : ℝ) (h : ∀ p, 0 < grskSymmetricSpectralShape α b p) :
    ((Measure.pi (fun p : GRSKLowerIndex (n+1) ↦ inverseGammaMeasure (grskSymmetricSpectralShape α b p))).map
        (fun x p ↦ Real.log (grskSymmetricScale p*x p))).map (grskSymmetricLogged (n+1)) =
      volume.withDensity (fun x ↦ grskSymmetricSpectralOutputDensity α b (grskReflectLower (expArray x))) := by
  rw [map_log_scale_inverseGammaPi _ _ h grskSymmetricScale_pos]
  let g := grskSymmetricLogged (n+1)
  let f := fun x : GRSKLowerIndex (n+1) → ℝ ↦ grskSymmetricSpectralOutputDensity α b (grskReflectLower (expArray x))
  have he : (fun y : GRSKLowerIndex (n+1) → ℝ ↦
      ∏ p, logInverseGammaDensity (grskSymmetricSpectralShape α b p) (grskSymmetricScale p) (y p)) = f ∘ g := by
    funext y
    let w : {w : GRSKRectangle (n+1) (n+1) // grskTranspose w = w} :=
      ⟨grskReflectLower (expArray y), grskTranspose_reflectLower _⟩
    let T := geometricRSKSymmetric (n+1) w
    change _ = grskSymmetricSpectralOutputDensity α b (grskReflectLower (expArray (logArray (grskRestrictLower T.val))))
    rw [expArray_logArray,grskReflectLower_restrict_of_symmetric T.property]
    have h' := symmetric_spectral_input_density_eq α b h w
    change (∏ p, logInverseGammaDensity (grskSymmetricSpectralShape α b p) (grskSymmetricScale p)
      (logArray (grskRestrictLower (grskReflectLower (expArray y))) p)) = _ at h'
    rw [grskRestrictLower_reflect] at h'
    simpa only [logArray,expArray,Real.log_exp] using h'
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_log_geometricRSKSymmetric (n+1))
    f (measurable_grskSymmetricSpectralOutputDensity_expArray α b)

/-- The factor of the inhomogeneous symmetric law depending only on the
shared output diagonal. -/
@[expose] noncomputable def grskSymmetricSpectralAnchorFactor {n : ℕ} (α : Fin (n+1) → ℝ) (b : ℝ)
    (d : GRSKAnchorDiag (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ p : GRSKLowerIndex (n+1),
      grskSymmetricScale p ^ grskSymmetricSpectralShape α b p / Real.Gamma (grskSymmetricSpectralShape α b p)) *
    Real.exp (-1 / (2 * Real.exp (d 0)) -
      b * (grskAlternatingLog (grskAnchorDiagArray d) (Fin.last n) - 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))

private theorem measurable_grskSymmetricSpectralAnchorFactor {n : ℕ} (α : Fin (n+1) → ℝ) (b : ℝ) :
    Measurable (grskSymmetricSpectralAnchorFactor α b) := by
  let e (d : GRSKAnchorDiag (n+1)) (p : Fin (n+1) × Fin (n+1)) := d p.1
  have he : Measurable e := Measurable.of_eval fun p ↦ measurable_pi_apply p.1
  have hD : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ grskAlternatingLog
      (grskAnchorDiagArray d) (Fin.last n)) :=
    (measurable_grskAlternatingLog_expArray (n+1) (Fin.last n)).comp he
  unfold grskSymmetricSpectralAnchorFactor
  have hZ : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ -1 / (2 * Real.exp (d 0))) := by fun_prop
  have hα := (measurable_const (a := b)).mul
    (hD.sub (measurable_const (a := 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2)))
  exact (measurable_const.mul (hZ.sub hα).exp).ennreal_ofReal

private theorem grskSymmetricSpectralOutputDensity_coordinates {n : ℕ} (α : Fin (n+1) → ℝ) (b : ℝ)
    (h : ∀ p, 0 < grskSymmetricSpectralShape α b p) (x : GRSKLowerIndex (n+1) → ℝ) :
    let z := grskSymmetricAnchorCoordinates (n+1) x
    grskSymmetricSpectralOutputDensity α b (grskReflectLower (expArray x)) =
      grskSymmetricSpectralAnchorFactor α b z.1*grskSpectralAnchorPatternFactor α z := by
  intro z
  let T := grskExpandAnchorPattern z
  have hT : T = grskReflectLower (expArray x) := grskExpandAnchorPattern_of_symmetric x
  have hDiag (i : Fin (n+1)) : T (i,i) = grskAnchorDiagArray z.1 (i,i) := by
    apply Subtype.ext
    exact grskExpandAnchorPattern_diag z i
  have hA := grskAlternatingLog_congr hDiag (Fin.last n)
  have h₀ : (T (0,0)).val = Real.exp (z.1 0) := grskExpandAnchorPattern_diag z 0
  let C := ∏ p : GRSKLowerIndex (n+1),
    grskSymmetricScale p ^ grskSymmetricSpectralShape α b p / Real.Gamma (grskSymmetricSpectralShape α b p)
  have hc : 0 ≤ C := Finset.prod_nonneg fun p _ ↦ (div_pos
    (Real.rpow_pos_of_pos (grskSymmetricScale_pos p) _) (Real.Gamma_pos_of_pos (h p))).le
  rw [← hT]
  unfold grskSymmetricSpectralOutputDensity grskSymmetricSpectralAnchorFactor grskSpectralAnchorPatternFactor
  change ENNReal.ofReal (C * Real.exp (-1 / (2 * (T (0,0)).val) + grskSpectralPatternLogDensity α T -
      b * (grskAlternatingLog T (Fin.last n) - 2 * (((n+1)/2 : ℕ) : ℝ) * Real.log 2))) = _
  rw [h₀,hA,← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le)]
  congr 1
  rw [mul_assoc C,← Real.exp_add]
  congr 2
  ring

/-- The exact diagonal Whittaker law of the inhomogeneous symmetric square. -/
theorem grskSymmetricSpectralDiagonalLaw_density {n : ℕ} (α : Fin (n+1) → ℝ) (b : ℝ)
    (h : ∀ p, 0 < grskSymmetricSpectralShape α b p) :
    (((logGammaArrayLaw (grskSymmetricSpectralShape α b) grskSymmetricScale).map
      (grskSymmetricLogged (n+1))).map (grskSymmetricAnchorCoordinates (n+1))).fst =
      volume.withDensity (fun d ↦ grskSymmetricSpectralAnchorFactor α b d*grskWhittakerIntegral α d) := by
  unfold logGammaArrayLaw
  rw [map_geometricRSK_symmetric_spectral_logGamma_density α b h]
  let F (z : GRSKAnchorPattern (n+1)) := grskSymmetricSpectralAnchorFactor α b z.1*grskSpectralAnchorPatternFactor α z
  have hD := measurable_grskSymmetricSpectralAnchorFactor α b
  have hP := measurable_grskSpectralAnchorPatternFactor α
  have hF : Measurable F := (hD.comp measurable_fst).mul hP
  have he : (fun x ↦ grskSymmetricSpectralOutputDensity α b (grskReflectLower (expArray x))) =
      F ∘ grskSymmetricAnchorCoordinates (n+1) := funext (grskSymmetricSpectralOutputDensity_coordinates α b h)
  rw [he,map_withDensity_of_comp (measurePreserving_grskSymmetricAnchorCoordinates (n+1)) F hF]
  exact fst_withDensity_anchorFiber volume volume (grskSpectralAnchorPatternFactor α) hP _ hD

/-- The inhomogeneous diagonal Whittaker density has total mass one. -/
theorem lintegral_grskSymmetricSpectralAnchorFactor_mul_grskWhittaker {n : ℕ}
    (α : Fin (n+1) → ℝ) (b : ℝ) (h : ∀ p, 0 < grskSymmetricSpectralShape α b p) :
    (∫⁻ d, grskSymmetricSpectralAnchorFactor α b d*grskWhittakerIntegral α d) = 1 := by
  let _ := logGammaArrayLaw_isProbability _ grskSymmetricScale h
  have hmass := congrArg (fun μ : Measure (GRSKAnchorDiag (n+1)) ↦ μ Set.univ)
    (grskSymmetricSpectralDiagonalLaw_density α b h)
  have hnorm := withDensity_apply (μ := (volume : Measure (GRSKAnchorDiag (n+1))))
    (fun d ↦ grskSymmetricSpectralAnchorFactor α b d*grskWhittakerIntegral α d) MeasurableSet.univ
  rw [Measure.restrict_univ] at hnorm
  exact hnorm.symm.trans (hmass.symm.trans measure_univ)

end HalfSpaceKPZ.Polymer

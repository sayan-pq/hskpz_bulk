module

public import HalfSpaceKPZ.Polymer.WhittakerGiventalIntegrability
public import HalfSpaceKPZ.Polymer.ComplexLaplaceSelection
public import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-! # Absolute and complex Whittaker transforms on capped slices -/

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Points on the physical slice where the terminal log coordinate equals `s`. -/
abbrev whittakerCappedDiag {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : GRSKAnchorDiag (n+1) :=
  Fin.snoc (α := fun _ ↦ ℝ) x s

theorem measurable_whittakerCappedDiag {n : ℕ} (s : ℝ) :
    Measurable (@whittakerCappedDiag n s) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last => simp only [whittakerCappedDiag,Fin.snoc_last]; exact measurable_const
  | cast i => simp only [whittakerCappedDiag,Fin.snoc_castSucc]; exact measurable_pi_apply i

/-- Product exponential weight in log coordinates. -/
@[expose] noncomputable def whittakerLogAbsEnvelope {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∏ i, exp (-|x i|)

theorem continuous_whittakerLogAbsEnvelope {ι : Type*} [Fintype ι] :
    Continuous (@whittakerLogAbsEnvelope ι _) := by
  unfold whittakerLogAbsEnvelope
  exact continuous_finsetProd _ fun i _ ↦ Real.continuous_exp.comp ((continuous_apply i).abs.neg)

theorem whittakerLogAbsEnvelope_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ whittakerLogAbsEnvelope x := prod_nonneg fun _ _ ↦ exp_nonneg _

theorem integrable_prod_exp_neg_mul_abs {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ι → ℝ ↦ ∏ i, exp (-a*|x i|)) := by
  rw [volume_pi]
  apply Integrable.fintype_prod (f := fun (_ : ι) (x : ℝ) ↦ exp (-a * |x|))
  intro i
  simpa only [pow_zero,one_mul] using integrable_one_add_abs_pow_mul_exp_neg_abs 0 ha

theorem integrable_whittakerLogAbsEnvelope {ι : Type*} [Fintype ι] :
    Integrable (@whittakerLogAbsEnvelope ι _) := by
  unfold whittakerLogAbsEnvelope
  simpa only [neg_mul,one_mul] using (integrable_prod_exp_neg_mul_abs (ι := ι) zero_lt_one)

theorem memLp_whittakerLogAbsEnvelope {ι : Type*} [Fintype ι] :
    MemLp (@whittakerLogAbsEnvelope ι _) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    continuous_whittakerLogAbsEnvelope.aestronglyMeasurable).mpr
  convert integrable_prod_exp_neg_mul_abs (ι := ι) (a := 2) (by norm_num) using 1
  funext x
  rw [Real.norm_eq_abs,abs_of_nonneg (whittakerLogAbsEnvelope_nonneg x)]
  unfold whittakerLogAbsEnvelope
  rw [← Finset.prod_pow]
  exact prod_congr rfl fun i _ ↦ by rw [← exp_natCast_mul]; congr 1; push_cast; ring

/-- The joint physical and triangular integrand of a Whittaker slice. -/
@[expose] noncomputable def whittakerCappedPattern {n : ℕ} (s : ℝ) (H : (Fin n → ℝ) → ℂ)
    (β : Fin (n+1) → ℂ) (z : (Fin n → ℝ) × GRSKAnchorOff (n+1)) : ℂ :=
  H z.1 * grskComplexSpectralAnchorWeight β (whittakerCappedDiag s z.1,z.2)

private theorem measurable_whittakerCappedPattern {n : ℕ} {s : ℝ} {H : (Fin n → ℝ) → ℂ}
    (mH : Measurable H) (β : Fin (n+1) → ℂ) : Measurable (whittakerCappedPattern s H β) :=
  (mH.comp measurable_fst).mul ((measurable_grskComplexSpectralAnchorWeight β).comp
    (((measurable_whittakerCappedDiag s).comp measurable_fst).prodMk measurable_snd))

/-- A common integrable majorant for joint capped-slice transforms whose
complex arguments have bounded real parts. -/
theorem exists_integrable_whittakerCappedPattern_bound {n : ℕ}
    {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A) {H : (Fin n → ℝ) → ℂ} (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ bound : ((Fin n → ℝ) × GRSKAnchorOff (n+1)) → ℝ,
      Integrable bound (volume.prod volume) ∧ ∀ β : Fin (n+1) → ℂ,
      2*((n:ℝ)+1)*(∑ i, |(β i).re|) ≤ D →
      ∀ z, ‖whittakerCappedPattern s H β z‖ ≤ bound z := by
  obtain ⟨C,hC,hBound⟩ := exists_whittakerGiventalPattern_bound_of_cap (n := n) hA hD
  let bound (z : (Fin n → ℝ) × GRSKAnchorOff (n+1)) :=
    (‖H z.1‖*whittakerLogAbsEnvelope z.1) * whittakerLogAbsEnvelope z.2 * C
  refine ⟨bound,((hH.norm.integrable_mul memLp_whittakerLogAbsEnvelope).mul_prod
    integrable_whittakerLogAbsEnvelope).mul_const C, ?_⟩
  intro β hβ z
  by_cases h : H z.1 = 0
  · simp [whittakerCappedPattern,bound,h]
  have hbd := hBound β hβ _ z.2 (hCap _ h) (by simpa using hs)
  have hEnv : whittakerLogAbsEnvelope (whittakerCappedDiag s z.1) ≤ whittakerLogAbsEnvelope z.1 := by
    unfold whittakerLogAbsEnvelope
    rw [Fin.prod_univ_castSucc]
    simp only [whittakerCappedDiag,Fin.snoc_castSucc,Fin.snoc_last]
    exact mul_le_of_le_one_right (whittakerLogAbsEnvelope_nonneg z.1)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  rw [whittakerCappedPattern,norm_mul]
  refine (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)).trans ?_
  change ‖H z.1‖*(C*whittakerLogAbsEnvelope (whittakerCappedDiag s z.1)*
    whittakerLogAbsEnvelope z.2) ≤ bound z
  unfold bound
  calc
    _ ≤ ‖H z.1‖*(C*whittakerLogAbsEnvelope z.1*whittakerLogAbsEnvelope z.2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEnv hC.le)
          (whittakerLogAbsEnvelope_nonneg z.2)) (norm_nonneg _)
    _ = _ := by ring

theorem integral_whittakerCappedPattern_eq {n : ℕ} {s : ℝ} {H : (Fin n → ℝ) → ℂ}
    {β : Fin (n+1) → ℂ}
    (hI : Integrable (whittakerCappedPattern s H β) (volume.prod volume)) :
    (∫ z, whittakerCappedPattern s H β z ∂(volume.prod volume)) =
      ∫ x, H x * grskComplexWhittakerIntegral β (whittakerCappedDiag s x) := by
  rw [integral_prod _ hI]
  unfold whittakerCappedPattern grskComplexWhittakerIntegral
  simp only [integral_const_mul]

/-- Absolute integrability on a capped slice holds for any fixed spectrum. -/
theorem integrable_whittakerCappedPattern {n : ℕ}
    {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A) {H : (Fin n → ℝ) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i)
    (β : Fin (n+1) → ℂ) : Integrable (whittakerCappedPattern s H β) (volume.prod volume) := by
  let D := 2*((n:ℝ)+1)*(∑ i, |(β i).re|)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨B,hB,hBD⟩ := exists_integrable_whittakerCappedPattern_bound hA hs hH hCap hD
  exact hB.mono' (measurable_whittakerCappedPattern mH β).aestronglyMeasurable
    (ae_of_all _ (hBD β le_rfl))

/-- Real spectra in the bounded box used for the bilateral Laplace argument. -/
abbrev WhittakerRealSliceBox (n : ℕ) := {b : Fin (n+1) → ℝ // ∀ i, b i ∈ Ioo (0:ℝ) 2}

/-- The preimage of the capped annihilation property is closed in the
bounded real spectral box. -/
theorem continuous_whittakerCappedSlice_real {n : ℕ}
    {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A) {H : (Fin n → ℝ) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i) :
    Continuous (fun b : WhittakerRealSliceBox n ↦
      ∫ x, H x * grskComplexWhittakerIntegral (fun i ↦ -(b.val i:ℂ)) (whittakerCappedDiag s x)) := by
  let F (b : WhittakerRealSliceBox n) := whittakerCappedPattern s H (fun i ↦ -(b.val i:ℂ))
  let D := 4*((n:ℝ)+1)^2
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨B,hB,hBD⟩ := exists_integrable_whittakerCappedPattern_bound hA hs hH hCap hD
  have hw (b : WhittakerRealSliceBox n) : 2*((n:ℝ)+1)*
      (∑ i, |((-(b.val i:ℂ))).re|) ≤ D := by
    have hsum : ∑ i, |((-(b.val i:ℂ))).re| ≤ ((n:ℝ)+1)*2 := by
      calc
        _ ≤ ∑ _i : Fin (n+1), (2:ℝ) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [Complex.neg_re,Complex.ofReal_re,abs_neg,abs_of_pos (b.property i).1]
          exact (b.property i).2.le
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by unfold D; ring)
  have hMeas (b : WhittakerRealSliceBox n) : Measurable (F b) := measurable_whittakerCappedPattern mH _
  have hEq (b : WhittakerRealSliceBox n) :
      (∫ z, F b z ∂(volume.prod volume)) =
        ∫ x, H x * grskComplexWhittakerIntegral (fun i ↦ -(b.val i:ℂ)) (whittakerCappedDiag s x) :=
    integral_whittakerCappedPattern_eq
      (hB.mono' (hMeas b).aestronglyMeasurable (ae_of_all _ (hBD _ (hw b))))
  simp_rw [← hEq]
  apply continuous_of_dominated (fun b ↦ (hMeas b).aestronglyMeasurable)
    (fun b ↦ ae_of_all _ (hBD _ (hw b))) hB
  apply ae_of_all
  intro z
  let T := grskExpandAnchorPattern (whittakerCappedDiag s z.1,z.2)
  change Continuous (fun b : WhittakerRealSliceBox n ↦ H z.1 * Complex.exp
    (-(grskLowerEnergy T:ℂ) - ∑ i, -(b.val i:ℂ) * (log (grskColumnType T i):ℂ)))
  apply Continuous.const_mul
  apply Complex.continuous_exp.comp
  apply continuous_const.sub
  exact continuous_finsetSum _ fun i _ ↦
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtypeVal)).neg.mul_const _

/-- Complex spectra can be selected from a bounded real spectral box
along a fixed terminal slice, with a lower cap on total log mass. -/
theorem whittakerCappedSlice_orthogonal_complex {n : ℕ}
    {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ A) {H : (Fin n → ℝ) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ x, H x ≠ 0 → -A ≤ ∑ i, (whittakerCappedDiag s x) i)
    (hZero : ∀ b : Fin (n+1) → ℝ, (∀ i, b i ∈ Ioo (0:ℝ) 2) →
      (∫ x, H x * grskComplexWhittakerIntegral (fun i ↦ -(b i:ℂ)) (whittakerCappedDiag s x)) = 0)
    (β : Fin (n+1) → ℂ) :
    (∫ x, H x * grskComplexWhittakerIntegral β (whittakerCappedDiag s x)) = 0 := by
  let F (θ : Fin (n+1) → ℂ) := whittakerCappedPattern s H (fun i ↦ -θ i)
  let Y (i : Fin (n+1)) (z : (Fin n → ℝ) × GRSKAnchorOff (n+1)) :=
    log (grskColumnType (grskExpandAnchorPattern (whittakerCappedDiag s z.1,z.2)) i)
  have mF (θ : Fin (n+1) → ℂ) : Measurable (F θ) := measurable_whittakerCappedPattern mH _
  have mY (i : Fin (n+1)) : Measurable (Y i) := by
    let g (z : (Fin n → ℝ) × GRSKAnchorOff (n+1)) := (whittakerCappedDiag s z.1,z.2)
    let l (p : GRSKAnchorPattern (n+1)) (j : Fin (n+1) × Fin (n+1)) :=
      (grskSymmetricAnchorCoordinates (n+1)).symm p (grskLowerRepresentative j)
    have mg : Measurable g :=
      ((measurable_whittakerCappedDiag s).comp measurable_fst).prodMk measurable_snd
    have ml : Measurable l := Measurable.of_eval fun j ↦
      (measurable_pi_apply _).comp (grskSymmetricAnchorCoordinates (n+1)).symm.measurable
    exact ((measurable_grskColumnType_expArray n i).log.comp ml).comp mg
  have hI (θ : Fin (n+1) → ℂ) : Integrable (F θ) (volume.prod volume) := by
    exact integrable_whittakerCappedPattern hA hs mH hH hCap _
  have hUpdate (i : Fin (n+1)) (θ : Fin (n+1) → ℂ) (v : ℂ) (z) (hθ : θ i = 1) :
    F (Function.update θ i v) z = F θ z * Complex.exp ((v-1) * (Y i z : ℂ)) := by
    let T := grskExpandAnchorPattern (whittakerCappedDiag s z.1,z.2)
    change H z.1 * Complex.exp (grskComplexSpectralPatternExponent
      (fun j ↦ -(Function.update θ i v j)) T) =
        (H z.1 * Complex.exp (grskComplexSpectralPatternExponent (fun j ↦ -θ j) T)) *
          Complex.exp ((v-1) * (log (grskColumnType T i):ℂ))
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    unfold grskComplexSpectralPatternExponent
    simp_rw [neg_mul, sum_neg_distrib, sub_neg_eq_add]
    rw [← Finset.add_sum_erase (s := univ)
      (a := i) (f := fun j ↦ Function.update θ i v j * (log (grskColumnType T j):ℂ)) (mem_univ i),
      ← Finset.add_sum_erase (s := univ) (a := i)
        (f := fun j ↦ θ j * (log (grskColumnType T j):ℂ)) (mem_univ i)]
    simp only [Function.update_self,hθ,one_mul]
    have he : (∑ j ∈ univ.erase i, Function.update θ i v j * (log (grskColumnType T j):ℂ)) =
      ∑ j ∈ univ.erase i, θ j * (log (grskColumnType T j):ℂ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he]
    ring
  have hReal (t : Fin (n+1) → ℝ) (ht : ∀ i, t i ∈ Ioo (0:ℝ) 2) :
      (∫ z, F (fun i ↦ (t i:ℂ)) z ∂(volume.prod volume)) = 0 :=
    (integral_whittakerCappedPattern_eq (hI _)).trans (hZero t ht)
  have h := integral_eq_zero_of_coordinatewise_laplace mY mF hI hUpdate hReal (fun i ↦ -β i)
  simpa only [F,neg_neg,integral_whittakerCappedPattern_eq (by simpa only [F,neg_neg] using hI (fun i ↦ -β i))] using h

end HalfSpaceKPZ.Polymer

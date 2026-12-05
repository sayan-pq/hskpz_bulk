module

public import HalfSpaceKPZ.Polymer.WhittakerSameSideBarnes
public import HalfSpaceKPZ.Polymer.SignedLaplaceCapping

/-! # Capping the physical annihilator of the positive South profiles -/

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The integrals of a physical test against all positive South profiles vanish. -/
@[expose] def GrskSouthProfilesAnnihilate {n : ℕ} (H : GRSKAnchorDiag (n+1) → ℂ) : Prop :=
  ∀ (b : Fin (n+1) → ℝ), (∀ i, 0 < b i) → ∀ r : ℝ, 0 < r →
    (∫ d, H d*grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r d) = 0

private theorem grskWhittakerSouthProfile_shift_all {n : ℕ} (b : Fin (n+1) → ℝ) (r t : ℝ)
    (d : GRSKAnchorDiag (n+1)) :
    grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r d * (exp (t*∑ i, d i):ℂ) =
      grskWhittakerSouthProfile (fun i ↦ -((b i+t:ℝ):ℂ)) r d := by
  unfold grskWhittakerSouthProfile
  have hβ : (fun i ↦ -((b i+t:ℝ):ℂ)) = (fun i ↦ -(b i:ℂ)+(-(t:ℂ))) := by
    funext i
    rw [Complex.ofReal_add,neg_add]
  rw [hβ,grskComplexWhittakerIntegral_shift,neg_neg,← Complex.ofReal_sum,← Complex.ofReal_mul,← Complex.ofReal_exp]
  ring

private theorem grskWhittakerSouthProfile_shift_laplace {n : ℕ} (b : Fin (n+1) → ℝ) (r t : ℝ)
    (d : GRSKAnchorDiag (n+1)) :
    grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r d * (exp (-t*exp (d (Fin.last n))):ℂ) =
      grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) (r+t) d := by
  unfold grskWhittakerSouthProfile
  rw [show -(r+t)*exp (d (Fin.last n)) = -r*exp (d (Fin.last n))+ -t*exp (d (Fin.last n)) by ring,
    Real.exp_add,Complex.ofReal_mul]
  ring

/-- Restricting to any measurable set of total logarithmic masses preserves
annihilation of the South profiles. -/
theorem grskSouthProfilesAnnihilate_indicator_sum {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume) (hZero : GrskSouthProfilesAnnihilate H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    GrskSouthProfilesAnnihilate (((fun d : GRSKAnchorDiag (n+1) ↦ ∑ i, d i) ⁻¹' S).indicator H) := by
  intro b hb r hr
  let X (d : GRSKAnchorDiag (n+1)) := ∑ i, d i
  let F (β : Fin (n+1) → ℝ) := grskWhittakerSouthProfile (fun i ↦ -(β i:ℂ)) r
  let P (d : GRSKAnchorDiag (n+1)) := H d*F b d
  have mX : Measurable X := Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)
  have mP : Measurable P := mH.mul (measurable_grskWhittakerSouthProfile _ _)
  have hPair (β : Fin (n+1) → ℝ) (hβ : ∀ i, 0 < β i) : Integrable (fun d ↦ H d*F β d) := by
    have h2 : MemLp (F β) 2 volume := memLp_grskWhittakerSouthProfile _
      (fun i ↦ by simpa only [Complex.neg_re,Complex.ofReal_re] using neg_lt_zero.mpr (hβ i)) hr
    exact hH.integrable_mul h2
  let δ := univ.inf' (Finset.univ_nonempty (α := Fin (n+1))) b
  have hδ : 0 < δ := inf'_induction (p := fun x : ℝ ↦ 0 < x) univ_nonempty b
    (fun _ hx _ hy ↦ lt_min hx hy) fun i _ ↦ hb i
  have hPos (t : ℝ) (ht : t ∈ Ioo (-δ) δ) (i : Fin (n+1)) : 0 < b i+t := by
    have h := inf'_le b (mem_univ i)
    linarith [ht.1]
  have hEq (t : ℝ) (d : GRSKAnchorDiag (n+1)) : P d*(exp (t*X d):ℂ) = H d*F (fun i ↦ b i+t) d := by
    dsimp only [P,F,X]
    rw [mul_assoc,grskWhittakerSouthProfile_shift_all]
  have hI (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : Integrable (fun d ↦ P d*(exp (t*X d):ℂ)) :=
    (hPair _ (hPos t ht)).congr (ae_of_all _ fun d ↦ (hEq t d).symm)
  have hL (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (∫ d, P d*(exp (t*X d):ℂ)) = 0 := by
    simp_rw [hEq]
    exact hZero _ (hPos t ht) r hr
  have hs := setIntegral_complex_eq_zero_of_local_bilateralLaplace mP mX (hPair b hb) hδ hI hL hS
  change (∫ d, (X ⁻¹' S).indicator H d*F b d) = 0
  rw [← integral_indicator (mX hS)] at hs
  refine (integral_congr_ae (ae_of_all _ fun d ↦ ?_)).trans hs
  by_cases hd : d ∈ X ⁻¹' S <;> simp [P,indicator_of_mem,indicator_of_notMem,hd]

/-- Restricting to any measurable set of southeast coordinates preserves
annihilation of the South profiles. -/
theorem grskSouthProfilesAnnihilate_indicator_corner_exp {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume) (hZero : GrskSouthProfilesAnnihilate H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    GrskSouthProfilesAnnihilate (((fun d : GRSKAnchorDiag (n+1) ↦ exp (d (Fin.last n))) ⁻¹' S).indicator H) := by
  intro b hb r hr
  let X (d : GRSKAnchorDiag (n+1)) := exp (d (Fin.last n))
  let F (a : ℝ) := grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) a
  let P (d : GRSKAnchorDiag (n+1)) := H d*F r d
  have mX : Measurable X := (measurable_pi_apply _).exp
  have mP : Measurable P := mH.mul (measurable_grskWhittakerSouthProfile _ _)
  have h2 : MemLp (F r) 2 volume := memLp_grskWhittakerSouthProfile _
    (fun i ↦ by simpa only [Complex.neg_re,Complex.ofReal_re] using neg_lt_zero.mpr (hb i)) hr
  have hPair : Integrable P := hH.integrable_mul h2
  have hL (k : ℕ) : (∫ d, P d*(exp (-(k:ℝ)*X d):ℂ)) = 0 := by
    have hEq (d : GRSKAnchorDiag (n+1)) : P d*(exp (-(k:ℝ)*X d):ℂ) = H d*F (r+k) d := by
      dsimp only [P,F,X]
      rw [mul_assoc,grskWhittakerSouthProfile_shift_laplace]
    simp_rw [hEq]
    exact hZero _ hb (r+k) (by positivity)
  have hs := setIntegral_complex_eq_zero_of_nonnegative_laplace mP mX hPair (fun _ ↦ exp_nonneg _) hL hS
  change (∫ d, (X ⁻¹' S).indicator H d*F r d) = 0
  rw [← integral_indicator (mX hS)] at hs
  refine (integral_congr_ae (ae_of_all _ fun d ↦ ?_)).trans hs
  by_cases hd : d ∈ X ⁻¹' S <;> simp [P,indicator_of_mem,indicator_of_notMem,hd]

end HalfSpaceKPZ.Polymer

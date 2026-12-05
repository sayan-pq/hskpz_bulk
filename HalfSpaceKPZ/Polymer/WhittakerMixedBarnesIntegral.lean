module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesRowShift
public import HalfSpaceKPZ.Polymer.WhittakerSklyaninVandermonde
public import HalfSpaceKPZ.Polymer.ParallelVerticalContour
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The full mixed Barnes weights and their coordinate slices -/

public section

open Filter Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The unordered pair contribution, including both skew spectral Gamma
factors from the Sklyanin density and the reciprocal Gamma of the sum. -/
@[expose] noncomputable def mixedBarnesPairFactor (x y : ℂ) : ℂ :=
  ((x-y)*Complex.sin ((π:ℂ)*(x-y))/(-(π:ℂ)))*(Complex.Gamma (x+y))⁻¹

private theorem mixedBarnesPairFactor_comm (x y : ℂ) : mixedBarnesPairFactor x y = mixedBarnesPairFactor y x := by
  unfold mixedBarnesPairFactor
  rw [show y-x = -(x-y) by ring,mul_neg,Complex.sin_neg,neg_mul_neg,add_comm y x]

/-- The single-coordinate positive and negative Gamma families. -/
@[expose] noncomputable def mixedBarnesCoordinateFactor {p q : ℕ} (a : Fin p → ℂ) (β : Fin q → ℂ) (z : ℂ) : ℂ :=
  (∏ i, Complex.Gamma (a i-z))*((∏ i, Complex.Gamma (β i+z))*(∏ i, Complex.Gamma (-β i+z)))

/-- The unnormalized product-contour mixed Barnes density. -/
@[expose] noncomputable def mixedBarnesProduct {p m : ℕ} (a : Fin p → ℂ) (β z : Fin m → ℂ) : ℂ :=
  (∏ i, mixedBarnesCoordinateFactor a β (z i)) * ∏ q ∈ spectrumPairs m, mixedBarnesPairFactor (z q.1) (z q.2)

/-- The companion has an additional reciprocal Gamma in the total spectral
coordinate. -/
@[expose] noncomputable def mixedBarnesCompanionProduct {m : ℕ} (a : Fin (m+2) → ℂ) (β z : Fin m → ℂ) : ℂ :=
  mixedBarnesProduct a β z*(Complex.Gamma ((∑ i, a i)-(∑ j, z j)))⁻¹

/-- Mixed Barnes integral with the standard Sklyanin normalization. -/
@[expose] noncomputable def mixedBarnesIntegral {n : ℕ} (a : Fin (n+2) → ℂ) (β : Fin (n+1) → ℂ) (δ : ℝ) : ℂ :=
  (∫ y : Fin (n+1) → ℝ, mixedBarnesProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) /
    (((2*(π:ℂ))^(n+1))*(((n+1).factorial:ℕ):ℂ))

/-- Companion mixed Barnes integral with the total reciprocal Gamma
factor and the same normalization. -/
@[expose] noncomputable def mixedBarnesCompanionIntegral {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) (δ : ℝ) : ℂ :=
  (∫ y : Fin (n+1) → ℝ, mixedBarnesCompanionProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)) /
    (((2*(π:ℂ))^(n+1))*(((n+1).factorial:ℕ):ℂ))

/-- A product over all spectral indices except one. -/
theorem prod_erase_univ_succAbove {n : ℕ} {M : Type*} [CommMonoid M] (i : Fin (n+1)) (f : Fin (n+1) → M) :
    (∏ j ∈ univ.erase i, f j) = ∏ j : Fin n, f (i.succAbove j) := by
  have h : (univ.erase i : Finset (Fin (n+1))) = univ.map i.succAboveEmb := by
    ext j
    simp only [mem_erase,Finset.mem_univ,and_true,Finset.mem_map,Fin.coe_succAboveEmb,true_and]
    exact ⟨fun h ↦ Fin.exists_succAbove_eq h,fun ⟨k,h⟩ ↦ by rw [← h]; exact Fin.succAbove_ne _ _⟩
  rw [h,Finset.prod_map]
  rfl

/-- A symmetric product over the spectral pairs incident to a fixed index. -/
theorem prod_incident_spectrumPairs {n : ℕ} {M : Type*} [CommMonoid M] (i : Fin (n+1))
    (F : Fin (n+1) → Fin (n+1) → M) (hF : ∀ j k, F j k = F k j) :
    (∏ p ∈ (spectrumPairs (n+1)).filter (fun p ↦ p.1=i ∨ p.2=i), F p.1 p.2) =
      ∏ j ∈ univ.erase i, F i j := by
  let e (p : Fin (n+1) × Fin (n+1)) := if p.1=i then p.2 else p.1
  let f (j : Fin (n+1)) := (min i j,max i j)
  apply Finset.prod_nbij' e f
  · intro p hp
    have hp' : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    rcases (mem_filter.mp hp).2 with h|h
    · have hne : p.2 ≠ i := fun hz ↦ hp'.ne (h.trans hz.symm)
      simp [e,h,hne]
    · have hne : p.1 ≠ i := fun hz ↦ hp'.ne (hz.trans h.symm)
      simp [e,hne]
  · intro j hj
    have hne := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with h|h
    · simp [f,spectrumPairs,min_eq_right h.le,max_eq_left h.le,h]
    · simp [f,spectrumPairs,min_eq_left h.le,max_eq_right h.le,h]
  · intro p hp
    have hp' : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    rcases (mem_filter.mp hp).2 with h|h
    · simp only [e,h,ite_true,f]
      rw [← h,min_eq_left hp'.le,max_eq_right hp'.le]
    · have hne : p.1 ≠ i := fun hz ↦ hp'.ne (hz.trans h.symm)
      simp only [e,hne,ite_false,f]
      rw [← h,min_eq_right hp'.le,max_eq_left hp'.le]
  · intro j hj
    have hne := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with h|h
    · simp [e,f,min_eq_right h.le,max_eq_left h.le,hne]
    · simp [e,f,min_eq_left h.le,max_eq_right h.le]
  · intro p hp
    rcases (mem_filter.mp hp).2 with h|h
    · simp only [e,h,ite_true]
    · have hne : p.1 ≠ i := fun hz ↦ (mem_filter.mp (mem_filter.mp hp).1).2.ne (hz.trans h.symm)
      dsimp only [e]
      rw [ite_eq_right hne,← h]
      exact hF _ _

/-- Inserting a coordinate leaves the product over nonincident spectral pairs unchanged. -/
theorem prod_other_spectrumPairs_insertNth {n : ℕ} {X M : Type*} [CommMonoid M]
    (i : Fin (n+1)) (F : X → X → M) (v : Fin n → X) (z : X) :
    (∏ p ∈ (spectrumPairs (n+1)).filter (fun p ↦ ¬(p.1=i ∨ p.2=i)),
      F (i.insertNth (α := fun _ ↦ X) z v p.1) (i.insertNth (α := fun _ ↦ X) z v p.2)) =
      ∏ p ∈ spectrumPairs n, F (v p.1) (v p.2) := by
  symm
  let e (p : Fin n × Fin n) := (i.succAbove p.1,i.succAbove p.2)
  apply Finset.prod_nbij e
  · intro p hp
    have hp' : p.1 < p.2 := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Finset.mem_univ _,i.strictMono_succAbove hp'⟩,?_⟩
    exact not_or.mpr ⟨Fin.succAbove_ne _ _,Fin.succAbove_ne _ _⟩
  · intro p _ q _ h
    apply Prod.ext
    · exact i.strictMono_succAbove.injective (congrArg Prod.fst h)
    · exact i.strictMono_succAbove.injective (congrArg Prod.snd h)
  · intro p hp
    have hp' : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    have hn := not_or.mp (mem_filter.mp hp).2
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hn.1
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hn.2
    have hjk : j < k := i.strictMono_succAbove.lt_iff_lt.mp (by simpa only [hj,hk] using hp')
    exact ⟨(j,k),mem_filter.mpr ⟨mem_univ _,hjk⟩,by simp only [e,hj,hk]⟩
  · intro p _
    simp only [e,Fin.insertNth_apply_succAbove]

/-- Splitting out one coordinate from the companion leaves the row to
be translated and an outer factor independent of that coordinate. -/
theorem mixedBarnesCompanionProduct_insertNth {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    (i : Fin (n+1)) (v : Fin n → ℂ) (z : ℂ) :
    mixedBarnesCompanionProduct a β (i.insertNth z v) =
      ((∏ j, mixedBarnesCoordinateFactor a β (v j))*
        (∏ p ∈ spectrumPairs n, mixedBarnesPairFactor (v p.1) (v p.2)))*
        mixedBarnesRowWeight a β v (fun _ : Fin 1 ↦ (∑ j, a j)-(∑ j, v j)) z := by
  unfold mixedBarnesCompanionProduct mixedBarnesProduct
  rw [Fin.prod_univ_succAbove _ i,Fin.sum_univ_succAbove _ i,Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]
  let u : Fin (n+1) → ℂ := i.insertNth z v
  have hPairs : (∏ p ∈ spectrumPairs (n+1), mixedBarnesPairFactor (u p.1) (u p.2)) =
      (∏ j ∈ univ.erase i, mixedBarnesPairFactor (u i) (u j))*
        (∏ p ∈ spectrumPairs n, mixedBarnesPairFactor (v p.1) (v p.2)) := by
    rw [← prod_filter_mul_prod_filter_not (spectrumPairs (n+1)) (fun p ↦ p.1=i ∨ p.2=i)]
    exact congrArg₂ (·*·)
      (prod_incident_spectrumPairs i (fun j k ↦ mixedBarnesPairFactor (u j) (u k))
        (fun _ _ ↦ mixedBarnesPairFactor_comm _ _))
      (prod_other_spectrumPairs_insertNth i mixedBarnesPairFactor v z)
  change mixedBarnesCoordinateFactor a β z * (∏ j, mixedBarnesCoordinateFactor a β (v j)) *
    (∏ p ∈ spectrumPairs (n+1), mixedBarnesPairFactor (u p.1) (u p.2)) *
      (Complex.Gamma ((∑ j, a j)-(z+∑ j, v j)))⁻¹ = _
  rw [hPairs,prod_erase_univ_succAbove i]
  simp only [u,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mixedBarnesRowWeight,Fin.prod_univ_one]
  have hPair (j : Fin n) : mixedBarnesPairFactor z (v j) =
      (Complex.Gamma (v j+z))⁻¹*((z-v j)*Complex.sin ((π:ℂ)*(z-v j))/(-(π:ℂ))) := by
    unfold mixedBarnesPairFactor
    rw [add_comm z (v j),mul_comm]
  simp_rw [hPair,prod_mul_distrib]
  rw [show (∑ j, a j)-(z+∑ j, v j) = (∑ j, a j)-(∑ j, v j)-z by ring]
  rw [show mixedBarnesCoordinateFactor a β z =
    (∏ i, Complex.Gamma (a i-z))*((∏ i, Complex.Gamma (β i+z))*(∏ i, Complex.Gamma (-β i+z))) from rfl]
  ring

/-- The initial companion summand for the contour of coordinate `i`. -/
@[expose] noncomputable def mixedBarnesCompanionUnshiftedTerm {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) (A : ℂ) (i : Fin (n+1)) (z : Fin (n+1) → ℂ) : ℂ :=
  (∏ j ∈ univ.erase i, (A^2-(z j)^2))*mixedBarnesCompanionProduct a β z *
    ((∏ k, (a k-z i))/((∏ j ∈ univ.erase i, (z i-z j))*((∑ k, a k)-(∑ j, z j))))

/-- The same companion summand after recentering its translated contour. -/
@[expose] noncomputable def mixedBarnesCompanionShiftedTerm {n : ℕ}
    (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) (A : ℂ) (i : Fin (n+1)) (z : Fin (n+1) → ℂ) : ℂ :=
  (∏ j ∈ univ.erase i, (A^2-(z j)^2))*mixedBarnesCompanionProduct a β z *
    ((∏ k, ((z i)^2-(β k)^2))/(∏ j ∈ univ.erase i, ((z i)^2-(z j)^2)))

private theorem integral_mixedBarnes_insertNth {n : ℕ} (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℂ)
    (hI : Integrable F) : (∫ y, F y) = ∫ v : Fin n → ℝ, ∫ y : ℝ, F (i.insertNth y v) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i).symm
  have hMap := he.integral_comp' F
  have hC : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (e p)) ((volume : Measure ℝ).prod volume) :=
    he.integrable_comp_of_integrable hI
  change (∫ p : ℝ × (Fin n → ℝ), F (e p) ∂(volume : Measure ℝ).prod volume) = ∫ y, F y at hMap
  rw [← hMap,integral_prod_symm _ hC]
  rfl

private theorem finiteVerticalPoint_const_insertNth {n : ℕ} (i : Fin (n+1)) (δ y : ℝ) (v : Fin n → ℝ) :
    finiteVerticalPoint (fun _ ↦ δ) (i.insertNth y v) =
      i.insertNth ((δ:ℂ)+(y:ℂ)*Complex.I) (finiteVerticalPoint (fun _ ↦ δ) v) := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · simp only [finiteVerticalPoint,Fin.insertNth_apply_same]
  · simp only [finiteVerticalPoint,Fin.insertNth_apply_succAbove]

private theorem re_sum_fin {d : ℕ} (g : Fin d → ℂ) : (∑ i, g i).re = ∑ i, (g i).re := by
  simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM g univ

private theorem sum_companion_shapes_gt {n : ℕ} {a : Fin (n+3) → ℂ} {δ : ℝ}
    (ha : ∀ i, δ < (a i).re) : ((n+3:ℕ):ℝ)*δ < (∑ i, a i).re := by
  have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (n+3)))) univ_nonempty
    (fun i _ ↦ ha i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,re_sum_fin] using h

/-- Translate one coordinate of the full companion integral. The
multi-variable absolute integrability assumptions justify the two Fubini
steps and are independent of the one-row contour move. -/
theorem integral_mixedBarnesCompanionTerm_shift {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ)
    (A : ℂ) (i : Fin (n+1)) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j, δ < (a j).re)
    (hβ : ∀ j, |(β j).re| < δ)
    (hL : Integrable (fun y ↦ mixedBarnesCompanionUnshiftedTerm a β A i (finiteVerticalPoint (fun _ ↦ δ) y)))
    (hR : Integrable (fun y ↦ mixedBarnesCompanionShiftedTerm a β A i (finiteVerticalPoint (fun _ ↦ δ) y))) :
    (∫ y, mixedBarnesCompanionUnshiftedTerm a β A i (finiteVerticalPoint (fun _ ↦ δ) y)) =
      (-1:ℂ)^n * ∫ y, mixedBarnesCompanionShiftedTerm a β A i (finiteVerticalPoint (fun _ ↦ δ) y) := by
  rw [integral_mixedBarnes_insertNth i _ hL,integral_mixedBarnes_insertNth i _ hR,← integral_const_mul]
  simp_rw [finiteVerticalPoint_const_insertNth]
  apply integral_congr_ae
  refine ae_of_all _ fun v₀ ↦ ?_
  let v := finiteVerticalPoint (fun _ : Fin n ↦ δ) v₀
  let d : Fin 1 → ℂ := fun _ ↦ (∑ j, a j)-(∑ j, v j)
  let C := (∏ j, (A^2-(v j)^2))*((∏ j, mixedBarnesCoordinateFactor a β (v j))*
    (∏ p ∈ spectrumPairs n, mixedBarnesPairFactor (v p.1) (v p.2)))
  let z (y : ℝ) := (δ:ℂ)+(y:ℂ)*Complex.I
  have hv (j : Fin n) : (v j).re = δ := by simp [v,finiteVerticalPoint,Complex.mul_re]
  have hd (j : Fin 1) : δ < (d j).re := by
    have h := sum_companion_shapes_gt ha
    simp only [d,Complex.sub_re,re_sum_fin,hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [re_sum_fin] at h
    push_cast at h
    linarith
  have hU (y : ℝ) : mixedBarnesCompanionUnshiftedTerm a β A i (i.insertNth (z y) v) =
      C * (mixedBarnesRowWeight a β v d (z y)*
        ((∏ j, (a j-z y))/((∏ j, (z y-v j))*(∏ j, (d j-z y))))) := by
    unfold mixedBarnesCompanionUnshiftedTerm
    rw [mixedBarnesCompanionProduct_insertNth,Fin.sum_univ_succAbove _ i]
    simp_rw [prod_erase_univ_succAbove i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,C,d,Fin.prod_univ_one]
    rw [show (∑ j, a j)-(z y+∑ j, v j) = (∑ j, a j)-(∑ j, v j)-z y by ring]
    ring
  have hS (y : ℝ) : mixedBarnesCompanionShiftedTerm a β A i (i.insertNth (z y) v) =
      C * (mixedBarnesRowWeight a β v d (z y)*
        ((∏ j, ((z y)^2-(β j)^2))/(∏ j, ((z y)^2-(v j)^2)))) := by
    unfold mixedBarnesCompanionShiftedTerm
    rw [mixedBarnesCompanionProduct_insertNth]
    simp_rw [prod_erase_univ_succAbove i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,C,d]
    ring
  change (∫ y, mixedBarnesCompanionUnshiftedTerm a β A i (i.insertNth (z y) v)) =
    (-1:ℂ)^n * ∫ y, mixedBarnesCompanionShiftedTerm a β A i (i.insertNth (z y) v)
  simp_rw [hU,hS,integral_const_mul]
  rw [(integral_mixedBarnesRowWeight_shifted_eq a β v d hδ ha hβ hv hd).2.2]
  ring

end HalfSpaceKPZ.Polymer

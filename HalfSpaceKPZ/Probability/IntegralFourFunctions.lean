module

public import HalfSpaceKPZ.Probability.PositiveAssociation
import Mathlib.Algebra.Order.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The integral Four Functions inequality on finite products of chains -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- Integrating the Four Functions hypothesis over one totally ordered
coordinate. The symmetric integrand bound uses the two diagonal instances. -/
theorem integral_four_functions_linearOrder {X : Type*} [MeasurableSpace X] [LinearOrder X]
    {μ : Measure X} [SFinite μ] {f g h k : X → ℝ}
    (if' : Integrable f μ) (ig : Integrable g μ) (ih : Integrable h μ) (ik : Integrable k μ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (H : ∀ x y, f x*g y ≤ h (min x y)*k (max x y)) :
    (∫ x,f x ∂μ)*(∫ x,g x ∂μ) ≤ (∫ x,h x ∂μ)*(∫ x,k x ∂μ) := by
  have hOrdered (x y : X) (hxy : x ≤ y) : f x*g y+f y*g x ≤ h x*k y+h y*k x := by
    let a := f x*g y
    let b := f y*g x
    let A := h x*k y
    let B := h y*k x
    have ha : a ≤ A := by simpa only [min_eq_left hxy,max_eq_right hxy] using H x y
    have hb : b ≤ A := by simpa only [min_eq_right hxy,max_eq_left hxy] using H y x
    have hAB : a*b ≤ A*B := by
      calc
        _ = (f x*g x)*(f y*g y) := by unfold a b; ring
        _ ≤ (h x*k x)*(h y*k y) := by
          apply mul_le_mul
          · simpa only [min_self,max_self] using H x x
          · simpa only [min_self,max_self] using H y y
          · exact mul_nonneg (hf y) (hg y)
          · exact mul_nonneg (hh x) (hk x)
        _ = _ := by unfold A B; ring
    change a+b ≤ A+B
    have hA : 0 ≤ A := mul_nonneg (hh x) (hk y)
    rcases hA.eq_or_lt with hA | hA
    · have hB : 0 ≤ B := mul_nonneg (hh y) (hk x)
      linarith
    · apply le_of_mul_le_mul_left _ hA
      nlinarith only [hAB,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hPair (p : X × X) : f p.1*g p.2+f p.2*g p.1 ≤ h p.1*k p.2+h p.2*k p.1 := by
    rcases le_total p.1 p.2 with h | h
    · exact hOrdered _ _ h
    · simpa only [add_comm] using hOrdered _ _ h
  have iFG := if'.mul_prod ig
  have iGF := ig.mul_prod if'
  have iHK := ih.mul_prod ik
  have iKH := ik.mul_prod ih
  have H' := integral_mono (iFG.add iGF) (iHK.add iKH) (fun p ↦ by
    simpa only [Pi.add_apply,mul_comm (g p.1),mul_comm (k p.1)] using hPair p)
  simp only [Pi.add_apply] at H'
  rw [integral_add iFG iGF,integral_add iHK iKH,integral_prod_mul,integral_prod_mul,
    integral_prod_mul,integral_prod_mul] at H'
  linarith only [H',mul_comm (∫ x,f x ∂μ) (∫ x,g x ∂μ),mul_comm (∫ x,h x ∂μ) (∫ x,k x ∂μ)]

/-- The integral Four Functions hypothesis is preserved by integrating
successive coordinates against a finite product of chain measures. -/
theorem integral_four_functions_pi_fin {X : Type*} [MeasurableSpace X] [LinearOrder X]
    {n : ℕ} (μ : Fin n → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (f : Fin 4 → (Fin n → X) → ℝ) (B : ℝ)
    (m : ∀ j, Measurable (f j)) (b : ∀ j x, f j x ∈ Icc 0 B)
    (H : ∀ x y, f 0 x*f 1 y ≤ f 2 (x ⊓ y)*f 3 (x ⊔ y)) :
    (∫ x,f 0 x ∂Measure.pi μ)*(∫ x,f 1 x ∂Measure.pi μ) ≤
      (∫ x,f 2 x ∂Measure.pi μ)*(∫ x,f 3 x ∂Measure.pi μ) := by
  induction n generalizing B with
  | zero =>
    let x₀ : Fin 0 → X := Fin.elim0
    let _ (i : Fin 0) : IsProbabilityMeasure (μ i) := i.elim0
    have he (j : Fin 4) : (∫ x,f j x ∂Measure.pi μ) = f j x₀ := by
      calc
        _ = ∫ _,f j x₀ ∂Measure.pi μ := integral_congr_ae
          (ae_of_all _ fun y ↦ congrArg (f j) (Subsingleton.elim y x₀))
        _ = _ := by rw [integral_const,probReal_univ,one_smul]
    simpa only [he,inf_idem,sup_idem] using H x₀ x₀
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
    let ν (i : Fin n) := μ ((0 : Fin (n+1)).succAbove i)
    let g (j : Fin 4) (w : X × (Fin n → X)) := f j (e.symm w)
    let F (j : Fin 4) (z : Fin n → X) := ∫ x,g j (x,z) ∂μ 0
    have mg (j : Fin 4) : Measurable (g j) := (m j).comp e.symm.measurable
    have mF (j : Fin 4) : Measurable (F j) := (mg j).stronglyMeasurable.integral_prod_left'.measurable
    have bF (j : Fin 4) (z : Fin n → X) : F j z ∈ Icc 0 ((μ 0).real univ*B) := by
      refine ⟨integral_nonneg fun x ↦ (b j _).1,?_⟩
      have hSec : Integrable (fun x ↦ g j (x,z)) (μ 0) := Integrable.of_bound
        ((mg j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
        (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (b j (e.symm (x,z))).1).trans_le (b j _).2)
      simpa only [integral_const,smul_eq_mul] using
        integral_mono hSec (integrable_const B) (fun x ↦ (b j (e.symm (x,z))).2)
    let eO := Fin.insertNthOrderIso (fun _ : Fin (n+1) ↦ X) 0
    have hSec (j : Fin 4) (z : Fin n → X) : Integrable (fun x ↦ g j (x,z)) (μ 0) :=
      Integrable.of_bound ((mg j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
        (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (b j (e.symm (x,z))).1).trans_le (b j _).2)
    have hF (x y : Fin n → X) : F 0 x*F 1 y ≤ F 2 (x ⊓ y)*F 3 (x ⊔ y) := by
      apply integral_four_functions_linearOrder (hSec 0 x) (hSec 1 y) (hSec 2 (x ⊓ y)) (hSec 3 (x ⊔ y))
        (fun a ↦ (b 0 _).1) (fun b' ↦ (b 1 _).1) (fun a ↦ (b 2 _).1) (fun b' ↦ (b 3 _).1)
      intro a b'
      have h := H (eO (a,x)) (eO (b',y))
      rw [← eO.map_inf,← eO.map_sup] at h
      exact h
    have hEq (j : Fin 4) : (∫ z,f j z ∂Measure.pi μ) = ∫ v,F j v ∂Measure.pi ν := by
      rw [← ((measurePreserving_piFinSuccAbove μ 0).symm e).integral_comp' (f j)]
      exact integral_prod_symm (g j) (Integrable.of_bound (mg j).aestronglyMeasurable B
        (ae_of_all _ fun w ↦ (Real.norm_of_nonneg (b j (e.symm w)).1).trans_le (b j _).2))
    simp only [hEq]
    exact ih ν F ((μ 0).real univ*B) mF bF hF

/-- The integral Four Functions inequality for bounded integrable
functions on Euclidean coordinate space. -/
theorem integral_four_functions_volume_fin {n : ℕ} (f : Fin 4 → (Fin n → ℝ) → ℝ) (B : ℝ)
    (m : ∀ j, Measurable (f j)) (i : ∀ j, Integrable (f j)) (b : ∀ j x, f j x ∈ Icc 0 B)
    (H : ∀ x y, f 0 x*f 1 y ≤ f 2 (x ⊓ y)*f 3 (x ⊔ y)) :
    (∫ x,f 0 x)*(∫ x,f 1 x) ≤ (∫ x,f 2 x)*(∫ x,f 3 x) := by
  let D (k : ℕ) : Set ℝ := Icc (-(k:ℝ)) k
  let C (k : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ ↦ D k)
  have mC (k : ℕ) : MeasurableSet (C k) := .univ_pi (fun _ ↦ measurableSet_Icc)
  have hMon : Monotone C := by
    intro k l hkl x hx
    have hkl' : (k:ℝ) ≤ l := by exact_mod_cast hkl
    exact fun j hj ↦ ⟨(neg_le_neg hkl').trans (hx j hj).1,(hx j hj).2.trans hkl'⟩
  have hC : (⋃ k, C k) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := exists_nat_ge (∑ j, |x j|)
    apply mem_iUnion.mpr
    refine ⟨k,fun j _ ↦ abs_le.mp ?_⟩
    exact (Finset.single_le_sum (fun l _ ↦ abs_nonneg (x l)) (Finset.mem_univ j)).trans hk
  have hT (j : Fin 4) : Tendsto (fun k ↦ ∫ x in C k, f j x) atTop (𝓝 (∫ x,f j x)) := by
    have h := tendsto_setIntegral_of_monotone mC hMon (i j).integrableOn
    simpa only [hC,setIntegral_univ] using h
  apply le_of_tendsto_of_tendsto' ((hT 0).mul (hT 1)) ((hT 2).mul (hT 3))
  intro k
  let μ (_ : Fin n) : Measure ℝ := volume.restrict (D k)
  let _ (j : Fin n) : IsFiniteMeasure (μ j) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  have hμ : Measure.pi μ = volume.restrict (C k) := by
    rw [volume_pi,Measure.restrict_pi_pi]
  simpa only [hμ] using integral_four_functions_pi_fin μ f B m b H

/-- Continuous FKG for a bounded nonnegative integrable lattice density
and bounded increasing measurable tests. -/
theorem integral_fkg_volume_fin {n : ℕ} (w f g : (Fin n → ℝ) → ℝ) {B : ℝ}
    (mw : Measurable w) (iw : Integrable w) (hw : ∀ x, w x ∈ Icc 0 B)
    (H : ∀ x y, w x*w y ≤ w (x ⊓ y)*w (x ⊔ y))
    (mf : Measurable f) (mg : Measurable g) (hf : Monotone f) (hg : Monotone g)
    (bf : ∀ x, f x ∈ Icc 0 1) (bg : ∀ x, g x ∈ Icc 0 1) :
    (∫ x,w x*f x)*(∫ x,w x*g x) ≤ (∫ x,w x)*(∫ x,w x*(f x*g x)) := by
  let v : Fin 4 → (Fin n → ℝ) → ℝ := ![fun x ↦ w x*f x,fun x ↦ w x*g x,w,fun x ↦ w x*(f x*g x)]
  have hB (x : Fin n → ℝ) : f x*g x ∈ Icc 0 1 :=
    ⟨mul_nonneg (bf x).1 (bg x).1,by simpa using mul_le_mul (bf x).2 (bg x).2 (bg x).1 zero_le_one⟩
  have hRange {a : (Fin n → ℝ) → ℝ} (ha : ∀ x, a x ∈ Icc 0 1) (x : Fin n → ℝ) :
      w x*a x ∈ Icc 0 B :=
    ⟨mul_nonneg (hw x).1 (ha x).1,(mul_le_of_le_one_right (hw x).1 (ha x).2).trans (hw x).2⟩
  have hInt {a : (Fin n → ℝ) → ℝ} (ma : Measurable a) (ha : ∀ x, a x ∈ Icc 0 1) :
      Integrable (fun x ↦ w x*a x) :=
    iw.mono' (mw.mul ma).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw x).1 (ha x).1)]
      exact mul_le_of_le_one_right (hw x).1 (ha x).2)
  refine integral_four_functions_volume_fin v B ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact mw.mul mf
    · exact mw.mul mg
    · exact mw
    · exact mw.mul (mf.mul mg)
  · intro j
    fin_cases j
    · exact hInt mf bf
    · exact hInt mg bg
    · exact iw
    · exact hInt (mf.mul mg) hB
  · intro j
    fin_cases j
    · exact hRange bf
    · exact hRange bg
    · exact hw
    · exact hRange hB
  · intro x y
    change (w x*f x)*(w y*g y) ≤ w (x ⊓ y)*(w (x ⊔ y)*(f (x ⊔ y)*g (x ⊔ y)))
    rw [mul_mul_mul_comm,← mul_assoc (w (x ⊓ y))]
    exact mul_le_mul (H x y)
      (mul_le_mul (hf le_sup_left) (hg le_sup_right) (bg y).1 (bf _).1)
      (mul_nonneg (bf x).1 (bg y).1) (mul_nonneg (hw _).1 (hw _).1)

end HalfSpaceKPZ

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Data.Fin.Tuple.Finset

/-! # Density factorization at retained endpoints of a contiguous grid window -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ

/-- The product over successive states of a nonempty finite grid. -/
@[expose] def consecutiveGridProduct {X R : Type*} [CommMonoid R] (K : X → X → R)
    {n : ℕ} (x : Fin (n+1) → X) : R :=
  ∏ j : Fin n, K (x j.castSucc) (x j.succ)

@[simp] theorem consecutiveGridProduct_single {X R : Type*} [CommMonoid R]
    (K : X → X → R) (x : Fin 1 → X) : consecutiveGridProduct K x = 1 := by
  simp [consecutiveGridProduct]

theorem consecutiveGridProduct_cons {X R : Type*} [CommMonoid R] (K : X → X → R)
    {n : ℕ} (a : X) (x : Fin (n+1) → X) :
    consecutiveGridProduct K (Fin.cons a x) = K a (x 0) * consecutiveGridProduct K x := by
  rw [consecutiveGridProduct,Fin.prod_univ_succ,consecutiveGridProduct]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← Fin.succ_castSucc]

theorem consecutiveGridProduct_snoc {X R : Type*} [CommMonoid R] (K : X → X → R)
    {n : ℕ} (x : Fin (n+1) → X) (b : X) :
    consecutiveGridProduct K (Fin.snoc x b) = consecutiveGridProduct K x * K (x (Fin.last n)) b := by
  rw [consecutiveGridProduct,Fin.prod_univ_castSucc,consecutiveGridProduct]
  simp only [Fin.snoc_castSucc,← Fin.castSucc_succ,Fin.succ_last,Fin.snoc_last]

/-- Concatenating two nonempty grids inserts one transition between them. -/
theorem consecutiveGridProduct_append {X R : Type*} [CommMonoid R] (K : X → X → R)
    {a b : ℕ} (x : Fin (a+1) → X) (y : Fin (b+1) → X) :
    consecutiveGridProduct (n := (a+1)+b) K (Fin.append (m := a+1) (n := b+1) x y) =
      consecutiveGridProduct K x * K (x (Fin.last a)) (y 0) * consecutiveGridProduct K y := by
  have hCast (i : Fin a) : ((i.castSucc.castAdd b).castSucc : Fin ((a+1)+(b+1))) =
      i.castSucc.castAdd (b+1) := rfl
  have hSucc (i : Fin a) : ((i.castSucc.castAdd b).succ : Fin ((a+1)+(b+1))) =
      i.succ.castAdd (b+1) := rfl
  have hLastCast : (((Fin.last a).castAdd b).castSucc : Fin ((a+1)+(b+1))) =
      (Fin.last a).castAdd (b+1) := rfl
  have hLastSucc : (((Fin.last a).castAdd b).succ : Fin ((a+1)+(b+1))) =
      Fin.natAdd (a+1) (0 : Fin (b+1)) := by ext; simp
  have hRightCast (i : Fin b) : ((Fin.natAdd (a+1) i).castSucc : Fin ((a+1)+(b+1))) =
      Fin.natAdd (a+1) i.castSucc := rfl
  have hRightSucc (i : Fin b) : ((Fin.natAdd (a+1) i).succ : Fin ((a+1)+(b+1))) =
      Fin.natAdd (a+1) i.succ := by ext; simp [Nat.add_assoc]
  rw [consecutiveGridProduct,Fin.prod_univ_add,Fin.prod_univ_castSucc]
  simp only [hCast,hSucc,hLastCast,hLastSucc,hRightCast,hRightSucc,Fin.append_left,Fin.append_right,
    consecutiveGridProduct]

/-- Both retained endpoints split the full product into the two
uncut exterior portions and the transitions of the inserted middle. -/
theorem consecutiveGridProduct_insert {X R : Type*} [CommMonoid R] (K : X → X → R)
    {a b m : ℕ} (x : Fin (a+1) → X) (z : Fin m → X) (y : Fin (b+1) → X) :
    consecutiveGridProduct (n := (a+1)+(m+b)) K (Fin.append (m := a+1) (n := m+(b+1)) x (Fin.append z y)) =
      consecutiveGridProduct K x *
        consecutiveGridProduct K (Fin.cons (x (Fin.last a)) (Fin.snoc z (y 0))) *
        consecutiveGridProduct K y := by
  cases m with
  | zero =>
    have he : Fin.append z y = y ∘ Fin.cast (Nat.zero_add (b+1)) := by
      funext i
      refine Fin.addCases (fun j ↦ j.elim0) (fun j ↦ ?_) i
      rw [Fin.append_right]
      exact congrArg y (Fin.ext (Nat.zero_add j.val).symm)
    have he' : (Fin.snoc z (y 0) : Fin 1 → X) 0 = y 0 := by rw [Fin.snoc_zero]
    have hcast : consecutiveGridProduct (n := 0+b) K (Fin.append (m := 0) (n := b+1) z y) = consecutiveGridProduct K y := by
      rw [consecutiveGridProduct,consecutiveGridProduct,he]
      apply Fintype.prod_equiv (finCongr (Nat.zero_add b)) _ _
      intro i
      exact congrArg₂ K (congrArg y (Fin.ext rfl)) (congrArg y (Fin.ext rfl))
    have h0 : Fin.append (m := 0) (n := b+1) z y 0 = y 0 := by
      rw [he]
      exact congrArg y (Fin.ext rfl)
    rw [consecutiveGridProduct_append,consecutiveGridProduct_cons,consecutiveGridProduct_single,
      hcast,h0,he',mul_one]
  | succ m =>
    rw [consecutiveGridProduct_append,consecutiveGridProduct_append,consecutiveGridProduct_cons,
      consecutiveGridProduct_snoc]
    have h₀ : Fin.append z y 0 = z 0 := Fin.append_left z y 0
    have hz : (Fin.snoc z (y 0) : Fin (m+1+1) → X) 0 = z 0 := by rw [Fin.snoc_apply_zero]
    rw [h₀,hz]
    ac_rfl

/-- A product density factors into a marginal density and a conditional
kernel when the latter has the given section density almost everywhere
under the marginal. -/
theorem withDensity_prod_eq_compProd_of_ae_sections {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → ℝ≥0∞) (g : X × Y → ℝ≥0∞) (mf : Measurable f) (mg : Measurable g)
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : ∀ᵐ x ∂μ.withDensity f, K x = ν.withDensity (fun y ↦ g (x,y))) :
    (μ.prod ν).withDensity (fun p ↦ f p.1 * g p) = (μ.withDensity f).compProd K := by
  apply Measure.ext_of_lintegral
  intro φ mφ
  have mI : Measurable fun p : X × Y ↦ g p * φ p := mg.mul mφ
  have mFG : Measurable (fun p : X × Y ↦ f p.1 * g p) := (mf.comp measurable_fst).mul mg
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ mFG mφ,
    Measure.lintegral_compProd mφ]
  calc
    (∫⁻ p, f p.1 * g p * φ p ∂μ.prod ν) =
        ∫⁻ p, f p.1 * (g p * φ p) ∂μ.prod ν := by simp only [mul_assoc]
    _ = ∫⁻ x, ∫⁻ y, f x * (g (x,y) * φ (x,y)) ∂ν ∂μ := by
      exact lintegral_prod _ ((mf.comp measurable_fst).mul mI).aemeasurable
    _ = ∫⁻ x, f x * (∫⁻ y, g (x,y) * φ (x,y) ∂ν) ∂μ := by
      apply lintegral_congr fun x ↦ ?_
      exact lintegral_const_mul _ (mI.comp measurable_prodMk_left)
    _ = ∫⁻ x, ∫⁻ y, g (x,y) * φ (x,y) ∂ν ∂μ.withDensity f := by
      rw [lintegral_withDensity_eq_lintegral_mul _ mf (mI.lintegral_prod_right')]
      rfl
    _ = ∫⁻ x, ∫⁻ y, φ (x,y) ∂K x ∂μ.withDensity f := by
      apply lintegral_congr_ae
      filter_upwards [hK] with x hx
      have mgx : Measurable (fun y ↦ g (x,y)) := mg.comp measurable_prodMk_left
      have mφx : Measurable (fun y ↦ φ (x,y)) := mφ.comp measurable_prodMk_left
      rw [hx,lintegral_withDensity_eq_lintegral_mul _ mgx mφx]
      rfl

end HalfSpaceKPZ

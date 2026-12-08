import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite dyadic shell aggregation

The half-open shells give an exact disjoint partition at every finite
horizon. Their actual integrability and integral bounds aggregate by
finite induction for arbitrary measures.
-/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def dyadicShell (R : Ω → ℝ) (δ : ℝ) (i : ℕ) : Set Ω :=
  {x | δ*(2:ℝ)^i ≤ R x ∧ R x < δ*(2:ℝ)^(i+1)}

def dyadicAnnulus (R : Ω → ℝ) (δ : ℝ) (N : ℕ) : Set Ω :=
  {x | δ ≤ R x ∧ R x < δ*(2:ℝ)^N}

theorem measurableSet_dyadicShell {R : Ω → ℝ} (hR : Measurable R) (δ : ℝ) (i : ℕ) :
    MeasurableSet (dyadicShell R δ i) :=
  (measurableSet_le measurable_const hR).inter (measurableSet_lt hR measurable_const)

theorem measurableSet_dyadicAnnulus {R : Ω → ℝ} (hR : Measurable R) (δ : ℝ) (N : ℕ) :
    MeasurableSet (dyadicAnnulus R δ N) :=
  (measurableSet_le measurable_const hR).inter (measurableSet_lt hR measurable_const)

omit [MeasurableSpace Ω] in
@[simp] theorem dyadicAnnulus_zero (R : Ω → ℝ) (δ : ℝ) : dyadicAnnulus R δ 0=∅ := by
  ext x
  simp only [dyadicAnnulus,pow_zero,mul_one,mem_setOf_eq,mem_empty_iff_false,iff_false]
  exact fun h => h.2.not_ge h.1

omit [MeasurableSpace Ω] in
theorem dyadicAnnulus_succ (R : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    dyadicAnnulus R δ (N+1)=dyadicAnnulus R δ N ∪ dyadicShell R δ N := by
  have hPower : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hFloor : δ ≤ δ*(2:ℝ)^N := by nlinarith only [hPower,hδ]
  have hNonneg : 0 ≤ δ*(2:ℝ)^N := by positivity
  have hStep : δ*(2:ℝ)^N ≤ δ*(2:ℝ)^(N+1) := by
    rw [pow_succ]
    nlinarith only [hNonneg]
  ext x
  constructor
  · intro hx
    by_cases hNear : R x < δ*(2:ℝ)^N
    · exact Or.inl ⟨hx.1,hNear⟩
    · exact Or.inr ⟨le_of_not_gt hNear,hx.2⟩
  · intro hx
    rcases hx with hx|hx
    · exact ⟨hx.1,hx.2.trans_le hStep⟩
    · exact ⟨hFloor.trans hx.1,hx.2⟩

omit [MeasurableSpace Ω] in
theorem disjoint_dyadicAnnulus_shell (R : Ω → ℝ) (δ : ℝ) (N : ℕ) :
    Disjoint (dyadicAnnulus R δ N) (dyadicShell R δ N) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hx.2.not_ge hy.1

/-- The first `N` shell estimates give actual annular integrability and
the finite sum bound. The shell upper bound may be any real number. -/
theorem integrableOn_dyadicAnnulus_and_integral_le_mul (μ : Measure Ω)
    (R : Ω → ℝ) (hR : Measurable R) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    {f : Ω → ℝ} {C : ℝ}
    (hI : ∀ i < N,IntegrableOn f (dyadicShell R δ i) μ)
    (hB : ∀ i < N,(∫ x in dyadicShell R δ i,f x ∂μ) ≤ C) :
    IntegrableOn f (dyadicAnnulus R δ N) μ ∧
      (∫ x in dyadicAnnulus R δ N,f x ∂μ) ≤ (N:ℝ)*C := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨hPrev,hPrevB⟩ := ih (fun i hi => hI i (hi.trans (Nat.lt_succ_self N)))
      (fun i hi => hB i (hi.trans (Nat.lt_succ_self N)))
    have hLast := hI N (Nat.lt_succ_self N)
    have hLastB := hB N (Nat.lt_succ_self N)
    rw [dyadicAnnulus_succ R hδ N]
    refine ⟨hPrev.union hLast,?_⟩
    rw [setIntegral_union (disjoint_dyadicAnnulus_shell R δ N)
      (measurableSet_dyadicShell hR δ N) hPrev hLast,Nat.cast_add,Nat.cast_one]
    linarith only [hPrevB,hLastB]

end
end AggarwalHuang

import AggarwalHuang.HermiteMultiSliceDensity
import AggarwalHuang.HermiteSiteMarginal
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Positivity of the Hermite determinant at full occupancy

The determinant is invariant under permutations within each slice.
Thus the chamber density gives nonnegativity on the full product
space. Repeated sites at a time give a zero determinant.
-/

namespace AggarwalHuang

open Matrix MeasureTheory ProbabilityTheory SixVertexJams.Dyson

noncomputable section

private theorem chamberHeatDensity_nonneg_of_strict {n : ℕ} {v : ℝ} (hv : 0 < v)
    {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) :
    0 ≤ chamberHeatDensity v x y := by
  exact mul_nonneg (normalizedHeatKernel_pos_of_monotone hv hx hy).le (sq_nonneg _)

theorem multiSliceHermite_det_nonneg {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) (x : Fin (m+1) → Fin n → ℝ) :
    0 ≤ (multiSliceHermiteMatrix t x).det := by
  by_cases h : ∀ i, Function.Injective (x i)
  · let y := fun i => x i ∘ Tuple.sort (x i)
    have hY (i : Fin (m+1)) : StrictMono (y i) :=
      (Tuple.monotone_sort (x i)).strictMono_of_injective
        ((h i).comp (Tuple.sort (x i)).injective)
    let e : Equiv.Perm (Fin (m+1) × Fin n) :=
      Equiv.prodCongrRight (fun i => Tuple.sort (x i))
    have hM : (multiSliceHermiteMatrix t x).submatrix e e = multiSliceHermiteMatrix t y := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [multiSliceHermiteMatrix,e,y]
    rw [← Matrix.det_submatrix_equiv_self e (multiSliceHermiteMatrix t x),hM]
    have hG : 0 < (∏ i : Fin (m+1), ∏ j : Fin n, heatDensity 1 (y i j)) := by
      unfold heatDensity
      exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
    apply nonneg_of_mul_nonneg_right _ hG
    rw [← multiSliceHermite_jointDensity ht hY]
    apply mul_nonneg (chamberHeatDensity_nonneg_of_strict (by norm_num)
      (monotone_const) (hY 0).monotone)
    apply Finset.prod_nonneg
    intro i _
    have hρ : Real.exp (t i.castSucc-t i.succ) < 1 :=
      Real.exp_lt_one_iff.mpr (sub_neg.mpr (ht (Fin.castSucc_lt_succ (i := i))))
    have hρ0 := Real.exp_pos (t i.castSucc-t i.succ)
    have hv : 0 < 1-Real.exp (t i.castSucc-t i.succ)^2 := by
      nlinarith only [hρ,hρ0,mul_pos hρ0 (sub_pos.mpr hρ)]
    apply chamberHeatDensity_nonneg_of_strict hv
    · exact fun a b hab => mul_le_mul_of_nonneg_left ((hY i.castSucc).monotone hab) hρ0.le
    · exact (hY i.succ).monotone
  · simp only [Function.Injective] at h
    push_neg at h
    obtain ⟨i,a,b,hab,he⟩ := h
    have hz : (multiSliceHermiteMatrix t x).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := (i,a)) (j := (i,b))
        (fun h => he (congrArg Prod.snd h))
      funext j
      simp [multiSliceHermiteMatrix,hab]
    rw [hz]

/-- A list of sites with exactly `n` entries per slice has
nonnegative extended Hermite determinant in every labelling. -/
theorem hermiteSiteDet_nonneg_of_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (τ : ι → Fin (m+1)) (hτ : ∀ i, siteCount (t ∘ τ) (t i) = n) (x : ι → ℝ) :
    0 ≤ hermiteSiteDet n (t ∘ τ) x := by
  let eFiber (i : Fin (m+1)) : Fin n ≃ {k : ι // τ k = i} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_subtype]
      symm
      simpa [siteCount,Function.comp_def,ht.injective.eq_iff] using hτ i)
  let e : Fin (m+1) × Fin n ≃ ι :=
    (Equiv.sigmaEquivProd (Fin (m+1)) (Fin n)).symm.trans
      ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv τ))
  have he (i : Fin (m+1) × Fin n) : τ (e i) = i.1 :=
    (eFiber i.1 i.2).property
  let y := fun (i : Fin (m+1)) (j : Fin n) => x (e (i,j))
  have h := hermiteSiteDet_reindex e n (t ∘ τ) x
  rw [← h]
  have hT : (t ∘ τ) ∘ e = fun (i : Fin (m+1) × Fin n) => t i.1 :=
    funext fun i => congrArg t (he i)
  rw [hT]
  exact multiSliceHermite_det_nonneg ht y

/-- Full occupancy gives the exact product-Gaussian marginal with
the correct multiplicity at each deleted site. -/
theorem hermiteSiteDet_full_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n q : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (τ : ι → Fin (m+1)) (η : Fin q → Fin (m+1))
    (hFull : ∀ i, siteCount (t ∘ τ) (t i)+siteCount (t ∘ η) (t i) = n)
    (x : ι → ℝ) :
    let F := fun y => hermiteSiteDet n (t ∘ Sum.elim τ η) (Sum.elim x y)
    let μ := Measure.pi fun _ : Fin q => gaussianReal 0 1
    Integrable F μ ∧ (∫ y, F y ∂μ) =
      (∏ i : Fin q, ((n:ℝ) - (siteCount (t ∘ τ) (t (η i)):ℝ) -
        ((Finset.univ.filter fun j : Fin q => i < j ∧ t (η j) = t (η i)).card:ℝ))) *
      hermiteSiteDet n (t ∘ τ) x := by
  have hE : t ∘ Sum.elim τ η = Sum.elim (t ∘ τ) (t ∘ η) := by
    funext i
    cases i <;> rfl
  have hCount (u : ℝ) : siteCount (t ∘ τ) u+siteCount (t ∘ η) u ≤ n := by
    by_cases hU : ∃ i, t i = u
    · obtain ⟨i,rfl⟩ := hU
      exact (hFull i).le
    · have hn (i : Fin (m+1)) : t i ≠ u := fun hi => hU ⟨i,hi⟩
      simp [siteCount,hn]
  have hPos (y : Fin q → ℝ) : 0 ≤
      hermiteSiteDet n (Sum.elim (t ∘ τ) (t ∘ η)) (Sum.elim x y) := by
    rw [← hE]
    apply hermiteSiteDet_nonneg_of_full ht
    intro i
    rw [hE,siteCount_sum]
    exact hFull i
  rw [hE]
  exact hermiteSiteDet_marginal n (t ∘ τ) x (t ∘ η) hCount hPos

end

end AggarwalHuang

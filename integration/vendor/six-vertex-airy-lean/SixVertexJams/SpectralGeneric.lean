import SixVertexJams.IzerginNumerator
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Matrix

open scoped BigOperators
open Set

namespace SixVertexJams.Inhomogeneous

noncomputable section

/-- Distinct row and column shifts modulo the zeros of the spectral sine,
with no frozen cell. -/
structure Regular {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) : Prop where
  rows : ∀ i j, i ≠ j → Spectral.sine P.regime (xi i - xi j) ≠ 0
  columns : ∀ i j, i ≠ j → Spectral.sine P.regime (zeta i - zeta j) ≠ 0
  noFreeze : ∀ i j, P.aAt (xi i + zeta j) ≠ 0

theorem spectralSine_zeros_countable (r : Spectral.Regime) :
    {x : ℝ | Spectral.sine r x = 0}.Countable := by
  cases r
  · simpa only [Spectral.sine, Real.sinh_eq_zero, Set.setOf_eq_eq_singleton] using
      (Set.countable_singleton (0 : ℝ))
  · simpa only [Spectral.sine, id_eq, Set.setOf_eq_eq_singleton] using
      (Set.countable_singleton (0 : ℝ))
  · have hs : {x : ℝ | Spectral.sine .disordered x = 0} =
        Set.range (fun n : ℤ => (n : ℝ) * Real.pi) := by
      ext x
      exact Real.sin_eq_zero_iff
    rw [hs]
    exact Set.countable_range _

private theorem dense_compl_countable_real {s : Set ℝ} (hs : s.Countable) : Dense sᶜ := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hInterval : ¬ (Set.Ioo (x - ε) (x + ε)).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  obtain ⟨y, hy, hyNot⟩ := Set.not_subset.mp (fun h => hInterval (hs.mono h))
  refine ⟨y, hyNot, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hLo : x - ε < y := hy.1
  have hHi : y < x + ε := hy.2
  constructor <;> linarith

private theorem affine_injective (constant slope : ℝ) (hs : slope ≠ 0) :
    Function.Injective (fun t : ℝ => constant + slope * t) := by
  intro t u h
  exact mul_left_cancel₀ hs (add_left_cancel h)

private theorem bad_parameters_countable {I : Type*} [Countable I] (r : Spectral.Regime)
    (f : I → ℝ → ℝ) (h : ∀ i, Function.Injective (f i)) :
    {t : ℝ | ¬ ∀ i, Spectral.sine r (f i t) ≠ 0}.Countable := by
  have hc : (⋃ i, f i ⁻¹' {x : ℝ | Spectral.sine r x = 0}).Countable :=
    Set.countable_iUnion fun i => (spectralSine_zeros_countable r).preimage (h i)
  apply hc.mono
  intro t ht
  obtain ⟨i, hi⟩ := not_forall.mp ht
  exact Set.mem_iUnion.mpr ⟨i, not_ne_iff.mp hi⟩

private def slope {N : ℕ} (i : Fin N) : ℝ := (i.val : ℝ) + 1

private theorem slope_injective {N : ℕ} : Function.Injective (@slope N) := by
  intro i j h
  have hv : (i.val : ℝ) = j.val := add_right_cancel h
  exact Fin.ext (by exact_mod_cast hv)

private theorem slope_pos {N : ℕ} (i : Fin N) : 0 < slope i := by
  unfold slope
  positivity

private def perturb {N : ℕ} (xi : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  xi i + slope i * t

private theorem pair_difference_injective {N : ℕ} (xi : Fin N → ℝ)
    {i j : Fin N} (h : i ≠ j) :
    Function.Injective (fun t : ℝ => perturb xi t i - perturb xi t j) := by
  have hEq : (fun t : ℝ => perturb xi t i - perturb xi t j) =
      (fun t => (xi i - xi j) + (slope i - slope j) * t) := by
    funext t
    unfold perturb
    ring
  rw [hEq]
  exact affine_injective _ _ (sub_ne_zero.mpr (slope_injective.ne h))

private theorem shifted_cell_injective {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin N → ℝ) (i j : Fin N) :
    Function.Injective (fun t : ℝ => P.gammaMinus - (perturb xi t i + perturb zeta t j)) := by
  have hEq : (fun t : ℝ => P.gammaMinus - (perturb xi t i + perturb zeta t j)) =
      (fun t => (P.gammaMinus - (xi i + zeta j)) + (-(slope i + slope j)) * t) := by
    funext t
    unfold perturb
    ring
  rw [hEq]
  exact affine_injective _ _ (neg_ne_zero.mpr (ne_of_gt (add_pos (slope_pos i) (slope_pos j))))

private abbrev DistinctPair (N : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2}

private theorem bad_difference_countable {N : ℕ} (r : Spectral.Regime) (xi : Fin N → ℝ) :
    {t : ℝ | ¬ ∀ i j, i ≠ j → Spectral.sine r (perturb xi t i - perturb xi t j) ≠ 0}.Countable := by
  have hc := bad_parameters_countable r
    (fun (p : DistinctPair N) t => perturb xi t p.val.1 - perturb xi t p.val.2)
    (fun p => pair_difference_injective xi p.property)
  apply hc.mono
  intro t ht h
  exact ht fun i j hij => h ⟨(i, j), hij⟩

private theorem bad_cell_countable {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) :
    {t : ℝ | ¬ ∀ i j, P.aAt (perturb xi t i + perturb zeta t j) ≠ 0}.Countable := by
  have hc := bad_parameters_countable P.regime
    (fun (p : Fin N × Fin N) t => P.gammaMinus - (perturb xi t p.1 + perturb zeta t p.2))
    (fun p => shifted_cell_injective P xi zeta p.1 p.2)
  apply hc.mono
  intro t ht h
  exact ht fun i j => h (i, j)

private theorem bad_regular_countable {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) :
    {t : ℝ | ¬ Regular P (perturb xi t) (perturb zeta t)}.Countable := by
  have hRows := bad_difference_countable P.regime xi
  have hCols := bad_difference_countable P.regime zeta
  have hCells := bad_cell_countable P xi zeta
  apply ((hRows.union hCols).union hCells).mono
  intro t ht
  by_contra hn
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
  exact ht ⟨hn.1.1, hn.1.2, hn.2⟩

/-- Regular shift pairs are dense. Every base pair lies on an affine
perturbation line with only countably many excluded parameters. -/
theorem regular_dense (P : Spectral.Parameters) (N : ℕ) :
    Dense {p : (Fin N → ℝ) × (Fin N → ℝ) | Regular P p.1 p.2} := by
  rintro ⟨xi, zeta⟩
  let f : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun t => (perturb xi t, perturb zeta t)
  have hc : Continuous f := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact continuous_const.add (continuous_const.mul continuous_id)
    · apply continuous_pi
      intro i
      exact continuous_const.add (continuous_const.mul continuous_id)
  have hd : Dense {t : ℝ | Regular P (perturb xi t) (perturb zeta t)} := by
    simpa only [Set.compl_setOf, not_not] using
      dense_compl_countable_real (bad_regular_countable P xi zeta)
  have h₀ := mem_closure_image hc.continuousAt (hd 0)
  have hEq : f 0 = (xi, zeta) := by
    apply Prod.ext <;> funext i <;> simp [f, perturb]
  rw [← hEq]
  exact closure_mono (by
    rintro p ⟨t, ht, rfl⟩
    exact ht) h₀

theorem continuous_spectralSine (r : Spectral.Regime) : Continuous (Spectral.sine r) :=
  continuous_iff_continuousAt.mpr fun x => (Spectral.hasDerivAt_sine r x).continuousAt

private theorem continuous_aAt (P : Spectral.Parameters) : Continuous P.aAt :=
  (continuous_spectralSine P.regime).comp (continuous_const.sub continuous_id)

private theorem continuous_bAt (P : Spectral.Parameters) : Continuous P.bAt :=
  (continuous_spectralSine P.regime).comp (continuous_const.add continuous_id)

private theorem continuous_spectralWeight (P : Spectral.Parameters) (o : Occupation) :
    Continuous (fun u => Deletion.spectralWeight P u o) := by
  unfold Deletion.spectralWeight
  split_ifs
  · exact continuous_aAt P
  · exact continuous_bAt P
  · exact continuous_const

private theorem continuous_shift_sum {N : ℕ} (i j : Fin N) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 i + p.2 j) :=
  ((continuous_apply i).comp continuous_fst).add ((continuous_apply j).comp continuous_snd)

theorem continuous_partition (P : Spectral.Parameters) (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => partition P p.1 p.2) := by
  unfold partition weight
  refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ =>
    continuous_finsetProd _ fun j _ => ?_
  exact (continuous_spectralWeight P (σ.val.occupation i j)).comp (continuous_shift_sum i j)

theorem continuous_numerator (P : Spectral.Parameters) (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => numerator P p.1 p.2) := by
  unfold numerator
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [clearedMatrix, Matrix.of_apply]
  apply Continuous.mul continuous_const
  have h (k : Fin N) : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      P.aAt (p.1 i + p.2 k) * P.bAt (p.1 i + p.2 k)) :=
    ((continuous_aAt P).mul (continuous_bAt P)).comp (continuous_shift_sum i k)
  change Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
    ∏ k ∈ Finset.univ.erase j, cellProduct P (p.1 i + p.2 k))
  exact continuous_finsetProd (Finset.univ.erase j) fun k _ => h k

theorem continuous_vandermonde (regime : Spectral.Regime) (N : ℕ) :
    Continuous (vandermonde regime : (Fin N → ℝ) → ℝ) := by
  unfold vandermonde
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact (continuous_spectralSine regime).comp ((continuous_apply j).sub (continuous_apply i))
  · simp only [if_neg hij]
    exact continuous_const

theorem continuous_denominator (P : Spectral.Parameters) (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => denominator P p.1 p.2) := by
  unfold denominator
  exact ((continuous_vandermonde P.regime N).comp continuous_fst).mul
    ((continuous_vandermonde P.regime N).comp continuous_snd)

/-- The cross-multiplied identity extends from regular shifts to arbitrary
shifts since both sides are continuous. -/
theorem numerator_eq_denominator_mul_partition_of_regular {N : ℕ} (P : Spectral.Parameters)
    (h : ∀ xi zeta : Fin N → ℝ, Regular P xi zeta →
      numerator P xi zeta = denominator P xi zeta * partition P xi zeta)
    (xi zeta : Fin N → ℝ) :
    numerator P xi zeta = denominator P xi zeta * partition P xi zeta := by
  exact congrFun (Continuous.ext_on (regular_dense P N) (continuous_numerator P N)
    ((continuous_denominator P N).mul (continuous_partition P N))
    (fun p hp => h p.1 p.2 hp)) (xi, zeta)


end

end SixVertexJams.Inhomogeneous

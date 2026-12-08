import SixVertexJams.Inhomogeneous
import Mathlib.LinearAlgebra.Vandermonde

open scoped BigOperators

namespace SixVertexJams.Inhomogeneous

noncomputable section

/-- The pair of spectral weights that clears a matrix entry. -/
def cellProduct (P : Spectral.Parameters) (x : ℝ) : ℝ := P.aAt x * P.bAt x

/-- Clear every denominator of the Izergin matrix within its own row. This
matrix remains defined when a cell product vanishes. -/
def clearedMatrix {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => P.c * ∏ k ∈ Finset.univ.erase j, cellProduct P (xi i + zeta k)

/-- Numerator of (2.28) as a determinant with no division. -/
def numerator {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) : ℝ :=
  (clearedMatrix P xi zeta).det

/-- On nonzero cell products, the cleared determinant agrees with the
usual prefactor times the determinant of the moment matrix. -/
theorem numerator_eq_prefactor_mul_det {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (h : ∀ i j, cellProduct P (xi i + zeta j) ≠ 0) :
    numerator P xi zeta =
      (∏ i : Fin N, ∏ j : Fin N, cellProduct P (xi i + zeta j)) *
        (Matrix.of fun i j => P.kernel (xi i + zeta j)).det := by
  let K : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => P.kernel (xi i + zeta j)
  let rowFactor (i : Fin N) := ∏ k : Fin N, cellProduct P (xi i + zeta k)
  have hClear : clearedMatrix P xi zeta = Matrix.of (fun i j => rowFactor i * K i j) := by
    ext i j
    change P.c * (∏ k ∈ Finset.univ.erase j, cellProduct P (xi i + zeta k)) =
      rowFactor i * (P.c / cellProduct P (xi i + zeta j))
    unfold rowFactor
    rw [← Finset.mul_prod_erase Finset.univ (fun k => cellProduct P (xi i + zeta k)) (Finset.mem_univ j)]
    field_simp [h i j]
  rw [numerator, hClear, Matrix.det_mul_column]

/-- Equal row shifts give a zero cleared determinant. -/
theorem numerator_eq_zero_of_row_eq {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (h : xi i = xi j) : numerator P xi zeta = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [clearedMatrix, h]

theorem numerator_permute_rows {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (sigma : Equiv.Perm (Fin N)) : numerator P (xi ∘ sigma) zeta =
      ((Equiv.Perm.sign sigma : ℤ) : ℝ) * numerator P xi zeta := by
  exact Matrix.det_permute sigma (clearedMatrix P xi zeta)

private theorem clearedMatrix_permute_columns {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (sigma : Equiv.Perm (Fin N)) :
    clearedMatrix P xi (zeta ∘ sigma) = (clearedMatrix P xi zeta).submatrix id sigma := by
  ext i j
  change P.c * (∏ k ∈ Finset.univ.erase j, cellProduct P (xi i + zeta (sigma k))) =
    P.c * (∏ k ∈ Finset.univ.erase (sigma j), cellProduct P (xi i + zeta k))
  congr 1
  exact Finset.prod_equiv sigma (fun k => by simp) (fun _ _ => rfl)

theorem numerator_permute_columns {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (sigma : Equiv.Perm (Fin N)) : numerator P xi (zeta ∘ sigma) =
      ((Equiv.Perm.sign sigma : ℤ) : ℝ) * numerator P xi zeta := by
  rw [numerator, clearedMatrix_permute_columns, Matrix.det_permute']
  rfl

/-- Equal column shifts give a zero cleared determinant. -/
theorem numerator_eq_zero_of_column_eq {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (h : zeta i = zeta j) : numerator P xi zeta = 0 := by
  let sigma := Equiv.swap i j
  have hFixed : zeta ∘ sigma = zeta := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [sigma, h]
    · by_cases hj : k = j
      · subst k
        simp [sigma, h]
      · simp [sigma, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hSign := numerator_permute_columns P xi zeta sigma
  rw [hFixed, show Equiv.Perm.sign sigma = -1 from Equiv.Perm.sign_swap hij] at hSign
  norm_num at hSign
  linarith

private theorem prod_erase_eq_prod_ite {ι : Type*} [DecidableEq ι] [Fintype ι]
    (f : ι → ℝ) (j : ι) :
    (∏ k ∈ Finset.univ.erase j, f k) = ∏ k, if k = j then 1 else f k := by
  have h := Finset.prod_erase_mul Finset.univ (fun k => if k = j then 1 else f k) (Finset.mem_univ j)
  simp only [if_true, mul_one] at h
  rw [← h]
  refine Finset.prod_congr rfl fun k hk => ?_
  exact (if_neg (Finset.ne_of_mem_erase hk)).symm

private theorem prod_erase_last {N : ℕ} (f : Fin (N + 1) → ℝ) :
    (∏ k ∈ Finset.univ.erase (Fin.last N), f k) = ∏ k : Fin N, f k.castSucc := by
  rw [prod_erase_eq_prod_ite, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, if_false, if_true, mul_one]

private theorem prod_erase_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) (j : Fin N) :
    (∏ k ∈ Finset.univ.erase j.castSucc, f k) =
      (∏ k ∈ Finset.univ.erase j, f k.castSucc) * f (Fin.last N) := by
  simp only [prod_erase_eq_prod_ite]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_inj, Ne.symm (Fin.castSucc_ne_last j), if_false]

private theorem clearedMatrix_southeast_minor {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin (N + 1) → ℝ) :
    (clearedMatrix P xi zeta).submatrix Fin.succ Fin.castSucc =
      Matrix.of (fun i j : Fin N => cellProduct P (xi i.succ + zeta (Fin.last N)) *
        clearedMatrix P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc) i j) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, clearedMatrix, prod_erase_castSucc]
  ring

/-- The cleared determinant freezes by a single cofactor at the southeast
corner. The cofactor sign here is the sign of the last column in row zero. -/
theorem numerator_freezing_cofactor {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin (N + 1) → ℝ)
    (hf : xi 0 + zeta (Fin.last N) = P.gammaMinus) :
    numerator P xi zeta =
      (-1 : ℝ) ^ N * (P.c * ∏ c : Fin N, cellProduct P (xi 0 + zeta c.castSucc)) *
        ((∏ r : Fin N, cellProduct P (xi r.succ + zeta (Fin.last N))) *
          numerator P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc)) := by
  have hZero : cellProduct P (xi 0 + zeta (Fin.last N)) = 0 := by
    simp [hf, cellProduct, Spectral.Parameters.aAt]
  unfold numerator
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last N)]
  · simp only [Fin.val_last, Fin.succAbove_last]
    rw [clearedMatrix_southeast_minor, Matrix.det_mul_column]
    simp only [clearedMatrix, Matrix.of_apply, prod_erase_last]
  · intro j _ hj
    have hErased : Fin.last N ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩
    have hProd : (∏ k ∈ Finset.univ.erase j, cellProduct P (xi 0 + zeta k)) = 0 :=
      Finset.prod_eq_zero hErased hZero
    simp [clearedMatrix, hProd]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Spectral Vandermonde with the orientation of (2.28). -/
def vandermonde {N : ℕ} (regime : Spectral.Regime) (shift : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N, if i < j then Spectral.sine regime (shift j - shift i) else 1

theorem vandermonde_eq_projectiveDet {N : ℕ} (regime : Spectral.Regime) (shift : Fin N → ℝ) :
    vandermonde regime shift =
      (Matrix.projVandermonde (Spectral.sine regime ∘ shift) (Spectral.cosine regime ∘ shift)).det := by
  rw [vandermonde, Matrix.det_projVandermonde]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  have h : (Finset.univ.filter (i < ·)) = Finset.Ioi i := by ext j; simp
  rw [h]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Spectral.sine_sub, Function.comp_apply]
  ring

/-- The spectral Vandermonde alternates under a permutation. This applies
also at zero or repeated cell products. -/
theorem vandermonde_permute {N : ℕ} (regime : Spectral.Regime) (shift : Fin N → ℝ)
    (sigma : Equiv.Perm (Fin N)) :
    vandermonde regime (shift ∘ sigma) = ((Equiv.Perm.sign sigma : ℤ) : ℝ) * vandermonde regime shift := by
  simp only [vandermonde_eq_projectiveDet]
  have h : Matrix.projVandermonde (Spectral.sine regime ∘ (shift ∘ sigma))
        (Spectral.cosine regime ∘ (shift ∘ sigma)) =
      (Matrix.projVandermonde (Spectral.sine regime ∘ shift) (Spectral.cosine regime ∘ shift)).submatrix
        sigma id := by
    ext i j
    simp only [Matrix.projVandermonde_apply, Function.comp_apply, Matrix.submatrix_apply, id_eq]
  rw [h, Matrix.det_permute]

theorem vandermonde_eq_zero_of_shift_eq {N : ℕ} (regime : Spectral.Regime) (shift : Fin N → ℝ)
    {i j : Fin N} (hn : i ≠ j) (heq : shift i = shift j) : vandermonde regime shift = 0 := by
  rw [vandermonde_eq_projectiveDet]
  apply Matrix.det_zero_of_row_eq hn
  funext k
  simp only [Matrix.projVandermonde_apply, Function.comp_apply, heq]

theorem vandermonde_first {N : ℕ} (regime : Spectral.Regime) (shift : Fin (N + 1) → ℝ) :
    vandermonde regime shift =
      (∏ r : Fin N, Spectral.sine regime (shift r.succ - shift 0)) *
        vandermonde regime (fun r : Fin N => shift r.succ) := by
  unfold vandermonde
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp

theorem vandermonde_last {N : ℕ} (regime : Spectral.Regime) (shift : Fin (N + 1) → ℝ) :
    vandermonde regime shift =
      vandermonde regime (fun c : Fin N => shift c.castSucc) *
        (∏ c : Fin N, Spectral.sine regime (shift (Fin.last N) - shift c.castSucc)) := by
  unfold vandermonde
  rw [Fin.prod_univ_castSucc]
  have hLast : (∏ j : Fin (N + 1), if Fin.last N < j then
      Spectral.sine regime (shift j - shift (Fin.last N)) else 1) = 1 := by
    simp [not_lt_of_ge (Fin.le_last _)]
  rw [hLast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp

/-- Denominator of the Izergin determinant. -/
def denominator {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) : ℝ :=
  vandermonde P.regime xi * vandermonde P.regime zeta

/-- Simultaneous alternation of numerator and denominator cancels under
row relabeling, in cross-multiplied form. -/
theorem numerator_cross_permute_rows {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (sigma : Equiv.Perm (Fin N)) :
    numerator P (xi ∘ sigma) zeta * denominator P xi zeta =
      numerator P xi zeta * denominator P (xi ∘ sigma) zeta := by
  rw [numerator_permute_rows]
  unfold denominator
  rw [vandermonde_permute]
  ring

theorem numerator_cross_permute_columns {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (sigma : Equiv.Perm (Fin N)) :
    numerator P xi (zeta ∘ sigma) * denominator P xi zeta =
      numerator P xi zeta * denominator P xi (zeta ∘ sigma) := by
  rw [numerator_permute_columns]
  unfold denominator
  rw [vandermonde_permute]
  ring

/-- Under southeast freezing, the cofactor sign cancels the sign of the
row strip's `a` factors. The remaining `b` factors are those of the
configuration freezing factor. -/
theorem numerator_freezing_southeast {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin (N + 1) → ℝ)
    (hf : xi 0 + zeta (Fin.last N) = P.gammaMinus) :
    numerator P xi zeta = freezeFactor P xi zeta *
      (∏ r : Fin N, Spectral.sine P.regime (xi r.succ - xi 0)) *
      (∏ c : Fin N, Spectral.sine P.regime (zeta (Fin.last N) - zeta c.castSucc)) *
      numerator P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc) := by
  have hBottom (c : Fin N) : P.aAt (xi 0 + zeta c.castSucc) =
      Spectral.sine P.regime (zeta (Fin.last N) - zeta c.castSucc) := by
    rw [Spectral.Parameters.aAt, show P.gammaMinus - (xi 0 + zeta c.castSucc) =
      zeta (Fin.last N) - zeta c.castSucc by linarith only [hf]]
  have hRight (r : Fin N) : P.aAt (xi r.succ + zeta (Fin.last N)) =
      -Spectral.sine P.regime (xi r.succ - xi 0) := by
    rw [Spectral.Parameters.aAt, show P.gammaMinus - (xi r.succ + zeta (Fin.last N)) =
      -(xi r.succ - xi 0) by linarith only [hf], Spectral.sine_neg]
  have hCofactor := numerator_freezing_cofactor P xi zeta hf
  simp only [cellProduct, hBottom, hRight, Finset.prod_mul_distrib, Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin] at hCofactor
  have hSign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  rw [hCofactor]
  calc
    _ = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * (freezeFactor P xi zeta *
          (∏ r : Fin N, Spectral.sine P.regime (xi r.succ - xi 0)) *
          (∏ c : Fin N, Spectral.sine P.regime (zeta (Fin.last N) - zeta c.castSucc)) *
          numerator P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc)) := by
      unfold freezeFactor
      ring
    _ = _ := by rw [hSign, one_mul]

/-- The cleared determinant obeys the partition freezing recurrence after
cross multiplication by the two Vandermondes. -/
theorem numerator_freezing_cross {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin (N + 1) → ℝ)
    (hf : xi 0 + zeta (Fin.last N) = P.gammaMinus) :
    numerator P xi zeta * denominator P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc) =
      freezeFactor P xi zeta * denominator P xi zeta *
        numerator P (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc) := by
  rw [numerator_freezing_southeast P xi zeta hf]
  unfold denominator
  rw [vandermonde_first P.regime xi, vandermonde_last P.regime zeta]
  ring

/-- If the smaller lattice satisfies the cross-multiplied determinant
identity, the larger lattice satisfies it at the southeast freezing value.
No nonvanishing assumption is needed on either grid. -/
theorem partition_izergin_freezing_southeast {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin (N + 1) → ℝ) (hf : xi 0 + zeta (Fin.last N) = P.gammaMinus)
    (hSmall : ∀ u v : Fin N → ℝ, partition P u v * denominator P u v = numerator P u v) :
    partition P xi zeta * denominator P xi zeta = numerator P xi zeta := by
  rw [partition_freezing_southeast P xi zeta hf, numerator_freezing_southeast P xi zeta hf,
    ← hSmall (fun r : Fin N => xi r.succ) (fun c => zeta c.castSucc)]
  unfold denominator
  rw [vandermonde_first P.regime xi, vandermonde_last P.regime zeta]
  ring

/-- The cross-multiplied identity is transported by a column permutation
whenever the partition function is invariant under that permutation. -/
theorem partition_izergin_of_permute_columns {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin N → ℝ) (sigma : Equiv.Perm (Fin N))
    (hSym : partition P xi (zeta ∘ sigma) = partition P xi zeta)
    (hEq : partition P xi (zeta ∘ sigma) * denominator P xi (zeta ∘ sigma) = numerator P xi (zeta ∘ sigma)) :
    partition P xi zeta * denominator P xi zeta = numerator P xi zeta := by
  let sign : ℝ := ((Equiv.Perm.sign sigma : ℤ) : ℝ)
  have hSign : sign ≠ 0 := by
    dsimp [sign]
    exact_mod_cast Units.ne_zero (Equiv.Perm.sign sigma)
  have hDen : denominator P xi (zeta ∘ sigma) = sign * denominator P xi zeta := by
    unfold denominator
    rw [vandermonde_permute]
    unfold sign
    ring
  have hNum : numerator P xi (zeta ∘ sigma) = sign * numerator P xi zeta :=
    numerator_permute_columns P xi zeta sigma
  rw [hSym, hDen, hNum] at hEq
  apply mul_left_cancel₀ hSign
  rwa [mul_left_comm]

/-- The freezing-value interpolation identity for an arbitrary column. The
only partition-symmetry input is the indicated column swap. -/
theorem partition_izergin_freezing_column {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (hf : xi 0 + zeta j = P.gammaMinus)
    (hSmall : ∀ u v : Fin N → ℝ, partition P u v * denominator P u v = numerator P u v)
    (hSym : partition P xi (zeta ∘ Equiv.swap (Fin.last N) j) = partition P xi zeta) :
    partition P xi zeta * denominator P xi zeta = numerator P xi zeta := by
  refine partition_izergin_of_permute_columns P xi zeta (Equiv.swap (Fin.last N) j) hSym ?_
  exact partition_izergin_freezing_southeast P xi (zeta ∘ Equiv.swap (Fin.last N) j)
    (by simpa using hf) hSmall

end

end SixVertexJams.Inhomogeneous

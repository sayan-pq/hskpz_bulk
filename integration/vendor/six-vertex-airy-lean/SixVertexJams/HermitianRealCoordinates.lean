import SixVertexJams.HermitianRadialSpectrum

/-!
# Independent Euclidean coordinates of a Hermitian matrix
-/

namespace SixVertexJams.Dyson

open Set Matrix Complex
open scoped ComplexConjugate BigOperators

noncomputable section

abbrev UpperPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Diagonal coordinates followed by real and imaginary coordinates above the diagonal. -/
abbrev HermitianCoordinate (n : ℕ) := Fin n ⊕ (UpperPair n × Bool)

def upperHemCoords {n : ℕ} (z : HermitianCoordinate n → ℝ) (i j : Fin n)
    (h : i < j) : ℂ :=
  ((z (.inr (⟨(i, j), h⟩, false)) : ℂ) +
    Complex.I * (z (.inr (⟨(i, j), h⟩, true)) : ℂ)) / (Real.sqrt 2 : ℝ)

/-- Coordinates normalized such that trace of the square is their Euclidean squared norm. -/
def hermitianOfCoordinates {n : ℕ} (z : HermitianCoordinate n → ℝ) : HermitianMatrix (Fin n) :=
  ⟨fun i j => if h : i < j then upperHemCoords z i j h else
      if h : j < i then conj (upperHemCoords z j i h) else (z (.inl i) : ℂ), by
    apply IsHermitian.ext_iff.mpr
    intro i j
    rcases lt_trichotomy i j with hij | hij | hji
    · simp [hij, not_lt.mpr hij.le]
    · subst j
      simp
    · simp [hji, not_lt.mpr hji.le]⟩

def diagonalHermitianCoordinates {n : ℕ} (x : Fin n → ℝ) : HermitianCoordinate n → ℝ :=
  Sum.elim x (fun _ => 0)

theorem hermitianOfCoordinates_diagonal {n : ℕ} (x : Fin n → ℝ) :
    (hermitianOfCoordinates (diagonalHermitianCoordinates x)).val = diagonal (fun i => (x i : ℂ)) := by
  ext i j
  change (if h : i < j then upperHemCoords (diagonalHermitianCoordinates x) i j h else
      if h : j < i then conj (upperHemCoords (diagonalHermitianCoordinates x) j i h) else (x i : ℂ)) = _
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [hij, hij.ne, upperHemCoords, diagonalHermitianCoordinates]
  · subst j
    simp
  · simp [hji, hji.ne.symm, not_lt.mpr hji.le, upperHemCoords, diagonalHermitianCoordinates]

/-- Coordinate reconstruction for a Hermitian matrix. -/
def coordinatesOfHermitian {n : ℕ} (A : HermitianMatrix (Fin n)) : HermitianCoordinate n → ℝ
  | .inl i => (A.val i i).re
  | .inr (ij, imaginary) => Real.sqrt 2 *
      if imaginary then (A.val ij.val.1 ij.val.2).im else (A.val ij.val.1 ij.val.2).re

theorem coordinatesOfHermitian_hermitianOfCoordinates {n : ℕ} (z : HermitianCoordinate n → ℝ) :
    coordinatesOfHermitian (hermitianOfCoordinates z) = z := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  funext k
  cases k with
  | inl i => simp [coordinatesOfHermitian, hermitianOfCoordinates]
  | inr k =>
    obtain ⟨ij, imaginary⟩ := k
    have h := ij.property
    cases imaginary <;>
      simp [coordinatesOfHermitian, hermitianOfCoordinates, upperHemCoords, h, Complex.div_ofReal_re,
        Complex.div_ofReal_im, mul_div_cancel₀, hs]

theorem hermitianOfCoordinates_coordinatesOfHermitian {n : ℕ} (A : HermitianMatrix (Fin n)) :
    hermitianOfCoordinates (coordinatesOfHermitian A) = A := by
  apply Subtype.ext
  ext i j
  change (if h : i < j then upperHemCoords (coordinatesOfHermitian A) i j h else
      if h : j < i then conj (upperHemCoords (coordinatesOfHermitian A) j i h) else
        ((A.val i i).re : ℂ)) = A.val i j
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hUpper (i j : Fin n) (h : i < j) :
      upperHemCoords (coordinatesOfHermitian A) i j h = A.val i j := by
    apply Complex.ext <;>
      simp [upperHemCoords, coordinatesOfHermitian, Complex.div_ofReal_re, Complex.div_ofReal_im, hs]
  rcases lt_trichotomy i j with hij | hij | hji
  · rw [dif_pos hij, hUpper]
  · subst j
    simp only [lt_irrefl, dite_false]
    have ha := A.property.apply i i
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im ha
      change -(A.val i i).im = (A.val i i).im at h
      simp only [Complex.ofReal_im]
      linarith
  · rw [dif_neg (not_lt.mpr hji.le), dif_pos hji, hUpper]
    exact A.property.apply i j

/-- Separate two indices and their complement for a block computation. -/
def eigenPairIndexEquiv {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Fin 2 ⊕ {k : Fin n // k ≠ i ∧ k ≠ j} ≃ Fin n := by
  let f : Fin 2 ⊕ {k : Fin n // k ≠ i ∧ k ≠ j} → Fin n :=
    Sum.elim (fun k => if k = 0 then i else j) Subtype.val
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    rcases u with k | k <;> rcases v with l | l
    · fin_cases k <;> fin_cases l
      · rfl
      · exact (hij (by simpa [f] using h)).elim
      · exact (hij (by simpa [f] using h.symm)).elim
      · rfl
    · fin_cases k
      · exact (l.property.1 (by simpa [f] using h.symm)).elim
      · exact (l.property.2 (by simpa [f] using h.symm)).elim
    · fin_cases l
      · exact (k.property.1 (by simpa [f] using h)).elim
      · exact (k.property.2 (by simpa [f] using h)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro k
    by_cases hi : k = i
    · exact ⟨Sum.inl 0, by simpa [f] using hi.symm⟩
    · by_cases hj : k = j
      · exact ⟨Sum.inl 1, by simpa [f] using hj.symm⟩
      · exact ⟨Sum.inr ⟨k, hi, hj⟩, rfl⟩

@[simp] theorem eigenPairIndexEquiv_inl_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    eigenPairIndexEquiv i j hij (.inl 0) = i := rfl

@[simp] theorem eigenPairIndexEquiv_inl_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    eigenPairIndexEquiv i j hij (.inl 1) = j := rfl

@[simp] theorem eigenPairIndexEquiv_inr {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (k : {k : Fin n // k ≠ i ∧ k ≠ j}) :
    eigenPairIndexEquiv i j hij (.inr k) = k.val := rfl

/-- Vary just the selected real coordinate by the parameter. -/
def varyRealCoordinate {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (k : ι) (h : ℝ) : ι → ℝ :=
  fun l => z l + if l = k then h else 0

theorem hermitianOfCoordinates_vary_diagonal {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (h : ℝ) :
    (hermitianOfCoordinates (varyRealCoordinate (diagonalHermitianCoordinates x) (.inl i) h)).val =
      diagonal (fun j => (varyRealCoordinate x i h j : ℂ)) := by
  have hz : varyRealCoordinate (diagonalHermitianCoordinates x) (.inl i) h =
      diagonalHermitianCoordinates (varyRealCoordinate x i h) := by
    funext k
    cases k <;> simp [varyRealCoordinate, diagonalHermitianCoordinates]
  rw [hz, hermitianOfCoordinates_diagonal]

private theorem upperHemCoords_vary_offDiagonal {n : ℕ} (x : Fin n → ℝ)
    (ij ab : UpperPair n) (imaginary : Bool) (h : ℝ) :
    upperHemCoords (varyRealCoordinate (diagonalHermitianCoordinates x) (.inr (ij, imaginary)) h)
      ab.val.1 ab.val.2 ab.property =
        if ab = ij then hermitianCoordinateValue imaginary h else 0 := by
  by_cases he : ab = ij
  · subst ab
    cases imaginary <;> simp [upperHemCoords, varyRealCoordinate, diagonalHermitianCoordinates,
      hermitianCoordinateValue, mul_comm]
  · simp [upperHemCoords, varyRealCoordinate, diagonalHermitianCoordinates, he]

private theorem hermitianOfCoordinates_vary_offDiagonal_apply {n : ℕ}
    (x : Fin n → ℝ) (ij : UpperPair n) (imaginary : Bool) (h : ℝ) (a b : Fin n) :
    (hermitianOfCoordinates (varyRealCoordinate (diagonalHermitianCoordinates x) (.inr (ij, imaginary)) h)).val a b =
      if a = b then (x a : ℂ) else
        if a = ij.val.1 ∧ b = ij.val.2 then hermitianCoordinateValue imaginary h else
        if b = ij.val.1 ∧ a = ij.val.2 then conj (hermitianCoordinateValue imaginary h) else 0 := by
  let z := varyRealCoordinate (diagonalHermitianCoordinates x) (.inr (ij, imaginary)) h
  change (if hab : a < b then upperHemCoords z a b hab else
      if hba : b < a then conj (upperHemCoords z b a hba) else (z (.inl a) : ℂ)) = _
  rcases lt_trichotomy a b with hab | hab | hba
  · rw [dif_pos hab, if_neg hab.ne]
    have hFail : ¬ (b = ij.val.1 ∧ a = ij.val.2) := by
      rintro ⟨hb, ha⟩
      rw [hb, ha] at hab
      exact ij.property.asymm hab
    have hSame : (⟨(a, b), hab⟩ : UpperPair n) = ij ↔ a = ij.val.1 ∧ b = ij.val.2 := by
      rw [Subtype.ext_iff, Prod.mk.injEq]
    rw [if_neg hFail, show upperHemCoords z a b hab = _ from
      upperHemCoords_vary_offDiagonal x ij ⟨(a, b), hab⟩ imaginary h]
    exact if_congr hSame rfl rfl
  · subst b
    simp [z, varyRealCoordinate, diagonalHermitianCoordinates]
  · rw [dif_neg (not_lt.mpr hba.le), dif_pos hba, if_neg hba.ne.symm]
    have hFail : ¬ (a = ij.val.1 ∧ b = ij.val.2) := by
      rintro ⟨ha, hb⟩
      rw [hb, ha] at hba
      exact ij.property.asymm hba
    have hSame : (⟨(b, a), hba⟩ : UpperPair n) = ij ↔ b = ij.val.1 ∧ a = ij.val.2 := by
      rw [Subtype.ext_iff, Prod.mk.injEq]
    rw [if_neg hFail, show upperHemCoords z b a hba = _ from
      upperHemCoords_vary_offDiagonal x ij ⟨(b, a), hba⟩ imaginary h]
    by_cases hb : b = ij.val.1 ∧ a = ij.val.2
    · rw [if_pos hb, if_pos (hSame.mpr hb)]
    · rw [if_neg hb, if_neg (fun h => hb (hSame.mp h)), map_zero]

theorem hermitianOfCoordinates_vary_offDiagonal {n : ℕ} (x : Fin n → ℝ) (ij : UpperPair n)
    (imaginary : Bool) (h : ℝ) :
    (hermitianOfCoordinates (varyRealCoordinate (diagonalHermitianCoordinates x) (.inr (ij, imaginary)) h)).val =
      hermitianCoordinatePerturbation
        (eigenPairIndexEquiv ij.val.1 ij.val.2 ij.property.ne) x (hermitianCoordinateValue imaginary h) := by
  let e := eigenPairIndexEquiv ij.val.1 ij.val.2 ij.property.ne
  ext a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [hermitianOfCoordinates_vary_offDiagonal_apply]
  unfold hermitianCoordinatePerturbation
  change _ = reindex e e (fromBlocks _ 0 0 (diagonal _)) (e a) (e b)
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      fin_cases a <;> fin_cases b <;> simp [e, hermitianTwoBlock, ij.property.ne, ij.property.ne.symm]
    | inr b =>
      fin_cases a <;> simp [e, b.property.1, b.property.2, Ne.symm b.property.1, Ne.symm b.property.2]
  | inr a =>
    cases b with
    | inl b =>
      fin_cases b <;> simp [e, a.property.1, a.property.2]
    | inr b =>
      simp [e, a.property.1, b.property.1, diagonal_apply, Subtype.ext_iff]

end

end SixVertexJams.Dyson

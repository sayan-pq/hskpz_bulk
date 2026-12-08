import SixVertexJams.GeometricLPPBlockBound
import Mathlib.Data.Fin.Embedding

/-! # Uniform upper tails for blocks of possible horizontal exits -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def horizontalExitScore {n : ℕ} (q : ℝ) (w : Fin (n+1) → Fin (n+1) → ℕ) (s : ℕ) : ℝ :=
  (interiorHeight (gridWeight w) (n-s) n : ℝ) -
    ((n-s+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0

/-- The ordinary lower-tail estimate needed for continuation widths between
the diagonal and its displacement by the given window width. -/
def lowerContinuation (q : ℝ) (n L : ℕ) (A : ℝ) (p : ℝ≥0∞) : Prop :=
  ∀ k ≤ L, p ≤ geometricBulkLaw (n+k+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q)
    {w | -A ≤ (interiorHeight (gridWeight w) (n+k) n : ℝ) -
      ((n+k+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0}

private theorem interiorHeight_column_prefix {m n : ℕ} (h : n + 1 ≤ m + 1)
    (w : Fin (n+1) → Fin (m+1) → ℕ) {i : ℕ} (hi : i ≤ n) :
    interiorHeight (gridWeight (restrictGeometricBulk (Fin.castLEEmb h)
      (Function.Embedding.refl (Fin (n+1))) w)) i n =
      interiorHeight (gridWeight w) i n := by
  apply interiorHeight_congr_on
  intro a ha b hb
  let ai : Fin (n+1) := ⟨a, by omega⟩
  let bi : Fin (n+1) := ⟨b, by omega⟩
  change gridWeight (restrictGeometricBulk (Fin.castLEEmb h)
    (Function.Embedding.refl (Fin (n+1))) w) ai bi =
      gridWeight w (Fin.castLEEmb h ai) bi
  rw [gridWeight_apply, gridWeight_apply]
  rfl

private theorem bulk_exit_block_compare {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (n u L : ℕ) (hu : u ≤ n) (z A : ℝ) (p : ℝ≥0∞)
    (hLow : lowerContinuation q n L A p) :
    let m := n + n + 1 - u
    let d := ENNReal.ofReal q * ENNReal.ofReal q
    p * geometricBulkLaw (n+1) (n+1) d
      {w | ∃ s ≤ n, u ≤ s ∧ s < u + L ∧ z ≤ horizontalExitScore q w s} ≤
    rectangleLaw (m+1) ((n+1)+(n+1)) 0 0 d
      {x | z-A ≤ (lastPassage (m+1) ((n+1)+(n+1)) x : ℝ) -
        ((m+1 : ℕ) + (n+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0} := by
  let m := n + n + 1 - u
  let d := ENNReal.ofReal q * ENNReal.ofReal q
  have hQ : ENNReal.ofReal q < 1 := ENNReal.ofReal_lt_one.mpr hq₁
  have hd : d < 1 := (mul_le_mul_right' hQ.le _).trans_lt (by simpa using hQ)
  let B : Set (Fin (m+1)) := {i | i.val ≤ n ∧ u ≤ n-i.val ∧ n-i.val < u+L}
  let E := {w : Fin (n+1) → Fin (n+1) → ℕ |
    ∃ s ≤ n, u ≤ s ∧ s < u + L ∧ z ≤ horizontalExitScore q w s}
  let R := {x : Rectangle (m+1) ((n+1)+(n+1)) | z-A ≤
    (lastPassage (m+1) ((n+1)+(n+1)) x : ℝ) -
      ((m+1 : ℕ) + (n+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0}
  have hμ : 0 ≤ geometricMean q 0 := by
    rw [geometricMean, Real.exp_zero, mul_one]
    exact div_nonneg hq.le (sub_pos.mpr hq₁).le
  have hColumn : n+1 ≤ m+1 := by dsimp [m]; omega
  let F := restrictGeometricBulk (Fin.castLEEmb hColumn) (Function.Embedding.refl (Fin (n+1)))
  have hMap := measurePreserving_restrictGeometricBulk (Fin.castLEEmb hColumn)
    (Function.Embedding.refl (Fin (n+1))) hd
  have hCont (i : Fin (m+1)) (hi : i ∈ B) :
      p ≤ geometricBulkLaw (m - i.val + 1) (n+1) d
        {w | -A ≤ (interiorHeight (gridWeight w) (m - i.val) n : ℝ) -
          ((m - i.val + 1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0} := by
    rcases hi with ⟨hi, hu', hL⟩
    let k := n - i.val - u + 1
    have hk : k ≤ L := by dsimp [k]; omega
    have hm : m - i.val = n + k := by dsimp [m, k]; omega
    rw [hm]
    exact hLow k hk
  have hB := geometricBulk_block_upper_of_continuation m n n hd B (geometricMean q 0) hμ
    (z := z) (C := A) hCont
  have hEvent : F ⁻¹' E =
      {w : Fin (n+1) → Fin (m+1) → ℕ | ∃ i ∈ B,
        z ≤ (interiorHeight (gridWeight w) i n : ℝ) -
          ((i.val+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0} := by
    ext w
    change (∃ s ≤ n, u ≤ s ∧ s < u+L ∧ z ≤ horizontalExitScore q (F w) s) ↔
      (∃ i : Fin (m+1), i ∈ B ∧
        z ≤ (interiorHeight (gridWeight w) i n : ℝ) -
          ((i.val+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0)
    constructor
    · rintro ⟨s, hs, hsu, hsL, hz⟩
      let i : Fin (m+1) := ⟨n-s, by omega⟩
      have hi : n-i.val = s := by dsimp [i]; omega
      refine ⟨i, ⟨Nat.sub_le _ _, hi ▸ hsu, hi ▸ hsL⟩, ?_⟩
      rw [horizontalExitScore, interiorHeight_column_prefix hColumn w (Nat.sub_le _ _)] at hz
      exact hz
    · rintro ⟨i, ⟨hi, hiu, hiL⟩, hz⟩
      have he : n - (n - i.val) = i.val := by omega
      refine ⟨n-i.val, Nat.sub_le _ _, hiu, hiL, ?_⟩
      rw [horizontalExitScore, interiorHeight_column_prefix hColumn w (Nat.sub_le _ _), he]
      exact hz
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hμE := congrArg (fun η => η E) hMap.map_eq
  change (geometricBulkLaw (m+1) (n+1) d).map F E = geometricBulkLaw (n+1) (n+1) d E at hμE
  rw [Measure.map_apply hMap.measurable hE, hEvent] at hμE
  have hR : MeasurableSet R := (Set.to_countable R).measurableSet
  change _ ≤ rectangleLaw (m+1) ((n+1)+(n+1)) 0 0 d R
  rw [← hμE, ← geometricBulkLaw_map_zeroBoundary (m+1) ((n+1)+(n+1)) hd,
    Measure.map_apply (measurable_of_countable _) hR]
  convert hB using 2
  ext w
  change _ ≤ (lastPassage (m+1) ((n+1)+(n+1)) (0,0,w) : ℝ) - _ ↔
    _ ≤ (interiorHeight (gridWeight w) m (n+1+n) : ℝ) - _
  exact iff_of_eq (congrArg (fun y : ℕ =>
    z - A ≤ (y : ℝ) - ((m+1 : ℕ) + (n+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0)
    (lastPassage_zero_boundary_eq_interior m (n+1+n) w))

/-- A whole block of exits has a strictly quadratic penalty in its starting
displacement. The lower-tail requirement in a fresh near-diagonal rectangle
is uniform only on the width of a single block. -/
theorem exists_geometricSquare_exitBlock_upper {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ C c δ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < δ ∧
      ∀ (n u L : ℕ), u ≤ n → ∀ (t z A : ℝ), 0 ≤ t → t ≤ δ → ∀ p : ℝ≥0∞,
        lowerContinuation q n L A p →
        p * geometricBulkLaw (n+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q)
          {w | ∃ s ≤ n, u ≤ s ∧ s < u+L ∧ z ≤ horizontalExitScore q w s} ≤
          ENNReal.ofReal (Real.exp
            (C * ((n : ℝ)+1) * t^3 - c * (u : ℝ)^2 * t / ((n : ℝ)+1) - t*(z-A))) := by
  obtain ⟨C, c, δ, hC, hc, hδ, hBound⟩ := exists_homogeneousRectangle_upper_parabolic_bound hq hq₁
  refine ⟨4*C, c/5, δ, by positivity, by positivity, hδ, ?_⟩
  intro n u L hu t z A ht htδ p hLow
  have h := bulk_exit_block_compare hq hq₁ n u L hu z A p hLow
  dsimp only at h
  let m := n+n+1-u
  let N := (n : ℝ)+1
  let S := ((m+1 : ℕ) : ℝ) + ((n+1 : ℕ)+(n+1 : ℕ) : ℝ)
  have hS : S = 4*N-u := by
    have hm : m + u = n+n+1 := by dsimp [m]; omega
    have he : (m : ℝ) + u = (n : ℝ)+(n : ℝ)+1 := by exact_mod_cast hm
    dsimp [S, N]
    push_cast
    linarith
  let E := C * S * t^3 - c *
    ((((n+1)+(n+1) : ℕ) : ℝ) - ((m+1 : ℕ) : ℝ))^2 * t / (S+1) - t*(z-A)
  apply h.trans
  apply le_trans (b := ENNReal.ofReal (Real.exp E))
  · simpa only [E, S, Nat.cast_add, add_assoc] using
      hBound (m+1) ((n+1)+(n+1)) t (z-A) ht htδ
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change C*S*t^3 - c * _ ^ 2 * t / (S+1) - t*(z-A) ≤
    4*C*N*t^3 - c/5*(u : ℝ)^2*t/N - t*(z-A)
  have hx : (((n+1)+(n+1) : ℕ) : ℝ) - ((m+1 : ℕ) : ℝ) = (u : ℝ) := by
    have hm : m + u = n+n+1 := by dsimp [m]; omega
    have he : (m : ℝ) + u = (n : ℝ)+(n : ℝ)+1 := by exact_mod_cast hm
    push_cast
    linarith
  rw [hx]
  have hN : 1 ≤ N := by dsimp only [N]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hS1 : 0 < S+1 := by dsimp only [S]; positivity
  have hupper : S+1 ≤ 5*N := by linarith only [hS, hN, Nat.cast_nonneg (α := ℝ) u]
  have hm1 : C * S * t^3 ≤ 4*C*N*t^3 := by
    have hb : S ≤ 4*N := by linarith only [hS, Nat.cast_nonneg (α := ℝ) u]
    calc
      _ = (C*t^3)*S := by ring
      _ ≤ (C*t^3)*(4*N) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hm2 : c / 5 * (u : ℝ)^2*t/N ≤ c * (u : ℝ)^2*t/(S+1) := by
    calc
      _ = c*(u : ℝ)^2*t/(5*N) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hS1 hupper
  linarith only [hm1, hm2]

end

end SixVertexJams.GeometricLPP

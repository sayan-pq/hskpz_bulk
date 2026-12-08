import SixVertexJams.GeometricLPPExitBlock

/-! # A parabolic upper envelope for the whole exit axis -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

def exitFluctuationUnit (n : ℕ) : ℝ := ((n : ℝ)+1) ^ (1/3 : ℝ)

def exitBlockWidth (n : ℕ) : ℕ := ⌈(exitFluctuationUnit n)^2⌉₊

theorem exitFluctuationUnit_cube (n : ℕ) : exitFluctuationUnit n ^ 3 = (n : ℝ)+1 := by
  rw [exitFluctuationUnit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem exitFluctuationUnit_one_le (n : ℕ) : 1 ≤ exitFluctuationUnit n := by
  exact Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by norm_num)

theorem exitBlockWidth_pos (n : ℕ) : 0 < exitBlockWidth n := by
  have h := exitFluctuationUnit_one_le n
  unfold exitBlockWidth
  exact Nat.ceil_pos.mpr (sq_pos_of_pos (zero_lt_one.trans_le h))

/-- The event that the homogeneous horizontal exit process crosses a
shifted parabolic barrier outside the first `K` full blocks. -/
def horizontalExitExteriorEvent (q : ℝ) (n K : ℕ) (b M : ℝ) : Set (Fin (n+1) → Fin (n+1) → ℕ) :=
  {w | ∃ s ≤ n, K * exitBlockWidth n ≤ s ∧
    exitFluctuationUnit n * (M - b * ((s : ℝ) / exitFluctuationUnit n ^ 2)^2) ≤ horizontalExitScore q w s}

private theorem geomExterior_sum_bound (U M d : ℝ) (hd : 0 < d) (K : ℕ) :
    (∑' j : ℕ, ENNReal.ofReal (Real.exp (U - M - d * ((K+j : ℕ) : ℝ)^2))) ≤
      ENNReal.ofReal (Real.exp (U-M-d*(K:ℝ))) *
        (1 - ENNReal.ofReal (Real.exp (-d)))⁻¹ := by
  let a := ENNReal.ofReal (Real.exp (U-M-d*(K:ℝ)))
  let p := ENNReal.ofReal (Real.exp (-d))
  have hterm (j : ℕ) : ENNReal.ofReal (Real.exp (U-M-d*((K+j : ℕ) : ℝ)^2)) ≤ a * p^j := by
    have hj : ((K+j : ℕ) : ℝ) ≤ ((K+j : ℕ) : ℝ)^2 := by
      have hi : K+j = 0 ∨ 1 ≤ K+j := by omega
      rcases hi with h | h
      · simp [h]
      · have h1 : 1 ≤ ((K+j : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ ((K+j : ℕ) : ℝ) by positivity)]
    dsimp only [a, p]
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_nat_mul, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hc := mul_le_mul_of_nonneg_left hj hd.le
    push_cast at hc ⊢
    nlinarith only [hc]
  exact (ENNReal.tsum_le_tsum hterm).trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric])

/-- Uniform lower tightness in one near-diagonal window implies a global
exponentially controlled parabolic upper envelope for homogeneous exits. -/
theorem eventually_horizontalExitExteriorEvent_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (A : ℝ) (hLow : ∀ᶠ n in atTop,
      lowerContinuation q n (exitBlockWidth n) (A * exitFluctuationUnit n) (1/2)) :
    ∃ b d U : ℝ, 0 < b ∧ 0 < d ∧
      ∀ᶠ n in atTop, ∀ (K : ℕ) (M : ℝ),
        geometricBulkLaw (n+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q)
          (horizontalExitExteriorEvent q n K b M) ≤
          ENNReal.ofReal (Real.exp (U-M-d*(K:ℝ))) *
            (1 - ENNReal.ofReal (Real.exp (-d)))⁻¹ := by
  obtain ⟨C, c, δ, hC, hc, hδ, hBlock⟩ := exists_geometricSquare_exitBlock_upper hq hq₁
  let b := c/16
  let d := c/2
  let U := C + A + c/2 + Real.log 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨b, d, U, hb, hd, ?_⟩
  have hInv : Tendsto (fun n => (exitFluctuationUnit n)⁻¹) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h := (tendsto_rpow_neg_atTop (show 0 < (1/3 : ℝ) by norm_num)).comp hN
    convert h using 1
    funext n
    exact (Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1) _).symm
  filter_upwards [hLow, (hInv.eventually (Iio_mem_nhds hδ)).mono fun _ h => h.le] with n hn hSmall
  intro K M
  let X := exitFluctuationUnit n
  let L := exitBlockWidth n
  let t := X⁻¹
  have hX : 0 < X := zero_lt_one.trans_le (exitFluctuationUnit_one_le n)
  have hX3 : X^3 = (n : ℝ)+1 := exitFluctuationUnit_cube n
  have hXsq : 1 ≤ X^2 := by
    have h := exitFluctuationUnit_one_le n
    nlinarith [sq_nonneg (X-1)]
  have hL : 0 < L := exitBlockWidth_pos n
  have hLX : X^2 ≤ (L : ℝ) := Nat.le_ceil _
  have hLupper : (L : ℝ) ≤ 2*X^2 := by
    have h : (L : ℝ) < X^2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
    linarith only [h, hXsq]
  let μ := geometricBulkLaw (n+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q)
  let z (j : ℕ) := X*(M-4*b*((j:ℝ)+1)^2)
  let B (j : ℕ) := {w : Fin (n+1) → Fin (n+1) → ℕ |
    ∃ s ≤ n, j*L ≤ s ∧ s < j*L+L ∧ z j ≤ horizontalExitScore q w s}
  have hLocal (j : ℕ) : μ (B j) ≤ ENNReal.ofReal (Real.exp (U - M - d*(j:ℝ)^2)) := by
    by_cases hj : j*L ≤ n
    · have h := hBlock n (j*L) L hj t (z j) (A*X) (inv_nonneg.mpr hX.le) hSmall (1/2) hn
      have hGain : (j:ℝ)^2 ≤ ((j*L : ℕ) : ℝ)^2 * t / ((n:ℝ)+1) := by
        rw [← hX3]
        have hJ : (j:ℝ)*X^2 ≤ ((j*L : ℕ) : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_left hLX (Nat.cast_nonneg j)
        have hJ2 : ((j:ℝ)*X^2)^2 ≤ ((j*L : ℕ) : ℝ)^2 :=
          pow_le_pow_left₀ (by positivity) hJ _
        dsimp only [t]
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ (pow_pos hX 3)).mpr
        apply (le_div_iff₀ hX).mpr
        convert hJ2 using 1
        ring
      have hScale : ((n:ℝ)+1)*t^3 = 1 := by
        rw [← hX3]
        dsimp only [t]
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hX.ne')]
      have hScaleZ : t*(z j - A*X) = M-4*b*((j:ℝ)+1)^2-A := by
        dsimp only [t, z]
        field_simp [hX.ne']
      have hBound : C*((n:ℝ)+1)*t^3 - c*((j*L : ℕ):ℝ)^2*t/((n:ℝ)+1) - t*(z j - A*X)
            ≤ C+A+c/2 - M - d*(j:ℝ)^2 := by
        rw [mul_assoc C, hScale, mul_one, hScaleZ]
        have h' := mul_le_mul_of_nonneg_left hGain hc.le
        have hQ : 4*b*((j:ℝ)+1)^2 ≤ d*(j:ℝ)^2+c/2 := by
          dsimp only [b, d]
          nlinarith only [mul_nonneg hc.le (sq_nonneg ((j:ℝ)-1))]
        dsimp only [d] at *
        simp only [div_eq_mul_inv] at h' ⊢
        nlinarith only [h', hQ]
      have hle := h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hBound))
      apply (ENNReal.mul_le_mul_left (a := (1/2 : ℝ≥0∞)) (by norm_num) (by finiteness)).mp
      refine hle.trans_eq ?_
      dsimp only [U]
      have hE : Real.exp (C + A + c / 2 + Real.log 2 - M - c / 2 * (j : ℝ) ^ 2) =
          2 * Real.exp (C + A + c/2 - M - c/2*(j:ℝ)^2) := by
        rw [show C + A + c / 2 + Real.log 2 - M - c / 2 * (j : ℝ) ^ 2 =
          Real.log 2 + (C+A+c/2-M-c/2*(j:ℝ)^2) by ring, Real.exp_add,
          Real.exp_log (by norm_num)]
      rw [show d = c/2 from rfl, hE, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
      rw [show (1/2 : ℝ≥0∞) * (2 * ENNReal.ofReal
        (Real.exp (C+A+c/2-M-c/2*(j:ℝ)^2))) = ENNReal.ofReal
        (Real.exp (C+A+c/2-M-c/2*(j:ℝ)^2)) by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by finiteness), one_mul]]
    · have hE : B j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro w ⟨s, hs, hjs, _⟩
        exact hj (hjs.trans hs)
      simp [hE]
  have hCover : horizontalExitExteriorEvent q n K b M ⊆ ⋃ j : ℕ, B (K+j) := by
    intro w hw
    obtain ⟨s, hsn, hKs, hw⟩ := hw
    let j := s / L
    have hj : K ≤ j := (Nat.le_div_iff_mul_le hL).mpr hKs
    have hjl : j*L ≤ s := Nat.div_mul_le_self _ _
    have hju : s < j*L+L := by
      have hmod := Nat.mod_lt s hL
      have hh := Nat.mod_add_div s L
      rw [mul_comm] at hh
      dsimp only [j]
      omega
    refine Set.mem_iUnion.mpr ⟨j-K, ?_⟩
    rw [Nat.add_sub_of_le hj]
    refine ⟨s, hsn, hjl, hju, ?_⟩
    refine le_trans ?_ hw
    have hSU : (s:ℝ) / X^2 ≤ 2*((j:ℝ)+1) := by
      apply (div_le_iff₀ (by positivity : 0 < X^2)).mpr
      have hsj : (s:ℝ) ≤ ((j+1 : ℕ) : ℝ)*(L:ℝ) := by
        have h' : s ≤ (j+1)*L := by rw [Nat.add_mul]; omega
        exact_mod_cast h'
      have hmul := mul_le_mul_of_nonneg_left hLupper (show 0 ≤ ((j+1 : ℕ) : ℝ) by positivity)
      push_cast at hmul hsj
      exact hsj.trans (hmul.trans_eq (by ring))
    have hSq := pow_le_pow_left₀ (show 0 ≤ (s : ℝ)/X^2 by positivity) hSU 2
    apply mul_le_mul_of_nonneg_left _ hX.le
    have h' := mul_le_mul_of_nonneg_left hSq hb.le
    nlinarith only [h']
  exact ((measure_mono hCover).trans (measure_iUnion_le (fun j => B (K+j)))).trans
    ((ENNReal.tsum_le_tsum fun j => hLocal (K+j)).trans (geomExterior_sum_bound U M d hd K))

end

end SixVertexJams.GeometricLPP

import SixVertexJams.GeometricSchurFrontCounts
import SixVertexJams.GeometricToeplitzWaves
import SixVertexJams.GeometricToeplitzProjectionWaves
import SixVertexJams.GeometricContourProduct
import Mathlib.Topology.Instances.Matrix

/-! # The contour kernel of a geometric Schur front -/

namespace SixVertexJams.SchurProcess

open GeometricLPP Matrix Filter Topology

noncomputable section

def geometricFrontPosition (word : List Bool) (N d : ℕ) : ℕ × ℕ :=
  boundaryPosition (word.take d) (0,N)

def geometricFrontGauge (a : ℝ) (word : List Bool) (N d : ℕ) : ℝ :=
  (1-a)^(((geometricFrontPosition word N d).2 : ℤ) - (geometricFrontPosition word N d).1)

def geometricContourFrontKernel (a : ℝ) (word : List Bool) (N : ℕ)
    (S : Finset (ℕ × ℤ)) (R V : ℝ) : Matrix S S ℝ :=
  Matrix.of fun p q =>
    let x := geometricFrontPosition word N p.val.1
    let y := geometricFrontPosition word N q.val.1
    pngUnscaledPositiveKernel a x.1 x.2 p.val.2 y.1 y.2 q.val.2 R V -
      if p.val.1 < q.val.1 then pngUnscaledTransition a x.1 x.2 p.val.2 y.1 y.2 q.val.2 0 else 0

theorem geometricFrontGauge_pos {a : ℝ} (ha' : a < 1) (word : List Bool) (N d : ℕ) :
    0 < geometricFrontGauge a word N d := zpow_pos (sub_pos.mpr ha') _

private theorem geometricFrontPosition_end (word : List Bool) (N : ℕ)
    (htrue : word.count true = N) (hfalse : word.count false = N) :
    geometricFrontPosition word N word.length = (N,0) := by
  simp [geometricFrontPosition, boundaryPosition_eq_counts, htrue, hfalse]

private theorem geometricFrontPosition_monotone (word : List Bool) (N s d : ℕ)
    (hst : s ≤ d) (hd : d ≤ word.length) :
    (geometricFrontPosition word N s).1 ≤ (geometricFrontPosition word N d).1 ∧
      (geometricFrontPosition word N d).2 ≤ (geometricFrontPosition word N s).2 := by
  have hs := boundaryPosition_take_eq_intervalCount word N s (hst.trans hd)
  have ht := boundaryPosition_take_eq_intervalCount word N d hd
  have hAdd (b : Bool) := geometricIntervalCount_add (fun i => (word[i]?).getD false) b 0 s (d-s)
  simp only [Nat.add_sub_of_le hst, zero_add] at hAdd
  unfold geometricFrontPosition
  rw [hs, ht]
  exact ⟨by have h := hAdd true; dsimp only; omega,
    by have h := hAdd false; dsimp only; omega⟩

private theorem latticeTransferInterval_eq_frontCoeff {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (N s d : ℕ) (hN : word.count false ≤ N)
    (hst : s ≤ d) (hd : d ≤ word.length) (x y : ℤ) :
    latticeTransferInterval (geometricBoundarySteps a ha ha' word) s (d-s) x y =
      pngForwardCoefficient a ((geometricFrontPosition word N d).1-(geometricFrontPosition word N s).1)
        ((geometricFrontPosition word N s).2-(geometricFrontPosition word N d).2) (y-x) := by
  have h := geometricIntervalCount_word_segment word N s d hN hst hd
  change latticeTransferInterval (fun i => geometricStepTransfer a ha ha' ((word[i]?).getD false)) s (d-s) x y = _
  rw [latticeTransferInterval_geometricStepTransfer_apply, h.1, h.2]
  rfl

private theorem latticeEndpointMatrix_eq_geometricToeplitzGram {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (N r : ℕ) (htrue : word.count true = N) (hfalse : word.count false = N) :
    latticeEndpointMatrix (geometricBoundarySteps a ha ha' word) word.length
      (vacuumDescending r) (vacuumDescending r) = geometricToeplitzGram a N r := by
  ext i j
  change latticeTransferInterval (geometricBoundarySteps a ha ha' word) 0 word.length
    (-(i.val : ℤ)) (-(j.val : ℤ)) = geometricToeplitzPairing a N i.val j.val
  have h := latticeTransferInterval_eq_frontCoeff ha ha' word N 0 word.length hfalse.le
    (Nat.zero_le _) le_rfl (-(i.val : ℤ)) (-(j.val : ℤ))
  rw [Nat.sub_zero, geometricFrontPosition_end word N htrue hfalse] at h
  rw [h]
  change pngForwardCoefficient a (N-0) (N-0) (-(j.val : ℤ) - -(i.val : ℤ)) = _
  rw [Nat.sub_zero, show -(j.val : ℤ) - -(i.val : ℤ) = (i.val : ℤ)-j.val by ring]
  exact pngForwardCoefficient_eq_toeplitzPairing ha.le ha' N i j

theorem det_one_sub_geometricExtendedLatticeKernel_nonneg {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (N r : ℕ) (htrue : word.count true = N) (hfalse : word.count false = N)
    (S : Finset (ℕ × ℤ)) (hTimes : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ word.length) :
    let P := geometricBoundarySteps a ha ha' word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    0 ≤ (1 - K).det := by
  let P := geometricBoundarySteps a ha ha' word
  let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
  let A := latticeEndpointMatrix P word.length (vacuumDescending r) (vacuumDescending r)
  have hpos : 0 < A.det := by
    rw [show A = geometricToeplitzGram a N r from
      latticeEndpointMatrix_eq_geometricToeplitzGram ha ha' word N r htrue hfalse]
    exact (geometricToeplitzGram_posDef ha.le ha' N r).det_pos
  have hd := det_latticeMarkedEndpoint P S word.length (-1) (by norm_num)
    (vacuumDescending r) (vacuumDescending r) hTimes (isUnit_iff_ne_zero.mpr hpos.ne')
  have hD : K * Matrix.diagonal (fun _ : S => -1) = -K := by
    ext i j
    simp [Matrix.mul_diagonal]
  change _ = A.det * (1 + K * Matrix.diagonal (fun _ : S => -1)).det at hd
  rw [hD, ← sub_eq_add_neg] at hd
  have h := geometricMarkedEndpoint_det_nonneg ha ha' word r S (-1) (by norm_num)
  dsimp only at h
  rw [hd] at h
  exact nonneg_of_mul_nonneg_right h hpos

private theorem tendsto_geometricProjection_front {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (N : ℕ) (htrue : word.count true = N) (hfalse : word.count false = N)
    (S : Finset (ℕ × ℤ)) (hTimes : ∀ p ∈ S, p.1 ≤ word.length) (p q : S) :
    let P := geometricBoundarySteps a ha ha' word
    let x := geometricFrontPosition word N p.val.1
    let y := geometricFrontPosition word N q.val.1
    Tendsto (fun r : ℕ =>
      (latticeRightMatrix P S word.length (vacuumDescending r) *
        (latticeEndpointMatrix P word.length (vacuumDescending r) (vacuumDescending r))⁻¹ *
          latticeLeftMatrix P S (vacuumDescending r)) p q) atTop
      (𝓝 (∑' k : ℕ, pngWaveCoefficient a x.1 x.2 (p.val.2+(k:ℤ)) *
        pngWaveCoefficient a y.2 y.1 (q.val.2+(k:ℤ)))) := by
  let P := geometricBoundarySteps a ha ha' word
  let x := geometricFrontPosition word N p.val.1
  let y := geometricFrontPosition word N q.val.1
  let U := latticeTransferInterval P p.val.1 (word.length-p.val.1)
  let V := latticeTransferInterval P 0 q.val.1
  let X (i : ℕ) := U p.val.2 (-(i:ℤ))
  let Y (i : ℕ) := V (-(i:ℤ)) q.val.2
  have hX' (i : ℕ) : X i = pngForwardCoefficient a x.2 (N-x.1) (p.val.2+(i:ℤ)) := by
    have h := latticeTransferInterval_eq_frontCoeff ha ha' word N p.val.1 word.length hfalse.le
      (hTimes p p.property) le_rfl p.val.2 (-(i:ℤ))
    rw [geometricFrontPosition_end word N htrue hfalse] at h
    change X i = _
    change X i = pngForwardCoefficient a (N-x.1) (x.2-0) (-(i:ℤ)-p.val.2) at h
    rw [h, Nat.sub_zero, pngForwardCoefficient_swap]
    congr 1
    ring
  have hV (u v : ℤ) : V u v = pngForwardCoefficient a y.1 (N-y.2) (v-u) := by
    have h := latticeTransferInterval_eq_frontCoeff ha ha' word N 0 q.val.1 hfalse.le
      (Nat.zero_le _) (hTimes q q.property) u v
    change V u v = pngForwardCoefficient a (y.1-0) (N-y.2) (v-u) at h
    simpa only [Nat.sub_zero] using h
  have hY' (i : ℕ) : Y i = pngForwardCoefficient a y.1 (N-y.2) (q.val.2+(i:ℤ)) := by
    unfold Y
    rw [hV, sub_neg_eq_add]
  have hX : Summable (fun i => |X i|) := by
    refine ((U.rowSummable p.val.2).comp_injective
      (show Function.Injective (fun i : ℕ => -(i:ℤ)) from fun i j h => by dsimp at h; omega)).congr ?_
    intro i
    exact (abs_of_nonneg (U.nonneg p.val.2 (-(i:ℤ)))).symm
  have hY : Summable (fun i => |Y i|) := by
    refine ((V.rowSummable 0).comp_injective
      (show Function.Injective (fun i : ℕ => q.val.2+(i:ℤ)) from fun i j h => by dsimp at h; omega)).congr ?_
    intro i
    change V 0 (q.val.2+(i:ℤ)) = |Y i|
    rw [abs_of_nonneg (V.nonneg (-(i:ℤ)) q.val.2), hV, sub_zero]
    exact (hY' i).symm
  have hx : x.1 ≤ N := by
    have hx := (geometricFrontPosition_monotone word N p.val.1 word.length
      (hTimes p p.property) le_rfl).1
    rwa [geometricFrontPosition_end word N htrue hfalse] at hx
  have hy : y.2 ≤ N := by
    have hy := (geometricFrontPosition_monotone word N 0 q.val.1
      (Nat.zero_le _) (hTimes q q.property)).2
    exact hy
  have hWaveX (k : ℕ) : geometricInverseWave a N X k =
      pngWaveCoefficient a x.1 x.2 (p.val.2+(k:ℤ)) := by
    unfold geometricInverseWave
    simp_rw [hX', Nat.cast_add, ← add_assoc]
    exact geometricToeplitzWave_cancel ha.le ha' hx x.2 _
  have hWaveY (k : ℕ) : geometricInverseWave a N Y k =
      pngWaveCoefficient a y.2 y.1 (q.val.2+(k:ℤ)) := by
    unfold geometricInverseWave
    simp_rw [hY', Nat.cast_add, ← add_assoc]
    exact geometricToeplitzWave_cancel ha.le ha' hy y.1 _
  have h := tendsto_geometricToeplitzProjection ha.le ha' N X Y hX hY
  rw [geometricToeplitzProjection_eq_wave_sum a N X Y hX hY] at h
  simp_rw [hWaveX, hWaveY] at h
  convert h using 2
  rw [latticeEndpointMatrix_eq_geometricToeplitzGram ha ha' word N _ htrue hfalse,
    Matrix.mul_assoc]
  simp only [Matrix.mul_apply, latticeLeftMatrix, latticeRightMatrix, Matrix.of_apply, vacuumDescending]
  apply Finset.sum_congr rfl
  intro i hi
  change X i.val * (∑ j, (geometricToeplitzGram a N _)⁻¹ i j * Y j.val) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 1600000 in
theorem tendsto_geometricExtendedLatticeKernel {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (N : ℕ) (htrue : word.count true = N) (hfalse : word.count false = N)
    (S : Finset (ℕ × ℤ)) (hTimes : ∀ p ∈ S, p.1 ≤ word.length) {R V : ℝ}
    (hr : a*Real.exp R < 1) (hr' : a*Real.exp (-R) < 1)
    (hs : a*Real.exp V < 1) (hs' : a*Real.exp (-V) < 1) (hrs : 0 < R+V) (p q : S) :
    let P := geometricBoundarySteps a ha ha' word
    Tendsto (fun r : ℕ => geometricFrontGauge a word N p.val.1 *
      extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r) p q *
        (geometricFrontGauge a word N q.val.1)⁻¹) atTop
      (𝓝 (geometricContourFrontKernel a word N S R V p q)) := by
  let P := geometricBoundarySteps a ha ha' word
  let x := geometricFrontPosition word N p.val.1
  let y := geometricFrontPosition word N q.val.1
  let E : ℤ := (x.2 : ℤ)-x.1+y.1-y.2
  let G : ℝ := (1-a)^E
  have hE : geometricFrontGauge a word N p.val.1 * (geometricFrontGauge a word N q.val.1)⁻¹ = G := by
    have hNZ : 1-a ≠ 0 := (sub_pos.mpr ha').ne'
    change (1-a)^((x.2:ℤ)-x.1) * ((1-a)^((y.2:ℤ)-y.1))⁻¹ = _
    rw [← _root_.zpow_neg, ← zpow_add₀ hNZ]
    congr 1
    unfold E
    ring
  have hF : G * latticeForwardMatrix P S p q =
      if p.val.1 < q.val.1 then pngUnscaledTransition a x.1 x.2 p.val.2 y.1 y.2 q.val.2 0 else 0 := by
    by_cases h : p.val.1 < q.val.1
    · have hm := geometricFrontPosition_monotone word N p.val.1 q.val.1 h.le (hTimes q q.property)
      rw [if_pos h, latticeForwardMatrix, Matrix.of_apply, if_pos h,
        latticeTransferInterval_eq_frontCoeff ha ha' word N _ _ hfalse.le h.le (hTimes q q.property),
        pngUnscaledTransition_eq_forwardCoeff ha ha' hm.1 hm.2]
      congr 1
      have h1 : x.1 ≤ y.1 := hm.1
      have h2 : y.2 ≤ x.2 := hm.2
      have hcast : E = (((y.1-x.1)+(x.2-y.2) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub h2]
        unfold E
        ring
      change (1-a)^E = (1-a)^((y.1-x.1)+(x.2-y.2) : ℕ)
      rw [hcast, zpow_natCast]
    · simp [latticeForwardMatrix, h]
  have h := tendsto_geometricProjection_front ha ha' word N htrue hfalse S hTimes p q
  change Tendsto _ atTop (𝓝 (∑' k : ℕ, pngWaveCoefficient a x.1 x.2 (p.val.2+(k:ℤ)) *
    pngWaveCoefficient a y.2 y.1 (q.val.2+(k:ℤ)))) at h
  have ht := (tendsto_const_nhds (x := G)).mul (h.sub_const (latticeForwardMatrix P S p q))
  convert ht using 2
  · rw [extendedLatticeKernel, Matrix.sub_apply]
    change _ * (_ - latticeForwardMatrix P S p q) * _ =
      G * (_ - latticeForwardMatrix P S p q)
    rw [← hE]
    ring
  · change pngUnscaledPositiveKernel a x.1 x.2 p.val.2 y.1 y.2 q.val.2 R V - _ = _
    rw [pngUnscaledPositiveKernel_eq_wave_sum ha ha' hr hr' hs hs' hrs,
      ← hF, mul_sub]

/-- The gap determinant is unchanged by the scalar contour normalization. -/
theorem tendsto_det_one_sub_geometricExtendedLatticeKernel {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (N : ℕ) (htrue : word.count true = N) (hfalse : word.count false = N)
    (S : Finset (ℕ × ℤ)) (hTimes : ∀ p ∈ S, p.1 ≤ word.length) {R V : ℝ}
    (hr : a*Real.exp R < 1) (hr' : a*Real.exp (-R) < 1)
    (hs : a*Real.exp V < 1) (hs' : a*Real.exp (-V) < 1) (hrs : 0 < R+V) :
    let P := geometricBoundarySteps a ha ha' word
    Tendsto (fun r : ℕ =>
      (1 - extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)).det)
      atTop (𝓝 (1 - geometricContourFrontKernel a word N S R V).det) := by
  let P := geometricBoundarySteps a ha ha' word
  let K (r : ℕ) := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
  let g (p : S) := geometricFrontGauge a word N p.val.1
  let D := Matrix.diagonal g
  let E := Matrix.diagonal (fun p : S => (g p)⁻¹)
  have hED : E * D = 1 := by
    rw [show E * D = Matrix.diagonal (fun p : S => (g p)⁻¹ * g p) from
      Matrix.diagonal_mul_diagonal _ _, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun p => inv_mul_cancel₀
      (geometricFrontGauge_pos ha' word N p.val.1).ne')
  have hM : Tendsto (fun r => D * K r * E) atTop
      (𝓝 (geometricContourFrontKernel a word N S R V)) := by
    apply tendsto_pi_nhds.mpr
    intro p
    apply tendsto_pi_nhds.mpr
    intro q
    simpa only [D, E, Matrix.diagonal_mul, Matrix.mul_diagonal] using
      tendsto_geometricExtendedLatticeKernel ha ha' word N htrue hfalse S hTimes hr hr' hs hs' hrs p q
  have hc : Continuous (fun A : Matrix S S ℝ => A.det) := continuous_id.matrix_det
  have h := (hc.tendsto _).comp ((tendsto_const_nhds (x := (1 : Matrix S S ℝ))).sub hM)
  have hDet (r : ℕ) : (1 - D * K r * E).det = (1 - K r).det := by
    rw [Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc, hED, Matrix.one_mul]
  change Tendsto (fun r => (1 - D * K r * E).det) atTop
    (𝓝 (1 - geometricContourFrontKernel a word N S R V).det) at h
  rw [show (fun r => (1 - D * K r * E).det) = fun r => (1 - K r).det from funext hDet] at h
  exact h

theorem tendsto_geometricExtendedLatticeKernel_diagonal {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (word : List Bool) (N : ℕ) (htrue : word.count true = N) (hfalse : word.count false = N)
    (S : Finset (ℕ × ℤ)) (hTimes : ∀ p ∈ S, p.1 ≤ word.length) {R V : ℝ}
    (hr : a*Real.exp R < 1) (hr' : a*Real.exp (-R) < 1)
    (hs : a*Real.exp V < 1) (hs' : a*Real.exp (-V) < 1) (hrs : 0 < R+V) (p : S) :
    let P := geometricBoundarySteps a ha ha' word
    Tendsto (fun r : ℕ =>
      extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r) p p)
      atTop (𝓝 (geometricContourFrontKernel a word N S R V p p)) := by
  have h := tendsto_geometricExtendedLatticeKernel ha ha' word N htrue hfalse S hTimes hr hr' hs hs' hrs p p
  have hCancel (b : ℝ) : geometricFrontGauge a word N p.val.1 * b *
      (geometricFrontGauge a word N p.val.1)⁻¹ = b := by
    rw [mul_comm (geometricFrontGauge a word N p.val.1) b, mul_assoc,
      mul_inv_cancel₀ (geometricFrontGauge_pos ha' word N p.val.1).ne', mul_one]
  simpa only [hCancel] using h

end

end SixVertexJams.SchurProcess

import SixVertexJams.SchurGeometricTransition
import SixVertexJams.GeometricContourCoefficient

/-! # Fourier symbols for lattice transfers along a geometric Schur path -/

namespace SixVertexJams.SchurProcess

open SixVertexJams.GeometricLPP Set MeasureTheory

noncomputable section

/-- Translation invariance reduces the transfer to the increment (y-x). -/
def LatticeTransfer.shiftInvariant (K : LatticeTransfer) : Prop :=
  ∀ x y, K x y = K 0 (y-x)

lemma LatticeTransfer.shiftInvariant_compose {A B : LatticeTransfer}
    (hA : A.shiftInvariant) (hB : B.shiftInvariant) : (A.compose B).shiftInvariant := by
  intro x y
  simp only [LatticeTransfer.compose_apply]
  rw [← (Equiv.addRight x).tsum_eq (fun z => A x z * B z y)]
  apply tsum_congr
  intro z
  change A x (z+x) * B (z+x) y = A 0 z * B z (y-x)
  rw [hA x, hB (z+x) y, hB z (y-x)]
  simp only [add_sub_cancel_right]
  congr 2
  ring

/-- The Fourier symbol of a summable transfer row on the unit circle. -/
def LatticeTransfer.symbol (K : LatticeTransfer) (z : ℂ) : ℂ :=
  ∑' k : ℤ, (K 0 k : ℂ) * z^k

private lemma norm_lattice_symbol_term (K : LatticeTransfer) {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) :
    ‖(K 0 k : ℂ) * z^k‖ = K 0 k := by
  rw [norm_mul,norm_zpow,hz,one_zpow,mul_one,Complex.norm_real,Real.norm_of_nonneg (K.nonneg _ _)]

private lemma summable_lattice_symbol_norm (K : LatticeTransfer) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (fun k : ℤ => ‖(K 0 k : ℂ) * z^k‖) := by
  simpa only [norm_lattice_symbol_term K hz] using K.rowSummable 0

/-- Lattice convolution multiplies the symbols. -/
theorem LatticeTransfer.symbol_compose (A B : LatticeTransfer) (hB : B.shiftInvariant)
    {z : ℂ} (hz : ‖z‖ = 1) : (A.compose B).symbol z = A.symbol z * B.symbol z := by
  let f (j : ℤ) := (A 0 j : ℂ) * z^j
  let g (k : ℤ) := (B 0 k : ℂ) * z^k
  have hf : Summable (fun j => ‖f j‖) := summable_lattice_symbol_norm A hz
  have hg : Summable (fun k => ‖g k‖) := summable_lattice_symbol_norm B hz
  have hP := summable_mul_of_summable_norm hf hg
  have hNZ : z ≠ 0 := by intro h; simp [h] at hz
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, p.1-p.2)
      invFun := fun p => (p.1+p.2, p.1)
      left_inv := fun p => Prod.ext (by simp) rfl
      right_inv := fun p => Prod.ext rfl (by simp) }
  have hQ : Summable (fun p : ℤ × ℤ => f p.2 * g (p.1-p.2)) :=
    e.summable_iff.mpr hP
  change _ = (∑' j, f j) * ∑' k, g k
  rw [hf.of_norm.tsum_mul_tsum hg.of_norm hP]
  rw [← e.tsum_eq (fun p => f p.1 * g p.2)]
  change _ = ∑' p : ℤ × ℤ, f p.2 * g (p.1-p.2)
  rw [hQ.tsum_prod]
  apply tsum_congr
  intro n
  simp only [LatticeTransfer.compose_apply, Complex.ofReal_tsum]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro j
  unfold f g
  rw [hB j n,Complex.ofReal_mul]
  have h : z^j * z^(n-j) = z^n := by rw [← zpow_add₀ hNZ]; congr 1; ring
  calc
    _ = ((A 0 j : ℂ)*(B 0 (n-j) : ℂ)) * (z^j*z^(n-j)) := by rw [h]
    _ = _ := by ring

private lemma shiftInvariant_geometricStepTransfer {a : ℝ} (ha : 0 < a) (ha' : a < 1) (b : Bool) :
    (geometricStepTransfer a ha ha' b).shiftInvariant := by
  intro x y
  have h : -(y-x) = x-y := by ring
  cases b
  · change (if y ≤ x then a^(x-y) else 0) = if y-x ≤ 0 then a^(0-(y-x)) else 0
    simp only [zero_sub, h, show y-x ≤ 0 ↔ y ≤ x by omega]
  · change (if x ≤ y then a^(y-x) else 0) = if 0 ≤ y-x then a^(y-x-0) else 0
    simp only [sub_zero, show 0 ≤ y-x ↔ x ≤ y by omega]

private lemma shiftInvariant_latticeIdentity : latticeIdentity.shiftInvariant := by
  intro x y
  change (if y=x then 1 else 0 : ℝ) = if y-x = 0 then 1 else 0
  simp only [sub_eq_zero]

private lemma symbol_latticeIdentity (z : ℂ) : latticeIdentity.symbol z = 1 := by
  unfold LatticeTransfer.symbol
  rw [tsum_eq_single (0 : ℤ)]
  · simp [latticeIdentity]
  · intro j hj
    change (((if j=0 then 1 else 0 : ℝ) : ℂ) * z^j) = 0
    simp [hj]

private lemma symbol_geometricStepTransfer_true {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (geometricStepTransfer a ha ha' true).symbol z = (1-(a:ℂ)*z)⁻¹ := by
  let K := geometricStepTransfer a ha ha' true
  let f (k : ℤ) := (K 0 k : ℂ)*z^k
  have hN : ‖(a:ℂ)*z‖ < 1 := by
    rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,hz,mul_one]
  have hp (n : ℕ) : f n = ((a:ℂ)*z)^n := by
    simp [f, K, geometricStepTransfer, geometricStripKernel, mul_pow]
  have hn (n : ℕ) : f (-(n+1)) = 0 := by
    have h : ¬ (0 : ℤ) ≤ -((n:ℤ)+1) := by omega
    change (((if 0 ≤ -((n:ℤ)+1) then a^(-((n:ℤ)+1)-0) else 0 : ℝ) : ℂ) * z^(-((n:ℤ)+1))) = 0
    simp only [if_neg h, Complex.ofReal_zero, zero_mul]
  have hp' : Summable (fun n : ℕ => f n) := by
    simpa only [hp] using summable_geometric_of_norm_lt_one hN
  have hn' : Summable (fun n : ℕ => f (-(n+1))) := by simp only [hn, summable_zero]
  change ∑' k, f k = _
  rw [tsum_of_nat_of_neg_add_one hp' hn']
  simp_rw [hp, hn]
  rw [tsum_zero, add_zero, tsum_geometric_of_norm_lt_one hN]

private lemma symbol_geometricStepTransfer_false {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (geometricStepTransfer a ha ha' false).symbol z = (1-(a:ℂ)/z)⁻¹ := by
  rw [div_eq_mul_inv, ← symbol_geometricStepTransfer_true ha ha' (by rw [norm_inv,hz,inv_one])]
  unfold LatticeTransfer.symbol
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => (geometricStepTransfer a ha ha' false 0 k : ℂ) * z^k)]
  apply tsum_congr
  intro k
  change ((geometricStripKernel a (-k) 0 : ℝ) : ℂ)*z^(-k) =
    ((geometricStripKernel a 0 k : ℝ) : ℂ)*(z⁻¹)^k
  rw [zpow_neg,inv_zpow]
  simp [geometricStripKernel, show -k ≤ 0 ↔ 0 ≤ k by omega]

/-- Count steps of the specified direction within a segment of the path. -/
def geometricIntervalCount (dir : ℕ → Bool) (b : Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, d+1 => (if dir s = b then 1 else 0) + geometricIntervalCount dir b (s+1) d

lemma shiftInvariant_geometricInterval {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (dir : ℕ → Bool) (s d : ℕ) :
    (latticeTransferInterval (fun i => geometricStepTransfer a ha ha' (dir i)) s d).shiftInvariant := by
  induction d generalizing s with
  | zero => exact shiftInvariant_latticeIdentity
  | succ d ih =>
    exact LatticeTransfer.shiftInvariant_compose (shiftInvariant_geometricStepTransfer ha ha' _)
      (ih (s+1))

theorem symbol_geometricInterval {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (dir : ℕ → Bool) (s d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (latticeTransferInterval (fun i => geometricStepTransfer a ha ha' (dir i)) s d).symbol z =
      (1-(a:ℂ)*z)⁻¹^(geometricIntervalCount dir true s d) *
        (1-(a:ℂ)/z)⁻¹^(geometricIntervalCount dir false s d) := by
  induction d generalizing s with
  | zero => simp [latticeTransferInterval, symbol_latticeIdentity, geometricIntervalCount]
  | succ d ih =>
    rw [latticeTransferInterval, LatticeTransfer.symbol_compose _ _
      (shiftInvariant_geometricInterval ha ha' dir (s+1) d) hz, ih]
    simp only [geometricIntervalCount]
    cases h : dir s
    · rw [symbol_geometricStepTransfer_false ha ha' hz]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, pow_add, pow_one]
      ring
    · rw [symbol_geometricStepTransfer_true ha ha' hz]
      simp only [Bool.true_eq_false, ↓reduceIte, zero_add, pow_add, pow_one]
      ring

/-- Fourier inversion of a lattice transfer with an absolutely summable row. -/
theorem LatticeTransfer.integral_symbol_eq (K : LatticeTransfer) (hK : K.shiftInvariant) (x y : ℤ) :
    (∫ t in pngAngularInterval, pngContourCircle 0 t^(x-y) * K.symbol (pngContourCircle 0 t)) =
      (2*Real.pi : ℂ) * (K x y : ℂ) := by
  let μ := (volume : Measure ℝ).restrict pngAngularInterval
  let Z := pngContourCircle 0
  let F (k : ℤ) (t : ℝ) := (K 0 k : ℂ) * Z t ^ (k+(x-y))
  have hZ (t : ℝ) : ‖Z t‖ = 1 := by simp [Z,norm_pngContourCircle]
  have hF (k : ℤ) : Integrable (F k) μ := by
    exact (continuous_const.mul ((continuous_pngContourCircle 0).zpow₀ _
      (fun t => Or.inl (pngContourCircle_ne_zero _ _)))).continuousOn.integrableOn_compact isCompact_Icc
  have hFn (k : ℤ) (t : ℝ) : ‖F k t‖ = K 0 k := by
    unfold F
    rw [norm_mul, norm_zpow, hZ, one_zpow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (K.nonneg _ _)]
  have hFsum : Summable (fun k => ∫ t, ‖F k t‖ ∂μ) := by
    simp_rw [hFn, integral_const, smul_eq_mul]
    exact (K.rowSummable 0).mul_left _
  have hE (t : ℝ) : Z t^(x-y)*K.symbol (Z t) = ∑' k, F k t := by
    unfold LatticeTransfer.symbol
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold F
    rw [zpow_add₀ (pngContourCircle_ne_zero _ _)]
    ring
  change (∫ t, Z t^(x-y)*K.symbol (Z t) ∂μ) = _
  simp_rw [hE]
  rw [← integral_tsum_of_summable_integral_norm hF hFsum]
  have hTerm (k : ℤ) : (∫ t, F k t ∂μ) =
      (K 0 k : ℂ)*(if k = y-x then (2*Real.pi : ℂ) else 0) := by
    unfold F μ Z
    rw [integral_const_mul, integral_pngContourCircle_zpow, if_congr (by omega : k+(x-y)=0 ↔ k=y-x) rfl rfl]
    split_ifs <;> push_cast <;> rfl
  simp_rw [hTerm]
  rw [tsum_eq_single (y-x), if_pos rfl, hK x y, mul_comm]
  intro k hk
  simp [hk]

end

end SixVertexJams.SchurProcess

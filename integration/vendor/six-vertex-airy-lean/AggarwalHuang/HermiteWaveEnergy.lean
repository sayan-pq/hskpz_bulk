import AggarwalHuang.HermiteWaveODE
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Oscillatory-zone Hermite wave energy estimate
-/

namespace AggarwalHuang

open Set

noncomputable section

def hermiteWaveFrequencySq (n : ℕ) (x : ℝ) : ℝ := (n:ℝ)+1/2-x^2/4

def hermiteWaveLogCorrection (n : ℕ) (x : ℝ) : ℝ :=
  -x/(8*hermiteWaveFrequencySq n x)

def hermiteWaveCorrectedDerivative (n : ℕ) (x : ℝ) : ℝ :=
  deriv (hermiteWave n) x+hermiteWaveLogCorrection n x*hermiteWave n x

def hermiteWaveEnergy (n : ℕ) (x : ℝ) : ℝ :=
  (hermiteWaveCorrectedDerivative n x^2+hermiteWaveFrequencySq n x*hermiteWave n x^2)/
    Real.sqrt (hermiteWaveFrequencySq n x)

def hermiteWaveAction (n : ℕ) (x : ℝ) : ℝ :=
  x/(8*hermiteWaveFrequencySq n x*Real.sqrt (hermiteWaveFrequencySq n x))

private theorem hasDerivAt_hermiteWaveFrequencySq (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteWaveFrequencySq n) (-x/2) x := by
  have h := (hasDerivAt_const x ((n:ℝ)+1/2)).sub (((hasDerivAt_id x).pow 2).div_const 4)
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

private theorem hasDerivAt_hermiteWaveLogCorrection (n : ℕ) (x : ℝ)
    (hx : 0 < hermiteWaveFrequencySq n x) :
    HasDerivAt (hermiteWaveLogCorrection n) (-1/(8*hermiteWaveFrequencySq n x)-
      x^2/(16*(hermiteWaveFrequencySq n x)^2)) x := by
  let p := hermiteWaveFrequencySq n x
  have hp : 0 < p := hx
  have h := (hasDerivAt_id x).neg.div ((hasDerivAt_hermiteWaveFrequencySq n x).const_mul 8)
    (mul_ne_zero (by norm_num) hp.ne')
  convert h using 1
  · rfl
  change -1/(8*p)-x^2/(16*p^2) = (-1*(8*p)-(-x)*(8*(-x/2)))/(8*p)^2
  field_simp
  ring

/-- A near-conserved energy for the Hermite wave in the region of positive
oscillator frequency. -/
theorem hasDerivAt_hermiteWaveEnergy (n : ℕ) (x : ℝ) (hx : 0 < hermiteWaveFrequencySq n x) :
    HasDerivAt (hermiteWaveEnergy n)
      (-(1/(8*hermiteWaveFrequencySq n x)+5*x^2/(64*(hermiteWaveFrequencySq n x)^2))*
        (2*hermiteWaveCorrectedDerivative n x*hermiteWave n x)/
          Real.sqrt (hermiteWaveFrequencySq n x)) x := by
  let p := hermiteWaveFrequencySq n x
  let r := Real.sqrt p
  let v := hermiteWave n x
  let d := deriv (hermiteWave n) x
  let q := hermiteWaveCorrectedDerivative n x
  have hp : 0 < p := hx
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr₂ : r^2 = p := Real.sq_sqrt hp.le
  have hv : HasDerivAt (hermiteWave n) d x := by
    rw [show d = _ from (hasDerivAt_hermiteWave n x).deriv]
    exact hasDerivAt_hermiteWave n x
  have hd : HasDerivAt (deriv (hermiteWave n)) (-p*v) x := hasDerivAt_hermiteWave_deriv n x
  have hq := hd.add ((hasDerivAt_hermiteWaveLogCorrection n x hx).mul hv)
  have h := ((hq.pow 2).add ((hasDerivAt_hermiteWaveFrequencySq n x).mul (hv.pow 2))).div
    ((hasDerivAt_hermiteWaveFrequencySq n x).sqrt hp.ne') hr.ne'
  convert h using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change -(1/(8*p)+5*x^2/(64*p^2))*(2*q*v)/r =
    ((2*q*(-p*v+((-1/(8*p)-x^2/(16*p^2))*v+(-x/(8*p))*d))+
      ((-x/2)*v^2+p*(2*v*d)))*r-(q^2+p*v^2)*((-x/2)/(2*r)))/r^2
  have heq : d = q + x/(8*p)*v := by
    change d = d+(-x/(8*p))*v+x/(8*p)*v
    ring
  rw [heq,← hr₂]
  field_simp
  ring

theorem hasDerivAt_hermiteWaveAction (n : ℕ) (x : ℝ) (hx : 0 < hermiteWaveFrequencySq n x) :
    HasDerivAt (hermiteWaveAction n)
      (1/(8*hermiteWaveFrequencySq n x*Real.sqrt (hermiteWaveFrequencySq n x))+
        3*x^2/(32*(hermiteWaveFrequencySq n x)^2*Real.sqrt (hermiteWaveFrequencySq n x))) x := by
  let p := hermiteWaveFrequencySq n x
  let r := Real.sqrt p
  have hp : 0 < p := hx
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr₂ : r^2 = p := Real.sq_sqrt hp.le
  have hp' := hasDerivAt_hermiteWaveFrequencySq n x
  have hden : 8*p*r ≠ 0 := by positivity
  have h := (hasDerivAt_id x).div ((hp'.const_mul 8).mul (hp'.sqrt hp.ne')) hden
  convert h using 1
  · rfl
  change 1/(8*p*r)+3*x^2/(32*p^2*r) =
    (1*(8*p*r)-x*((8*(-x/2))*r+8*p*((-x/2)/(2*r))))/(8*p*r)^2
  rw [← hr₂]
  field_simp
  ring

theorem hermiteWaveEnergy_nonneg (n : ℕ) (x : ℝ) (hx : 0 < hermiteWaveFrequencySq n x) :
    0 ≤ hermiteWaveEnergy n x := by
  unfold hermiteWaveEnergy
  positivity

private theorem abs_deriv_hermiteWaveEnergy_le (n : ℕ) (x : ℝ)
    (hx : 0 < hermiteWaveFrequencySq n x) :
    |deriv (hermiteWaveEnergy n) x| ≤
      deriv (hermiteWaveAction n) x * hermiteWaveEnergy n x := by
  let p := hermiteWaveFrequencySq n x
  let r := Real.sqrt p
  let v := hermiteWave n x
  let q := hermiteWaveCorrectedDerivative n x
  have hp : 0 < p := hx
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr₂ : r^2 = p := Real.sq_sqrt hp.le
  have hCouple : 2*|q| * |v| ≤ (q^2+p*v^2)/r := by
    apply (le_div_iff₀ hr).mpr
    rw [← hr₂,← sq_abs q,← sq_abs v]
    nlinarith only [sq_nonneg (|q|-r*|v|)]
  rw [(hasDerivAt_hermiteWaveEnergy n x hx).deriv,(hasDerivAt_hermiteWaveAction n x hx).deriv]
  change |-(1/(8*p)+5*x^2/(64*p^2))*(2*q*v)/r| ≤
    (1/(8*p*r)+3*x^2/(32*p^2*r))*((q^2+p*v^2)/r)
  have hRate : (1/(8*p)+5*x^2/(64*p^2))/r ≤ 1/(8*p*r)+3*x^2/(32*p^2*r) := by
    rw [add_div, div_div, div_div]
    apply add_le_add_right
    have hden : 0 ≤ 64*p^2*r := by positivity
    rw [show 32*p^2*r = (64*p^2*r)/2 by ring, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg x]) hden
  calc
    _ = (1/(8*p)+5*x^2/(64*p^2))/r*(2*|q| * |v|) := by
      rw [abs_div,abs_mul,abs_neg,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg hr.le,abs_of_nonneg (by positivity : 0 ≤ 1/(8*p)+5*x^2/(64*p^2))]
      ring
    _ ≤ _ := mul_le_mul hRate hCouple (by positivity) (by positivity)

/-- Integrating the energy derivative gives two-sided deterministic
control all the way from the origin to the specified bulk point. -/
theorem hermiteWaveEnergy_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hPositive : 0 < hermiteWaveFrequencySq n x) :
    hermiteWaveEnergy n 0*Real.exp (-hermiteWaveAction n x) ≤ hermiteWaveEnergy n x ∧
      hermiteWaveEnergy n x ≤ hermiteWaveEnergy n 0*Real.exp (hermiteWaveAction n x) := by
  let E := hermiteWaveEnergy n
  let A := hermiteWaveAction n
  have hP (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < hermiteWaveFrequencySq n t := by
    unfold hermiteWaveFrequencySq at hPositive ⊢
    have hSq := pow_le_pow_left₀ ht.1 ht.2 2
    linarith
  have hE (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt E (deriv E t) t := by
    have h := hasDerivAt_hermiteWaveEnergy n t (hP t ht)
    rw [h.deriv]
    exact h
  have hA (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt A (deriv A t) t := by
    have h := hasDerivAt_hermiteWaveAction n t (hP t ht)
    rw [h.deriv]
    exact h
  let L (t : ℝ) := E t*Real.exp (A t)
  let U (t : ℝ) := E t*Real.exp (-A t)
  have hL (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt L
      ((deriv E t+deriv A t*E t)*Real.exp (A t)) t := by
    convert (hE t ht).mul (hA t ht).exp using 1
    ring
  have hU (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt U
      ((deriv E t-deriv A t*E t)*Real.exp (-A t)) t := by
    convert (hE t ht).mul (hA t ht).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have hA₀ : A 0 = 0 := by simp [A,hermiteWaveAction]
  have hMono : MonotoneOn L (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun _ ht => (hL _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (hL t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    have hd := (abs_le.mp (abs_deriv_hermiteWaveEnergy_le n t (hP t (interior_subset ht)))).1
    exact mul_nonneg (by linarith only [hd]) (Real.exp_nonneg _)
  have hAnti : AntitoneOn U (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x)
      (fun _ ht => (hU _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (hU t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    have hd := (abs_le.mp (abs_deriv_hermiteWaveEnergy_le n t (hP t (interior_subset ht)))).2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hd]) (Real.exp_nonneg _)
  have hl := hMono (show 0 ∈ Icc 0 x from ⟨le_rfl,hx⟩) (show x ∈ Icc 0 x from ⟨hx,le_rfl⟩) hx
  have hu := hAnti (show 0 ∈ Icc 0 x from ⟨le_rfl,hx⟩) (show x ∈ Icc 0 x from ⟨hx,le_rfl⟩) hx
  dsimp only [L,U] at hl hu
  rw [hA₀,Real.exp_zero,mul_one] at hl
  rw [hA₀,neg_zero,Real.exp_zero,mul_one] at hu
  refine ⟨?_,?_⟩
  · rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr hl
  · rw [Real.exp_neg,← div_eq_mul_inv] at hu
    exact (div_le_iff₀ (Real.exp_pos _)).mp hu

end
end AggarwalHuang

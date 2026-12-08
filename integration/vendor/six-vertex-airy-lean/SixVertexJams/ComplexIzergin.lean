import SixVertexJams.Izergin
import SixVertexJams.SpectralMeasure
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The complex-shift Izergin–Korepin formula, continued from the real
identity along the complex line joining the real parts to the given shifts.
Both sides of the cleared identity are entire on this line. -/

namespace SixVertexJams.Inhomogeneous.ComplexShift

open Filter Set
open scoped BigOperators Topology

noncomputable section

def aAt (P : Spectral.Parameters) (z : ℂ) : ℂ :=
  Spectral.complexSine P.regime ((P.gammaMinus : ℂ) - z)

def bAt (P : Spectral.Parameters) (z : ℂ) : ℂ :=
  Spectral.complexSine P.regime ((P.gammaPlus : ℂ) + z)

def siteWeight (P : Spectral.Parameters) (z : ℂ) (o : Occupation) : ℂ :=
  if o.west = o.east then
    if o.west = o.south then aAt P z else bAt P z
  else P.c

/-- Sum of complex vertex-weight products over the domain-wall configurations. -/
def partition (P : Spectral.Parameters) {N : ℕ} (xi zeta : Fin N → ℂ) : ℂ :=
  ∑ σ : Configuration N, ∏ i, ∏ j, siteWeight P (xi i + zeta j) (σ.val.occupation i j)

def vandermonde {N : ℕ} (r : Spectral.Regime) (z : Fin N → ℂ) : ℂ :=
  ∏ i : Fin N, ∏ j : Fin N, if i < j then Spectral.complexSine r (z j - z i) else 1

def denominator (P : Spectral.Parameters) {N : ℕ} (xi zeta : Fin N → ℂ) : ℂ :=
  vandermonde P.regime xi * vandermonde P.regime zeta

def cellProduct (P : Spectral.Parameters) (z : ℂ) : ℂ := aAt P z * bAt P z

def clearedMatrix (P : Spectral.Parameters) {N : ℕ} (xi zeta : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => (P.c : ℂ) * ∏ k ∈ Finset.univ.erase j, cellProduct P (xi i + zeta k)

private theorem sine_ofReal (r : Spectral.Regime) (x : ℝ) :
    Spectral.complexSine r (x : ℂ) = (Spectral.sine r x : ℂ) := by
  cases r <;> simp [Spectral.complexSine, Spectral.sine]

private theorem aAt_ofReal (P : Spectral.Parameters) (x : ℝ) :
    aAt P (x : ℂ) = (P.aAt x : ℂ) := by
  rw [aAt, ← Complex.ofReal_sub, sine_ofReal, Spectral.Parameters.aAt]

private theorem bAt_ofReal (P : Spectral.Parameters) (x : ℝ) :
    bAt P (x : ℂ) = (P.bAt x : ℂ) := by
  rw [bAt, ← Complex.ofReal_add, sine_ofReal, Spectral.Parameters.bAt]

private theorem siteWeight_ofReal (P : Spectral.Parameters) (x : ℝ) (o : Occupation) :
    siteWeight P (x : ℂ) o = (Deletion.spectralWeight P x o : ℂ) := by
  unfold siteWeight Deletion.spectralWeight
  split_ifs <;> simp [aAt_ofReal, bAt_ofReal]

private theorem real_identity (P : Spectral.Parameters) {N : ℕ} (x y : Fin N → ℝ) :
    partition P (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) *
      denominator P (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) =
    (clearedMatrix P (fun i => (x i : ℂ)) (fun i => (y i : ℂ))).det := by
  have hp : partition P (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) =
      (Inhomogeneous.partition P x y : ℂ) := by
    simp only [partition, Inhomogeneous.partition, Inhomogeneous.weight, Complex.ofReal_sum,
      Complex.ofReal_prod, ← Complex.ofReal_add, siteWeight_ofReal]
  have hv (z : Fin N → ℝ) : vandermonde P.regime (fun i => (z i : ℂ)) =
      (Inhomogeneous.vandermonde P.regime z : ℂ) := by
    simp only [vandermonde, Inhomogeneous.vandermonde, Complex.ofReal_prod,
      ← Complex.ofReal_sub, sine_ofReal, apply_ite, Complex.ofReal_one]
  have hm : clearedMatrix P (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) =
      (Inhomogeneous.clearedMatrix P x y).map Complex.ofRealHom := by
    ext i j
    simp only [clearedMatrix, Inhomogeneous.clearedMatrix, Matrix.of_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Inhomogeneous.cellProduct, cellProduct, Complex.ofReal_mul,
      Complex.ofReal_prod, ← Complex.ofReal_add, aAt_ofReal, bAt_ofReal]
  rw [hp, denominator, hv, hv, hm]
  rw [show ((Inhomogeneous.clearedMatrix P x y).map Complex.ofRealHom).det =
    Complex.ofRealHom (Inhomogeneous.clearedMatrix P x y).det from
      (RingHom.map_det Complex.ofRealHom _).symm]
  exact congrArg Complex.ofReal (Inhomogeneous.partition_mul_denominator_eq_numerator P x y) |>
    fun h => by simpa only [Inhomogeneous.denominator, Inhomogeneous.numerator,
      Complex.ofRealHom_eq_coe, Complex.ofReal_mul] using h

private def line (z t : ℂ) : ℂ := (z.re : ℂ) + t * (z.im : ℂ)

private theorem line_I (z : ℂ) : line z Complex.I = z := by
  rw [line, mul_comm, Complex.re_add_im]

private theorem siteWeight_diff (P : Spectral.Parameters) (o : Occupation)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun t => siteWeight P (f t) o) := by
  have hsin : Differentiable ℂ (Spectral.complexSine P.regime) := by
    cases P.regime <;> simp only [Spectral.complexSine] <;> fun_prop
  unfold siteWeight
  split_ifs <;> first | exact differentiable_const _ | (simp only [aAt, bAt]; fun_prop)

/-- At arbitrary complex shifts, including coincident rows, columns, or
freezing cells, the partition sum times both sine Vandermondes equals
the row-cleared determinant. -/
theorem partition_mul_denominator_eq_det (P : Spectral.Parameters) {N : ℕ}
    (xi zeta : Fin N → ℂ) :
    partition P xi zeta * denominator P xi zeta = (clearedMatrix P xi zeta).det := by
  let f := fun t : ℂ => partition P (fun i => line (xi i) t) (fun j => line (zeta j) t) *
    denominator P (fun i => line (xi i) t) (fun j => line (zeta j) t)
  let g := fun t : ℂ => (clearedMatrix P (fun i => line (xi i) t) (fun j => line (zeta j) t)).det
  have hsin : Differentiable ℂ (Spectral.complexSine P.regime) := by
    cases P.regime <;> simp only [Spectral.complexSine] <;> fun_prop
  have hl (z : ℂ) : Differentiable ℂ (line z) := by unfold line; fun_prop
  have hv (z : Fin N → ℂ) : Differentiable ℂ (fun t => vandermonde P.regime (fun i => line (z i) t)) := by
    unfold vandermonde
    apply Differentiable.fun_finset_prod
    intro i _
    apply Differentiable.fun_finset_prod
    intro j _
    split_ifs <;> fun_prop
  have hf : Differentiable ℂ f := by
    dsimp only [f, denominator]
    apply Differentiable.mul _ ((hv xi).mul (hv zeta))
    unfold partition
    apply Differentiable.fun_sum
    intro σ _
    apply Differentiable.fun_finset_prod
    intro i _
    apply Differentiable.fun_finset_prod
    intro j _
    exact siteWeight_diff P _ ((hl _).add (hl _))
  have hg : Differentiable ℂ g := by
    simp only [g, Matrix.det_apply', clearedMatrix, Matrix.of_apply, cellProduct, aAt, bAt]
    fun_prop
  have hr (t : ℝ) : f (t : ℂ) = g (t : ℂ) := by
    simpa only [f, g, line, Complex.ofReal_add, Complex.ofReal_mul] using
      real_identity P (fun i => (xi i).re + t * (xi i).im) (fun j => (zeta j).re + t * (zeta j).im)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.mono_left
          (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact Complex.ofReal_ne_zero.mpr h
  have he : f = g := AnalyticOnNhd.eq_of_frequently_eq
    (fun t _ => hf.analyticAt t) (fun t _ => hg.analyticAt t) (z₀ := 0)
    (ht.frequently (Frequently.of_forall hr))
  simpa only [f, g, line_I] using congrFun he Complex.I

/-- The usual complex Izergin determinant on its domain of definition.
The preceding cleared identity also covers zeros of the denominators. -/
theorem partition_eq_izergin (P : Spectral.Parameters) {N : ℕ} (xi zeta : Fin N → ℂ)
    (hV : denominator P xi zeta ≠ 0) (hC : ∀ i j, cellProduct P (xi i + zeta j) ≠ 0) :
    partition P xi zeta =
      ((∏ i : Fin N, ∏ j : Fin N, cellProduct P (xi i + zeta j)) *
        (Matrix.of fun i j => Spectral.complexKernel P (xi i + zeta j)).det) /
        denominator P xi zeta := by
  let K : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => Spectral.complexKernel P (xi i + zeta j)
  let rowFactor (i : Fin N) := ∏ k : Fin N, cellProduct P (xi i + zeta k)
  have hk (z : ℂ) : Spectral.complexKernel P z = (P.c : ℂ) / cellProduct P z := by
    unfold Spectral.complexKernel
    rw [← Complex.ofReal_add, sine_ofReal]
    rfl
  have hClear : clearedMatrix P xi zeta = Matrix.of (fun i j => rowFactor i * K i j) := by
    ext i j
    change (P.c : ℂ) * (∏ k ∈ Finset.univ.erase j, cellProduct P (xi i + zeta k)) =
      rowFactor i * Spectral.complexKernel P (xi i + zeta j)
    rw [hk]
    unfold rowFactor
    rw [← Finset.mul_prod_erase Finset.univ (fun k => cellProduct P (xi i + zeta k)) (Finset.mem_univ j)]
    field_simp [hC i j]
  apply (eq_div_iff hV).mpr
  rw [partition_mul_denominator_eq_det, hClear, Matrix.det_mul_column]

end

end SixVertexJams.Inhomogeneous.ComplexShift

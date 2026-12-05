module

public import HalfSpaceKPZ.Polymer.VerticalContourShift
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.DSlope

/-! # The simple residues in the finite log-gamma Mellin kernel -/

public section

open Filter Finset Real MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The log-gamma Mellin factor in the contour with poles at the row parameters. -/
@[expose] noncomputable def logGammaMellinFactor {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((log r:ℂ)*w)*(∏ j, Complex.Gamma ((ν j:ℂ)-w))*
    ∏ j, (Complex.Gamma (w-(α j:ℂ)))⁻¹

/-- Reflection across the sine pole leaves this analytic profile. -/
@[expose] noncomputable def logGammaResidueProfile {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (i : Fin d)
    (w : ℂ) : ℂ :=
  Complex.exp ((log r:ℂ)*w)*(∏ j, Complex.Gamma ((ν j:ℂ)-w))*
    ((Complex.Gamma (1+(α i:ℂ)-w))*∏ j ∈ univ.erase i, (Complex.Gamma (w-(α j:ℂ)))⁻¹)

/-- Exact reflection of the Mellin factor after fixing a row node. -/
theorem logGammaMellinFactor_mul_sine_eq {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (i : Fin d)
    {w : ℂ} (hw : α i-1 < w.re) (hne : w ≠ (α i:ℂ)) :
    ((π:ℂ)/Complex.sin ((π:ℂ)*((α i:ℂ)-w)))*logGammaMellinFactor α ν r w =
      -logGammaResidueProfile α ν r i w := by
  let z := w-(α i:ℂ)
  have hG : Complex.Gamma z ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro k hk
    cases k with
    | zero =>
      rw [Nat.cast_zero,neg_zero] at hk
      exact hne (sub_eq_zero.mp hk)
    | succ k =>
      have hh := congrArg Complex.re hk
      simp only [z,Complex.sub_re,Complex.ofReal_re,Complex.neg_re,Nat.cast_succ,
        Complex.add_re,Complex.natCast_re,Complex.one_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR : ((π:ℂ)/Complex.sin ((π:ℂ)*((α i:ℂ)-w)))*(Complex.Gamma z)⁻¹ =
      -Complex.Gamma (1+(α i:ℂ)-w) := by
    rw [show (α i:ℂ)-w = -z by unfold z; ring,mul_neg,Complex.sin_neg,div_neg,
      ← Complex.Gamma_mul_Gamma_one_sub,neg_mul,neg_inj]
    rw [mul_comm (Complex.Gamma z),mul_assoc,mul_inv_cancel₀ hG,mul_one]
    congr 1
    unfold z
    ring
  unfold logGammaMellinFactor logGammaResidueProfile
  rw [← prod_erase_mul univ (fun j ↦ (Complex.Gamma (w-(α j:ℂ)))⁻¹) (mem_univ i)]
  calc
    _ = (Complex.exp ((log r:ℂ)*w)*(∏ j, Complex.Gamma ((ν j:ℂ)-w)))*
        (((π:ℂ)/Complex.sin ((π:ℂ)*((α i:ℂ)-w)))*(Complex.Gamma z)⁻¹)*
        ∏ j ∈ univ.erase i, (Complex.Gamma (w-(α j:ℂ)))⁻¹ := by ring
    _ = _ := by rw [hR]; ring

/-- The reflected profile vanishes at all other nodes. -/
theorem logGammaResidueProfile_eq_zero_of_ne {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) {i j : Fin d}
    (hij : i ≠ j) : logGammaResidueProfile α ν r i (α j:ℂ) = 0 := by
  unfold logGammaResidueProfile
  have hp : (∏ k ∈ univ.erase i, (Complex.Gamma ((α j:ℂ)-(α k:ℂ)))⁻¹) = 0 := by
    apply prod_eq_zero (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
    simp
  rw [hp,mul_zero,mul_zero]

/-- Above the row nodes and below the Gamma poles the reflected profile
is analytic. Its reciprocal Gamma factors are entire. -/
theorem analyticAt_logGammaResidueProfile {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (i : Fin d)
    {w : ℂ} (hν : ∀ j, w.re < ν j) (hα : w.re < 1+α i) :
    AnalyticAt ℂ (logGammaResidueProfile α ν r i) w := by
  let S : Set ℂ := {z | (∀ j, z.re < ν j) ∧ z.re < 1+α i}
  have hS : IsOpen S := by
    rw [show S = ((⋂ j, {z : ℂ | z.re < ν j}) ∩ {z : ℂ | z.re < 1+α i}) by
      ext z
      simp [S]]
    exact (isOpen_iInter_of_finite fun j ↦ isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hD : DifferentiableOn ℂ (logGammaResidueProfile α ν r i) S := by
    intro z hz
    have hk (u : ℂ) (hu : 0 < u.re) : DifferentiableAt ℂ Complex.Gamma u := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have hh := congrArg Complex.re hm
      simp only [Complex.neg_re,Complex.natCast_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hνz : ∀ j, z.re < ν j := hz.1
    have hαz : z.re < 1+α i := hz.2
    have h₁ (j : Fin d) : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((ν j:ℂ)-w)) z :=
      (hk _ (by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr (hνz j))).comp z
        (by fun_prop)
    have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1+(α i:ℂ)-w)) z :=
      (hk _ (by simpa only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re]
        using sub_pos.mpr hαz)).comp z (by fun_prop)
    have h₃ (j : Fin d) : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (w-(α j:ℂ)))⁻¹) z :=
      Complex.differentiable_one_div_Gamma.differentiableAt.comp z (by fun_prop)
    apply DifferentiableAt.differentiableWithinAt
    unfold logGammaResidueProfile
    fun_prop
  exact hD.analyticAt (hS.mem_nhds ⟨hν,hα⟩)

/-- The reflected fixed-node entry. It agrees with the original
sine-and-Gamma entry away from the row nodes. -/
@[expose] noncomputable def logGammaFixedNodeEntry {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (i j : Fin d)
    (w : ℂ) : ℂ :=
  -logGammaResidueProfile α ν r i w/(w-(α j:ℂ))

/-- Moving the finite log-gamma fixed-node entry from the right contour to
the left crosses precisely its diagonal residue. -/
theorem logGammaFixedNodeEntry_integral_sub {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (i j : Fin d)
    {a b : ℝ} (ha : a < α j) (hb : α j < b) (hν : ∀ k, b < ν k) (hα : b < 1+α i)
    (hA : Integrable (fun v : ℝ ↦ logGammaFixedNodeEntry α ν r i j ((a:ℂ)+(v:ℂ)*Complex.I)))
    (hB : Integrable (fun v : ℝ ↦ logGammaFixedNodeEntry α ν r i j ((b:ℂ)+(v:ℂ)*Complex.I)))
    (hI : ∀ t : ℝ, t ≠ 0 → IntervalIntegrable
      (fun u : ℝ ↦ logGammaFixedNodeEntry α ν r i j ((u:ℂ)+(t:ℂ)*Complex.I)) volume a b)
    (hLo : Tendsto (fun n : ℕ ↦ ∫ u in a..b,
      logGammaFixedNodeEntry α ν r i j ((u:ℂ)+(-(n:ℝ):ℂ)*Complex.I)) atTop (𝓝 0))
    (hHi : Tendsto (fun n : ℕ ↦ ∫ u in a..b,
      logGammaFixedNodeEntry α ν r i j ((u:ℂ)+(n:ℂ)*Complex.I)) atTop (𝓝 0)) :
    (∫ v : ℝ, logGammaFixedNodeEntry α ν r i j ((b:ℂ)+(v:ℂ)*Complex.I)) -
      (∫ v : ℝ, logGammaFixedNodeEntry α ν r i j ((a:ℂ)+(v:ℂ)*Complex.I)) =
      -(2*π:ℝ)*(if i = j then logGammaResidueProfile α ν r i (α i:ℂ) else 0) := by
  let H := logGammaResidueProfile α ν r i
  let c := (α j:ℂ)
  let g (w : ℂ) := -dslope H c w
  have hD : DifferentiableOn ℂ g {w | a ≤ w.re ∧ w.re ≤ b} := by
    intro w hw
    exact (((analyticAt_logGammaResidueProfile α ν r i (fun k ↦ hw.2.trans_lt (hν k))
      (hw.2.trans_lt hα)).dslope c).neg).differentiableAt.differentiableWithinAt
  have hEq (w : ℂ) (hw : w ≠ c) :
      g w = logGammaFixedNodeEntry α ν r i j w-(-H c)*(w-c)⁻¹ := by
    unfold g logGammaFixedNodeEntry
    rw [dslope_of_ne _ hw,slope_def_field,sub_div,div_eq_mul_inv,div_eq_mul_inv]
    ring
  have h := verticalIntegral_sub_eq_of_single_real_pole ha hb (-H c) hEq hD hA hB hI hLo hHi
  by_cases hij : i = j
  · subst j
    simpa only [c,H,ite_true,mul_neg,neg_mul] using h
  · simpa only [c,H,ite_eq_right hij,logGammaResidueProfile_eq_zero_of_ne α ν r hij,
      neg_zero,mul_zero] using h

end HalfSpaceKPZ.Polymer

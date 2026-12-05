module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsGreene
public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsSoftMesh
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaInterpolation

/-! # Measurable parity-centered profiles of the actual half-space array -/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem measurable_halfSpaceGibbsArray (T : ℕ) (θ α : ℝ) : Measurable (halfSpaceGibbsArray T θ α) := by
  apply (measurePreserving_log_grskReflectedTrapezoid (T:ℤ) 0).measurable.comp
  apply Measurable.of_eval
  intro i
  unfold halfSpaceGibbsArrayInput
  apply Measurable.log
  apply Measurable.const_mul
  unfold halfWeights
  split_ifs
  · exact measurable_environment_bulkWeight _
  · exact measurable_environment_boundaryWeight _ _ _
  · exact measurable_const

/-- The actual centered staggered site on line `k`. -/
@[expose] noncomputable def halfSpaceGibbsCenteredSite (T : ℕ) (θ α c : ℝ) (d k : ℕ) (ω : Environment) : ℝ :=
  centeredZigzagLogLineValue T θ c (halfSpaceGibbsArray T θ α ω) d k

theorem measurable_halfSpaceGibbsCenteredSite (T : ℕ) (θ α c : ℝ) (d k : ℕ) :
    Measurable (halfSpaceGibbsCenteredSite T θ α c d k) := by
  have hBase : Measurable (fun ω ↦ triangularLogLineValue T (halfSpaceGibbsArray T θ α ω) d k) := by
    unfold triangularLogLineValue
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_halfSpaceGibbsArray T θ α)
    · exact measurable_const
  exact (hBase.add_const c).sub_const _

theorem halfSpaceGibbsCenteredSite_eq (T : ℕ) (θ α c : ℝ) (d k : ℕ) (ω : Environment) (h : d+2*k ≤ 2*T) :
    halfSpaceGibbsCenteredSite T θ α c d k ω =
      halfSpaceGibbsLines T θ α ω ⟨(d,k),h⟩+c-(if d%2 = 0 then 0 else log θ) := by
  unfold halfSpaceGibbsCenteredSite centeredZigzagLogLineValue triangularLogLineValue halfSpaceGibbsLines
  rw [dite_eq_left h]

/-- Linear interpolation with constant continuation at both ends of the
finite staggered line. Its physical mesh is chosen before taking limits. -/
@[expose] noncomputable def halfSpaceGibbsLineProfile (T : ℕ) (θ α c δ : ℝ) (k : ℕ)
    (ω : Environment) : C(ℝ,ℝ) :=
  let X (d : ℕ) := halfSpaceGibbsCenteredSite T θ α c d k
  ContinuousMap.const ℝ (X 0 ω)+polygonalFreeWalk (fun i ω ↦ X (i+1) ω-X i ω) (2*T-2*k) δ 0 ω

theorem measurable_halfSpaceGibbsLineProfile (T : ℕ) (θ α c δ : ℝ) (k : ℕ) :
    Measurable (halfSpaceGibbsLineProfile T θ α c δ k) := by
  let X (d : ℕ) := halfSpaceGibbsCenteredSite T θ α c d k
  have mX (d : ℕ) : Measurable (X d) := measurable_halfSpaceGibbsCenteredSite T θ α c d k
  have mW := measurable_polygonalFreeWalk (fun i ω ↦ X (i+1) ω-X i ω)
    (fun i ↦ (mX (i+1)).sub (mX i)) (2*T-2*k) δ 0
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (mX 0).add ((ContinuousMap.measurable_eval x).comp mW)

theorem halfSpaceGibbsLineProfile_apply_grid (T : ℕ) (θ α c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (d k : ℕ) (h : d+2*k ≤ 2*T) (ω : Environment) :
    halfSpaceGibbsLineProfile T θ α c δ k ω (δ*d) = halfSpaceGibbsCenteredSite T θ α c d k ω := by
  let X (i : ℕ) := halfSpaceGibbsCenteredSite T θ α c i k
  have hD : d ≤ 2*T-2*k := by omega
  have hT : δ*(d:ℝ) ≤ δ*((2*T-2*k:ℕ):ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hδ.le
  have hW := polygonalFreeWalk_apply_floor (fun i ω ↦ X (i+1) ω-X i ω) (2*T-2*k) hδ 0 ω
    (show 0 ≤ δ*(d:ℝ) by positivity) hT
  change X 0 ω+polygonalFreeWalk _ _ δ 0 ω (δ*d) = _
  rw [hW,mul_div_cancel_left₀ _ hδ.ne',Nat.floor_natCast,sub_self,zero_mul,add_zero,zero_add,
    Finset.sum_range_sub (fun i ↦ X i ω)]
  ring

/-- At fixed continuum time the line takes its values at lattice sites
`d / √N`, with the parity offset removed from the log weight. -/
@[expose] noncomputable def halfSpaceIntermediateLineProfile (N : ℕ) (α t : ℝ) (k : ℕ)
    (ω : Environment) : C(ℝ,ℝ) :=
  let T := ⌊t*N/2⌋₊
  halfSpaceGibbsLineProfile T (latticeTheta N) α ((T+1:ℕ)*log N) (sqrt N)⁻¹ k ω

theorem measurable_halfSpaceIntermediateLineProfile (N : ℕ) (α t : ℝ) (k : ℕ) :
    Measurable (halfSpaceIntermediateLineProfile N α t k) :=
  measurable_halfSpaceGibbsLineProfile _ _ _ _ _ _

end HalfSpaceKPZ.Polymer

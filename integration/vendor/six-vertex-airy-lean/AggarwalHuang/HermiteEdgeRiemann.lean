import AggarwalHuang.HermiteMesh
import AggarwalHuang.HermiteEdgeTailSummation

/-!
# Compact spectral windows in the Hermite edge limit
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Airy
open scoped Topology

noncomputable section

def spectralMeshDegree (forward : Bool) (n : ℕ) (z : ℝ) : ℕ :=
  if forward then n + spectralMeshIndex (hermiteEdgeStep n) z
  else n - (spectralMeshIndex (hermiteEdgeStep n) z + 1)

abbrev spectralMeshValid (forward : Bool) (n j : ℕ) : Prop :=
  forward = true ∨ j < n

def hermiteMeshTerm (forward : Bool) (n : ℕ) (d x y z : ℝ) : ℝ :=
  if spectralMeshValid forward n (spectralMeshIndex (hermiteEdgeStep n) z) then
    hermiteSpectralTerm n (spectralMeshDegree forward n z) d x y else 0

def spectralMeshSigned (forward : Bool) (z : ℝ) : ℝ :=
  if forward then -z else z

def airySpectralIntegrand (forward : Bool) (d x y z : ℝ) : ℝ :=
  Real.exp (d*spectralMeshSigned forward z) *
    ai (x+spectralMeshSigned forward z)*ai (y+spectralMeshSigned forward z)

private theorem hermiteEdgeStep_tendsto_zero :
    Tendsto hermiteEdgeStep atTop (𝓝 (0:ℝ)) :=
  tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds

theorem spectralDegree_valid_on_compact (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (0:ℝ) R,
      spectralMeshIndex (hermiteEdgeStep n) z + 1 < n := by
  have hNh : Tendsto (fun n : ℕ => (n:ℝ)*hermiteEdgeStep n) atTop atTop := by
    have h := (tendsto_rpow_atTop (show 0 < (2/3:ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    exact (calc
      (n:ℝ)*hermiteEdgeStep n = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1/3:ℝ)) := by rw [Real.rpow_one,hermiteEdgeStep]
      _ = (n:ℝ)^(2/3:ℝ) := by rw [← Real.rpow_add hN]; norm_num).symm
  filter_upwards [eventually_gt_atTop 0, hNh.eventually_gt_atTop (R+2),
    hermiteEdgeStep_tendsto_zero.eventually_le_const (show (0:ℝ)<1 by norm_num)] with n hn hNh hH
  intro z hz
  have hh := hermiteEdgeStep_pos hn
  have h := (le_div_iff₀ hh).mp (Nat.floor_le (show 0 ≤ z/hermiteEdgeStep n by exact div_nonneg hz.1 hh.le))
  have hZ : (((spectralMeshIndex (hermiteEdgeStep n) z:ℕ):ℝ)+1)*hermiteEdgeStep n < n*hermiteEdgeStep n := by
    change R+2 < (n:ℝ)*hermiteEdgeStep n at hNh
    dsimp only [spectralMeshIndex]
    nlinarith only [h,hz.2,hNh,hH]
  have hAux := (mul_lt_mul_iff_of_pos_right hh).mp hZ
  exact_mod_cast hAux

theorem tendsto_spectralMeshOffset (forward : Bool) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => spectralEdgeOffset n (spectralMeshDegree forward n z)) atTop
      (𝓝 (spectralMeshSigned forward z)) := by
  have hF := tendsto_hermiteEdge_meshFloor_mul hz
  cases forward
  · have h := hF.add hermiteEdgeStep_tendsto_zero
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [spectralDegree_valid_on_compact z] with n hN
    have h := (hN z ⟨hz,le_rfl⟩).le
    unfold spectralMeshDegree spectralEdgeOffset
    simp only [Bool.false_eq_true,if_false,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    dsimp only [spectralMeshIndex]
    ring
  · have h := hF.neg
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [spectralMeshDegree,spectralEdgeOffset,if_true,Nat.cast_add,spectralMeshIndex]
    ring

/-- Each point in a positive spectral mesh converges to the
corresponding signed Airy spectral integrand. -/
theorem tendsto_hermiteMeshTerm (forward : Bool) (d x y : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => hermiteMeshTerm forward n d x y z) atTop
      (𝓝 (airySpectralIntegrand forward d x y z)) := by
  have hOff := tendsto_spectralMeshOffset forward hz
  have hW := (Real.continuous_exp.tendsto _).comp (hOff.const_mul d)
  have hX := tendsto_hermiteEdgeTransplanted hOff x
  have hY := tendsto_hermiteEdgeTransplanted hOff y
  refine ((hW.mul hX).mul hY).congr' ?_
  filter_upwards [spectralDegree_valid_on_compact z] with n hV
  have hF : spectralMeshValid forward n (spectralMeshIndex (hermiteEdgeStep n) z) :=
    (show forward = true ∨ spectralMeshIndex (hermiteEdgeStep n) z < n from
      Or.inr (by have h := hV z ⟨hz,le_rfl⟩; omega))
  simp only [hermiteMeshTerm,if_pos hF,hermiteSpectralTerm,Function.comp_def]

theorem measurable_hermiteMeshTerm (forward : Bool) (n : ℕ) (d x y : ℝ) :
    Measurable (hermiteMeshTerm forward n d x y) := by
  let F (k : ℕ) := if spectralMeshValid forward n k then
    hermiteSpectralTerm n (if forward then n+k else n-(k+1)) d x y else 0
  exact (measurable_of_countable F).comp (measurable_spectralMeshIndex _)

end

end AggarwalHuang

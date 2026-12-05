module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Convergence of Schwartz functions with common compact support -/

public section

open Filter Metric Set
open scoped ContDiff SchwartzMap Topology

namespace HalfSpaceKPZ.Polymer

/-- The spatial derivatives of a jointly smooth function depend
continuously on the spatial and parameter variables. -/
theorem continuous_iteratedFDeriv_fiber {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × E → F} (hG : ContDiff ℝ ∞ G) (n : ℕ) :
    Continuous (fun p : P × E ↦ iteratedFDeriv ℝ n (fun x : E ↦ G (p.1,x)) p.2) := by
  let J := ContinuousLinearMap.inr ℝ P E
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin n ↦ J)
  have h (p : P × E) : iteratedFDeriv ℝ n (fun x : E ↦ G (p.1,x)) p.2 =
      C (iteratedFDeriv ℝ n G p) := by
    let H (x : P × E) := G (x+(p.1,0))
    have hH : ContDiff ℝ ∞ H := hG.comp (contDiff_id.add contDiff_const)
    have he : (fun x : E ↦ G (p.1,x)) = H ∘ J := by
      funext x
      simp [H,J,Function.comp_apply]
    rw [he,J.iteratedFDeriv_comp_right hH _ (by exact_mod_cast le_top)]
    unfold H
    rw [iteratedFDeriv_comp_add_right]
    have heq : J p.2+(p.1,0) = p := by simp [J]
    rw [heq]
    rfl
  simp_rw [h]
  exact C.continuous.comp (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-- On a common compact spatial support, joint continuity of all spatial
derivatives gives convergence in Schwartz space. -/
theorem tendsto_schwartz_of_compact_support {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} {p : P} (hp : p ∈ U) {K : Set E} (hK : IsCompact K)
    (φ : P → 𝓢(E,F)) (hSupp : ∀ u ∈ U, tsupport (φ u : E → F) ⊆ K)
    (hDer : ∀ n : ℕ, ContinuousOn (fun q : P × E ↦ iteratedFDeriv ℝ n (φ q.1) q.2) (U.prod K)) :
    Tendsto φ (𝓝[U] p) (𝓝 (φ p)) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k,n⟩ δ hδ
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (id : E → E) K)
  let M := 1+|R|
  have hM : 0 < M := by unfold M; positivity
  have hX (x : E) (hx : x ∈ K) : ‖x‖ ≤ M :=
    (hR x hx).trans (by unfold M; linarith [le_abs_self R])
  let a := δ/(2*M^k)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨V,hV,hDiff⟩ := hK.mem_uniformity_of_prod
    (f := fun q x ↦ iteratedFDeriv ℝ n (φ q) x) (hDer n) hp (dist_mem_uniformity ha)
  filter_upwards [hV,self_mem_nhdsWithin] with u hu huU
  change (φ u-φ p).seminorm ℝ k n < δ
  refine (SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity : 0 ≤ δ/2) fun x ↦ ?_).trans_lt (by linarith)
  have hSub : iteratedFDeriv ℝ n (⇑(φ u-φ p)) x =
      iteratedFDeriv ℝ n (φ u) x-iteratedFDeriv ℝ n (φ p) x := by
    exact fun_iteratedFDeriv_sub_apply ((φ u).smooth _).contDiffAt ((φ p).smooth _).contDiffAt
  rw [hSub]
  by_cases hx : x ∈ K
  · have hn : ‖iteratedFDeriv ℝ n (φ u) x-iteratedFDeriv ℝ n (φ p) x‖ ≤ a := by
      have h := hDiff u hu x hx
      rw [← dist_eq_norm]
      exact (show dist (iteratedFDeriv ℝ n (φ u) x) (iteratedFDeriv ℝ n (φ p) x) < a from h).le
    calc
      _ ≤ M^k*a := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hX x hx) k) hn (norm_nonneg _) (by positivity)
      _ = δ/2 := by unfold a; field_simp
  · have hz (v : P) (hv : v ∈ U) : iteratedFDeriv ℝ n (φ v) x = 0 :=
      by
        by_contra h
        exact hx (hSupp v hv (tsupport_iteratedFDeriv_subset n (subset_tsupport _ h)))
    simp only [hz u huU,hz p hp,sub_self,norm_zero,mul_zero]
    positivity

end HalfSpaceKPZ.Polymer

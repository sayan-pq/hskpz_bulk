module

public import HalfSpaceKPZ.Polymer.BridgeLastPassageGibbs
public import HalfSpaceKPZ.Polymer.AirySheetLastPassage
import Mathlib.Topology.Bases

/-! # Finite geodesics converge when the limiting maximizer is unique -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Local uniform convergence of finitely many active lines and convergence
of the endpoints imply convergence of the finite maximizing jump clocks,
provided the limiting maximizer is unique. -/
theorem tendsto_lineEnsembleGeodesic_of_unique (base k : ℕ)
    {F : ℕ → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F atTop (𝓝 f))
    {S T : ℕ → ℝ} {s t : ℝ} (hS : Tendsto S atTop (𝓝 s)) (hT : Tendsto T atTop (𝓝 t))
    {U : ℕ → Fin (k+2) → ℝ} {u : Fin (k+2) → ℝ}
    (hU : ∀ᶠ n in atTop, U n ∈ lineEnsembleJumpTimes k (S n) (T n) ∧
      lineEnsembleLastPassage (F n) base k (S n) (T n) = lineEnsemblePathWeight (F n) base k (U n))
    (hu : ∀ v ∈ lineEnsembleJumpTimes k s t,
      lineEnsembleLastPassage f base k s t = lineEnsemblePathWeight f base k v → v = u) :
    Tendsto U atTop (𝓝 u) := by
  let K : Set (Fin (k+2) → ℝ) := Set.univ.pi (fun _ : Fin (k+2) ↦ Icc (s-1) (t+1))
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB : ∀ᶠ n in atTop, U n ∈ K := by
    filter_upwards [hU,hS.eventually_const_lt (show s-1 < s by linarith),
      hT.eventually_lt_const (show t < t+1 by linarith)] with n hn hSn hTn
    intro i _
    have hL : S n ≤ U n i := hn.1.2.1 ▸ hn.1.1 (Fin.zero_le i)
    have hR : U n i ≤ T n := hn.1.2.2 ▸ hn.1.1 (Fin.le_last i)
    exact ⟨hSn.le.trans hL,hR.trans hTn.le⟩
  apply hK.tendsto_nhds_of_unique_mapClusterPt hB
  intro v _ hv
  obtain ⟨φ,hφ,hV⟩ := hv.tendsto_subseq
  have hφ' := hφ.tendsto_atTop
  have hUφ := hφ'.eventually hU
  have hFφ := hF.comp hφ'
  have hSφ := hS.comp hφ'
  have hTφ := hT.comp hφ'
  have hM : Monotone v := isClosed_monotone.mem_of_tendsto hV (hUφ.mono fun _ h ↦ h.1.1)
  have hA : v 0 = s := tendsto_nhds_unique_of_eventuallyEq
    ((continuous_apply 0).continuousAt.tendsto.comp hV) hSφ (hUφ.mono fun _ h ↦ h.1.2.1)
  have hB' : v (Fin.last (k+1)) = t := tendsto_nhds_unique_of_eventuallyEq
    ((continuous_apply (Fin.last (k+1))).continuousAt.tendsto.comp hV) hTφ
    (hUφ.mono fun _ h ↦ h.1.2.2)
  apply hu v ⟨hM,hA,hB'⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((continuous_lineEnsembleLastPassage base k).continuousAt.tendsto.comp
      (hFφ.prodMk_nhds (hSφ.prodMk_nhds hTφ)))
    ((continuous_lineEnsemblePathWeight base k).continuousAt.tendsto.comp (hFφ.prodMk_nhds hV))
    (hUφ.mono fun _ h ↦ h.2)

/-- Under exact Airy Gibbs resampling one event gives unique finite paths
for every rational positive sheet source, rational target, and depth with
chronologically ordered endpoints. -/
theorem ae_parabolicAiryLastPassage_rationalSources_unique_of_topBlockGibbs
    (hGibbs : ParabolicAiryTopBlockBrownianGibbs) : ∀ᵐ f ∂parabolicAiryRankedPathLaw,
      ∀ (k : ℕ) (x : {q : ℚ // 0 < q}) (y : ℚ),
        airySheetLastPassageStart x.val k ≤ (y:ℝ) →
        HasUniqueLastPassageGeodesic f 0 k (airySheetLastPassageStart x.val k) y := by
  refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ?_
  by_cases h : airySheetLastPassageStart x.val k ≤ (y:ℝ)
  · exact (ae_parabolicAiryLastPassage_unique_maximizer_of_topBlockGibbs hGibbs k h).mono fun _ hf _ ↦ hf
  · exact ae_of_all _ fun _ hy ↦ (h hy).elim

end HalfSpaceKPZ.Polymer

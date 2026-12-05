module

public import HalfSpaceKPZ.Polymer.WhittakerSouthCompleteness
public import HalfSpaceKPZ.Polymer.WhittakerNormRecovery
public import HalfSpaceKPZ.Polymer.WhittakerSameSideBarnes
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Physical density of smooth Whittaker packets -/

public section

open Finset MeasureTheory Filter Real Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- Physical `L²` classes of inverse packets of compactly supported
smooth Weyl-invariant tests. -/
@[expose] def whittakerSmoothPacketSet (n : ℕ) :
    Set (Lp ℂ 2 (volume : Measure (GRSKAnchorDiag (n+1)))) :=
  {a | ∃ f : WhittakerSpectrum n → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ (σ : Equiv.Perm (Fin (n+1))) x, f (whittakerSpectrumPerm σ x) = f x) ∧
    ∃ ha : MemLp (grskWhittakerWavePacket (whittakerWeightedTest f)) 2 volume,
      a = ha.toLp _}

private theorem southProfile_mem_topologicalClosure_span_whittakerSmoothPacketSet {n : ℕ}
    (b : Fin (n+1) → ℝ) (hb : ∀ i, 0 < b i) {r : ℝ} (hr : 0 < r) :
    let F := grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r
    ∀ hF : MemLp F 2 volume,
      hF.toLp F ∈ (Submodule.span ℂ (whittakerSmoothPacketSet n)).topologicalClosure := by
  intro F hF
  let β (i : Fin (n+1)) : ℂ := -(b i:ℂ)
  have hβ (i : Fin (n+1)) : (β i).re < 0 := by simpa [β] using neg_lt_zero.mpr (hb i)
  have mF : Measurable F := measurable_grskWhittakerSouthProfile β r
  have hFE : Integrable (fun d ↦ ‖F d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
    simpa only [norm_mul,Complex.norm_conj,grskImaginaryWhittaker,F,β] using
      (integrable_grskWhittakerSouthProfile_imaginary β hβ (fun _ ↦ 0) hr).norm
  have hf := contDiff_southProfile_spectrum b hb hr
  have hNorm := southProfile_norm_eq_of_whittakerSameSideBarnes b hb
    (whittakerSameSideBarnes_of_pos b hb) hr
  obtain ⟨hTest,ha,hLim⟩ := exists_tendsto_grskWhittakerPackets_of_norm mF hF hFE hf hNorm.1 hNorm.2
  apply (Submodule.span ℂ (whittakerSmoothPacketSet n)).isClosed_topologicalClosure.mem_of_tendsto hLim
  apply Eventually.of_forall
  intro m
  apply Submodule.smul_mem
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  obtain ⟨hs,hK,hSym⟩ := hTest m
  exact ⟨_,hs,hK,hSym,ha m,rfl⟩

private theorem conj_grskWhittakerSouthProfile_of_real {n : ℕ}
    (b : Fin (n+1) → ℝ) (r : ℝ) (d : GRSKAnchorDiag (n+1)) :
    conj (grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r d) =
      grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r d := by
  rw [grskWhittakerSouthProfile, map_mul,Complex.conj_ofReal,conj_grskComplexWhittakerIntegral]
  simp only [map_neg,Complex.conj_ofReal]

/-- Lower-rank Plancherel implies physical density of the smooth
inverse packet span at the next rank. -/
theorem topologicalClosure_span_whittakerSmoothPacketSet_eq_top {n : ℕ}
    (hPl : GRSKWhittakerPlancherel n) :
    (Submodule.span ℂ (whittakerSmoothPacketSet (n+1))).topologicalClosure = ⊤ := by
  let K := (Submodule.span ℂ (whittakerSmoothPacketSet (n+1))).topologicalClosure
  have hK : IsClosed (K : Set (Lp ℂ 2 (volume : Measure (GRSKAnchorDiag (n+2))))) :=
    Submodule.isClosed_topologicalClosure _
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro H hH
  have hM : Measurable (H : GRSKAnchorDiag (n+2) → ℂ) := (Lp.stronglyMeasurable H).measurable
  have hAnn : GrskSouthProfilesAnnihilate (H : GRSKAnchorDiag (n+2) → ℂ) := by
    intro b hb r hr
    let F := grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) r
    have hβ (i : Fin (n+2)) : (-(b i:ℂ)).re < 0 := by
      simpa only [Complex.neg_re,Complex.ofReal_re] using neg_lt_zero.mpr (hb i)
    have hF : MemLp F 2 volume := memLp_grskWhittakerSouthProfile _ hβ hr
    have hFK : hF.toLp F ∈ K :=
      southProfile_mem_topologicalClosure_span_whittakerSmoothPacketSet b hb hr hF
    have hInner : ⟪hF.toLp F,H⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hFK hH
    rw [L2.inner_def] at hInner
    refine (integral_congr_ae ?_).trans hInner
    filter_upwards [hF.coeFn_toLp] with d hd
    rw [RCLike.inner_apply]
    change H d * F d = H d * conj ((hF.toLp F) d)
    rw [hd,conj_grskWhittakerSouthProfile_of_real]
  have h0 : ⇑(0 : Lp ℂ 2 (volume : Measure (GRSKAnchorDiag (n+2)))) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 volume
  exact Lp.ext ((ae_eq_zero_of_grskSouthProfilesAnnihilate hPl hM (Lp.memLp H) hAnn).trans h0.symm)

end HalfSpaceKPZ.Polymer

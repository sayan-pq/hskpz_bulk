module

public import HalfSpaceKPZ.Polymer.OUStationaryMaximumMoment
public import HalfSpaceKPZ.Polymer.NoncollidingOUPathReversal
public import HalfSpaceKPZ.Polymer.ReversibleChainBidirectional

import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.PreorderRestrict

/-! # Fourth moments on a finite homogeneous OU grid -/

noncomputable section

public section

open Filter MeasureTheory Preorder ProbabilityTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A coordinate observable at any given path time has a fourth moment. -/
theorem memLp_ouCoordinateObservable_noncollidingOUChain {n : ℕ} (F : OUCoordinateObservable n)
    (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) :
    MemLp (fun ω ↦ F.observe (ω j)) 4 (noncollidingOUChain (n+1) r) :=
  (memLp_ouCoordinateObservable_noncollidingOUStationaryLaw F).comp_measurePreserving
    ⟨measurable_pi_apply j,noncollidingOUChain_map_eval (n+1) r j⟩

/-- In a homogeneous chain, control of one stationary step gives control
of the endpoint difference through the forward and reverse forecasts. -/
theorem integral_fourth_noncollidingOUChain_observable_homogeneous_endpoint_le {n : ℕ}
    (F : OUCoordinateObservable n) (m : ℕ)
    (hm : 0 < m) (ρ : Ioo (0:ℝ) 1) (L : ℝ) (hL : 0 ≤ L)
    (hStep : (∫ ω, (F.observe (ω 0)-F.observe (ω 1))^4
      ∂noncollidingOUChain (n+1) (fun _ ↦ ρ)) ≤ L) :
    (∫ ω, (F.observe (ω m)-F.observe (ω 0))^4
      ∂noncollidingOUChain (n+1) (fun _ ↦ ρ)) ≤ 2056*(m:ℝ)^2*L := by
  let Ω := ℕ → Fin (n+1) → ℝ
  let r : ℕ → Ioo (0:ℝ) 1 := fun _ ↦ ρ
  let μ := noncollidingOUChain (n+1) r
  let f : (Fin (n+1) → ℝ) → ℝ := F.observe
  let g (x : Fin (n+1) → ℝ) := ∫ y, f y ∂noncollidingOUKernel (n+1) ρ x
  let X (j : ℕ) (ω : Ω) := f (ω j)
  let P (j : ℕ) (ω : Ω) := g (ω j)
  let past (j : ℕ) : MeasurableSpace Ω :=
    MeasurableSpace.comap (frestrictLe j : Ω → ↥(Finset.Iic j) → Fin (n+1) → ℝ) inferInstance
  let future (j : ℕ) : MeasurableSpace Ω :=
    MeasurableSpace.comap (noncollidingOUBackwardPrefix (n+1) m (m-j)) inferInstance
  have mf : Measurable f := F.measurable
  have mg : Measurable g := (mf.stronglyMeasurable.integral_kernel
    (κ := noncollidingOUKernel (n+1) ρ)).measurable
  have hp (j : ℕ) : past j ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_frestrictLe j).comap_le
  have hq (j : ℕ) : future j ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_noncollidingOUBackwardPrefix (n+1) m (m-j)).comap_le
  have hX (j : ℕ) : MemLp (X j) 4 μ := memLp_ouCoordinateObservable_noncollidingOUChain F r j
  have hIX (j : ℕ) : Integrable (X j) μ := (hX j).integrable (by norm_num)
  have hpCE (j : ℕ) : μ[X (j+1)|past j] =ᵐ[μ] P j :=
    condExp_noncollidingOUChain_succ r j mf (hIX (j+1))
  have hP (j : ℕ) : MemLp (P j) 4 μ :=
    (MemLp.condExp (m := past j) (by norm_num) (hX (j+1))).ae_eq (hpCE j)
  have mPast (j i : ℕ) (hi : i ≤ j) :
      AEStronglyMeasurable[past j] (X i) μ ∧ AEStronglyMeasurable[past j] (P i) μ := by
    have he : Measurable[past j] (fun ω : Ω ↦ ω i) := measurable_eval_noncollidingOUPast hi
    exact ⟨(mf.comp he).aestronglyMeasurable,(mg.comp he).aestronglyMeasurable⟩
  have mFuture (j i : ℕ) (hji : j ≤ i) (hi : i ≤ m) :
      AEStronglyMeasurable[future j] (X i) μ ∧ AEStronglyMeasurable[future j] (P i) μ := by
    have he : Measurable[future j] (fun ω : Ω ↦ ω i) := by
      have he' := measurable_eval_noncollidingOUBackwardPast (n := n+1) (m := m)
        (i := m-i) (j := m-j) (by omega)
      simpa only [show m-(m-i) = i by omega] using he'
    exact ⟨(mf.comp he).aestronglyMeasurable,(mg.comp he).aestronglyMeasurable⟩
  have hqCE (j : ℕ) (hj : j < m) : μ[X j|future (j+1)] =ᵐ[μ] P (j+1) := by
    have hRev₀ : m-(m-(j+1)+1) = j := by omega
    have hRev₁ : m-(m-(j+1)) = j+1 := by omega
    have hI : Integrable (fun ω : Ω ↦ f (ω (m-(m-(j+1)+1)))) μ := by
      rw [hRev₀]
      exact hIX j
    have hBackward := condExp_noncollidingOUChain_backward ρ (m := m) (j := m-(j+1))
      (by omega) mf hI
    simpa only [X,P,g,future,hRev₀,hRev₁] using hBackward
  have hLocal (j : ℕ) : (∫ ω, (X (j+1) ω-X j ω)^4 ∂μ) ≤ L := by
    let F (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := (f p.2-f p.1)^4
    have mF : Measurable F := ((mf.comp measurable_snd).sub (mf.comp measurable_fst)).pow_const _
    have mPair (i : ℕ) : Measurable (fun ω : Ω ↦ (ω i,ω (i+1))) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply (i+1))
    have hLaw : μ.map (fun ω ↦ (ω j,ω (j+1))) = μ.map (fun ω ↦ (ω 0,ω 1)) :=
      (noncollidingOUChain_map_adjacent_pair (n+1) r j).trans
        (noncollidingOUChain_map_adjacent_pair (n+1) r 0).symm
    calc
      _ = ∫ p, F p ∂μ.map (fun ω ↦ (ω j,ω (j+1))) :=
        (integral_map (mPair j).aemeasurable mF.aestronglyMeasurable).symm
      _ = ∫ ω, F (ω 0,ω 1) ∂μ := by
        rw [hLaw,integral_map (mPair 0).aemeasurable mF.aestronglyMeasurable]
      _ ≤ L := by
        have he : (fun ω : Ω ↦ F (ω 0,ω 1)) = fun ω ↦ (f (ω 0)-f (ω 1))^4 := by
          funext ω
          change (f (ω 1)-f (ω 0))^4 = _
          ring
        rw [he]
        exact hStep
  exact integral_fourth_bidirectional_chain_le μ X P past future hp hq hX hP
    mPast m hm mFuture L hL (fun j _ ↦ hLocal j) (fun j _ ↦ hpCE j) hqCE

end HalfSpaceKPZ.Polymer

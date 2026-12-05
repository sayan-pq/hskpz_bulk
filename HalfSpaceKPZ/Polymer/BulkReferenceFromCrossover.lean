module

public import HalfSpaceKPZ.Polymer.BulkComparisonLimit
public import HalfSpaceKPZ.Polymer.QuenchedConfinementFromCrossover

/-! # The strip estimate at the manuscript's bulk reference endpoints -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The exact full-space Laplace law supplies the strip confinement in the
bulk reference construction. The reference touching ratio remains a separate
input. -/
theorem exists_bulkReferenceLimits_of_crossoverLaw_and_touchingRatio
    (T β α : ℕ → ℝ) (B : ℝ) (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop) (hB : 1 < B)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (α N)) (Ici 0))
    (hTouch : TendstoInMeasure whiteNoiseLaw (fun N ω ↦
      let a := bulkReferenceStart (T N) (β N) B
      let b := bulkReferenceEnd (T N) (β N) B
      let ha := (bulkReference_space_pos B (hT₀ N) (hβ₀ N)).le
      let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),ha,ha,bulkReference_time_lt (β N) (hT₀ N) hB⟩
      ((R N).kernel e ω-D.kernel e ω)/F.kernel (fullSHEEndpointOfHalfLine e) ω) atTop 0) :
    Nonempty (BulkReferenceLimits T β α B hT₀ hβ₀ hB F D R) := by
  let a (N : ℕ) := bulkReferenceStart (T N) (β N) B
  let b (N : ℕ) := bulkReferenceEnd (T N) (β N) B
  let d (N : ℕ) := (a N).1
  let c (N : ℕ) := bulkReferenceBarrier (T N) (β N)
  let u (N : ℕ) := (b N).2-(a N).2
  have hab (N : ℕ) : (a N).2 < (b N).2 := bulkReference_time_lt (β N) (hT₀ N) hB
  have hB₀ : 0 < 2*(B+1) := by linarith
  have hU (N : ℕ) : u N = (2*(B+1))*T N := by
    unfold u a b bulkReferenceStart bulkReferenceEnd
    dsimp only
    ring
  have hUL : Tendsto u atTop atTop := by
    rw [funext hU]
    exact hT.const_mul_atTop hB₀
  choose P hMarkov hP hS using fun N ↦ exists_quenchedContinuousBridge F mF (a N) (b N) (hab N)
  let _ (N : ℕ) := hMarkov N
  have hTight := isTightMeasureSet_bridgeSupDisplacement_of_crossoverLaw F mF hLaw d (fun N ↦ (a N).2)
    (fun N ↦ (b N).2) hab hUL P hP hS
  have hC (N : ℕ) : min (d N) (c N-d N) = β N*(T N)^(2/3:ℝ)/4 := by
    have hp : 0 ≤ β N*(T N)^(2/3:ℝ) := by have := hβ₀ N; have := hT₀ N; positivity
    change min (β N*(T N)^(2/3:ℝ)/2) (3*β N*(T N)^(2/3:ℝ)/4-β N*(T N)^(2/3:ℝ)/2) = _
    rw [min_eq_right (by linarith)]
    ring
  have hRatio : Tendsto (fun N ↦ min (d N) (c N-d N)/(u N)^(2/3:ℝ)) atTop atTop := by
    have he (N : ℕ) : min (d N) (c N-d N)/(u N)^(2/3:ℝ) = β N/(4*(2*(B+1))^(2/3:ℝ)) := by
      rw [hC,hU,mul_rpow hB₀.le (hT₀ N).le,div_div]
      have hP : (T N)^(2/3:ℝ) ≠ 0 := (rpow_pos_of_pos (hT₀ N) _).ne'
      rw [show 4*((2*(B+1))^(2/3:ℝ)*(T N)^(2/3:ℝ)) = (4*(2*(B+1))^(2/3:ℝ))*(T N)^(2/3:ℝ) by ring,
        mul_div_mul_right _ _ hP]
    simpa only [he] using hβ.atTop_div_const (show 0 < 4*(2*(B+1))^(2/3:ℝ) by positivity)
  have hConf := tendstoInMeasure_bridge_strip_of_sup_tight a b hab P d (fun N ↦ (u N)^(2/3:ℝ)) c
    (fun N ↦ rpow_pos_of_pos (sub_pos.mpr (hab N)) _) hRatio hTight
  exact ⟨⟨P,hMarkov,hP,hS,hConf,hTouch⟩⟩

end HalfSpaceKPZ.Polymer

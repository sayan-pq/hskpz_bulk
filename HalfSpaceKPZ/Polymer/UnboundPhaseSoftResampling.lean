module

public import HalfSpaceKPZ.Polymer.UnboundPhaseUpperTightness
public import HalfSpaceKPZ.Probability.BrownianBridgeSoftWeight

/-! # The stopped Gibbs law suffices for the unbound upper estimate -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Scaling height by `t^(-1/3)` and space by `t^(-2/3)` changes the
exponential interaction by this exponent and spatial Jacobian. -/
@[expose] noncomputable def unboundWindowHamiltonian (t : ℝ) : C(ℝ,ℝ) :=
  ⟨fun u ↦ (t^(1/3:ℝ))^2*exp (t^(1/3:ℝ)*u),by fun_prop⟩

theorem nonneg_unboundWindowHamiltonian (t u : ℝ) : 0 ≤ unboundWindowHamiltonian t u :=
  mul_nonneg (sq_nonneg _) (exp_nonneg _)

theorem monotone_unboundWindowHamiltonian {t : ℝ} (ht : 0 < t) : Monotone (unboundWindowHamiltonian t) := by
  intro u v huv
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (rpow_pos_of_pos ht _).le))
    (sq_nonneg _)

/-- The part of stopped one-line Gibbs resampling needed for (3.8).
The joint law carries the top profile and the continuous lower neighbor
on the resampled interval. -/
@[expose] def RobinUnboundStoppedSoftResampling : Prop :=
  ∀ {b t x : ℝ}, 0 ≤ b → 1 ≤ t → 0 < x → ∀ (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)), Measurable W →
    (∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω) →
    ∀ {r : ℝ≥0}, r ≤ 1/6 → ∀ {K : ℝ}, 2 ≤ K →
      let μ := whiteNoiseLaw.map W
      let A := unboundRightWindowHit r K
      let B := {f : C(ℝ,ℝ) | 2*K ≤ f 0}
      ∃ ν : Measure (C(ℝ,ℝ) × C(ℝ≥0,ℝ)), ν.map Prod.fst = μ ∧
        (∫⁻ p in Prod.fst ⁻¹' (A∩B),
          let ℓ := unboundWindowStoppingPoint r K p.1
          brownianBridgeSoftLaw ℓ.toNNReal (p.1 0) (p.1 ℓ) (unboundWindowHamiltonian t) p.2
            {f | ∀ y ≤ r, K ≤ f y} ∂ν) = μ (A∩B∩unboundLeftWindowAbove r K)

private theorem measure_bridgeWindow_mono_endpoints {T r : ℝ≥0} (hT : 0 < T) (hr : r ≤ T)
    {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (K : ℝ) :
    brownianPathLaw {p | ∀ y ≤ r, K ≤ brownianBridgePath T a b p y} ≤
      brownianPathLaw {p | ∀ y ≤ r, K ≤ brownianBridgePath T a' b' p y} := by
  apply measure_mono
  intro p hp y hy
  have hT' : 0 < (T:ℝ) := hT
  let q := (y:ℝ)/(T:ℝ)
  have hq : 0 ≤ q := div_nonneg y.property hT'.le
  have hq' : q ≤ 1 := (div_le_one hT').mpr (show (y:ℝ) ≤ T from hy.trans hr)
  have hAffine : (1-q)*a+q*b ≤ (1-q)*a'+q*b' := by gcongr
  have h := hp y hy
  change K ≤ centeredBridge T (fun y (p : C(ℝ≥0,ℝ)) ↦ p y) y p + (a' + q*(b'-a'))
  change K ≤ centeredBridge T (fun y (p : C(ℝ≥0,ℝ)) ↦ p y) y p + (a + q*(b-a)) at h
  linarith

/-- At the two exterior events in Proposition 3.2, positivity of
association removes the lower neighbor and endpoint monotonicity lowers
the free bridge endpoints to the deterministic values in (3.8). -/
theorem robinUnboundStoppedBridgeDomination_of_softResampling (hSoft : RobinUnboundStoppedSoftResampling) :
    RobinUnboundStoppedBridgeDomination := by
  unfold RobinUnboundStoppedBridgeDomination
  intro b t x hb ht₁ hx ht R W mW hW r hr K hK
  obtain ⟨ν,hν,hSoft⟩ := hSoft hb ht₁ hx ht R W mW hW hr hK
  let A := unboundRightWindowHit r K
  let B := {f : C(ℝ,ℝ) | 2*K ≤ f 0}
  let q (f : C(ℝ,ℝ)) := brownianPathLaw {p | ∀ y ≤ r, K ≤
    brownianBridgePath (unboundWindowStoppingPoint r K f).toNNReal (2*K) (-K) p y}
  have mAB : MeasurableSet (A∩B) := (isClosed_unboundRightWindowHit _ _).measurableSet.inter
    (measurableSet_le measurable_const (ContinuousMap.measurable_eval _))
  have hMap := lintegral_map_le q (μ := ν.restrict (Prod.fst ⁻¹' (A∩B))) measurable_fst.aemeasurable
  rw [← Measure.restrict_map measurable_fst mAB,hν] at hMap
  refine hMap.trans ((lintegral_mono_ae ?_).trans_eq hSoft)
  filter_upwards [ae_restrict_mem (μ := ν) (measurable_fst mAB)] with p hp
  let ℓ := unboundWindowStoppingPoint r K p.1
  obtain ⟨hℓ,hStop⟩ := unboundWindowStoppingPoint_mem (r.property : 0 ≤ (r:ℝ)) p.1
  have hℓ₁ : 1 ≤ ℓ := hℓ.1
  have hT₁ : 1 ≤ ℓ.toNNReal := by
    have h : 1 ≤ (ℓ.toNNReal:ℝ) := hℓ₁.trans_eq (coe_toNNReal _ (by linarith)).symm
    exact_mod_cast h
  have hT : 0 < ℓ.toNNReal := zero_lt_one.trans_le hT₁
  have hrT : r ≤ ℓ.toNNReal := hr.trans ((show (1:ℝ≥0)/6 ≤ 1 by
    exact_mod_cast (by norm_num : (1:ℝ)/6 ≤ 1)).trans hT₁)
  have ha' : 2*K ≤ p.1 0 := hp.2
  obtain ⟨y,hy,hyK⟩ := hp.1
  have hb' : -K ≤ p.1 ℓ := hStop ⟨y,hy,hyK⟩
  exact (measure_bridgeWindow_mono_endpoints hT hrT ha' hb' K).trans
    (measure_survival_le_brownianBridgeSoftLaw hT hrT _ _ K (unboundWindowHamiltonian t)
      (nonneg_unboundWindowHamiltonian t) (monotone_unboundWindowHamiltonian ht) p.2)

end HalfSpaceKPZ.Polymer

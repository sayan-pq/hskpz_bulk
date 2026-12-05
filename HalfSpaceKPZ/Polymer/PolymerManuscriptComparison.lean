module

public import HalfSpaceKPZ.Polymer.PolymerLogComparison
public import HalfSpaceKPZ.Polymer.QuenchedBrownianBridge

/-! # The comparison statements in Section 4 of the revised manuscript -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem touching_mul_le_iff {Dn Df On Of : ℝ} :
    On*(Of-Df) ≤ Of*(On-Dn) ↔ Dn*Of ≤ On*Df := by
  constructor <;> intro h <;> nlinarith only [h]

/-- The full-space inequality in Lemma 4.1, simultaneously for all the
endpoints in the revised statement. -/
theorem ae_full_touching_mul_le
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    let O (e : SHEEndpointDomain (Ici (0:ℝ))) := F.kernel (fullSHEEndpointOfHalfLine e)
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (xn xf yn yf : ℝ≥0),
      0 < xn → 0 < yn → xn ≤ xf → yn ≤ yf →
      let n : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((xn,s),(yn,t)),xn.property,yn.property,hst⟩
      let f : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((xf,s),(yf,t)),xf.property,yf.property,hst⟩
      O n ω*(O f ω-D.kernel f ω) ≤ O f ω*(O n ω-D.kernel n ω) := by
  intro O
  filter_upwards [ae_continuousSHEVersion_full_cross D F] with ω hω
  intro s t hst xn xf yn yf hx hy hxo hyo n f
  exact touching_mul_le_iff.mpr (hω s t hst xn xf yn yf hx hy hxo hyo)

/-- The Robin inequality in Lemma 4.1 on one event for all the endpoints. -/
theorem ae_robin_touching_mul_le (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (xn xf yn yf : ℝ≥0),
      0 < xn → 0 < yn → xn ≤ xf → yn ≤ yf →
      let n : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((xn,s),(yn,t)),xn.property,yn.property,hst⟩
      let f : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((xf,s),(yf,t)),xf.property,yf.property,hst⟩
      R.kernel n ω*(R.kernel f ω-D.kernel f ω) ≤
        R.kernel f ω*(R.kernel n ω-D.kernel n ω) := by
  filter_upwards [ae_continuousSHEVersion_robin_cross α D R] with ω hω
  intro s t hst xn xf yn yf hx hy hxo hyo n f
  exact touching_mul_le_iff.mpr (hω s t hst xn xf yn yf hx hy hxo hyo)

private theorem le_cross_mul_of_ratio_le {p f d o k : ℝ} (hf : 0 < f) (hd : 0 < d)
    (h : p*(o/d) ≤ k/f) : p*f*o ≤ d*k := by
  rw [← mul_div_assoc] at h
  have h' := (div_le_div_iff₀ hd hf).mp h
  linarith only [h']

/-- The canonical quenched full-space polymer gives the cross-multiplied
comparison (4.4), the positive-path identity (4.5), and the logarithmic
bound (4.13). The bridge is constructed from the full-space kernel. -/
theorem exists_manuscript_quenchedBridge_comparison (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : Measurable (Function.uncurry R.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2) {c : ℝ} (hc : 0 < c) :
    let u : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),ha.le,hb.le,hab⟩
    let F₁ (e : SHEEndpointDomain (Ici (0:ℝ))) := F.kernel (fullSHEEndpointOfHalfLine e)
    ∃ P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ), IsMarkovKernel P ∧
      (bridgeWeightedNoise F a b).bind P =
        heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b ∧
      (∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
        (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
          quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ)) ∧
      ∀ᵐ ω ∂whiteNoiseLaw,
        let p := bridgeStripProbability P c ω
        let γ := (R.kernel u ω-D.kernel u ω)/F₁ u ω
        D.kernel u ω = F₁ u ω*(P ω (bridgeStrictlyPositive a b)).toReal ∧
        (∀ e : bridgeComparisonDomain a b c,
          p*F₁ u ω*(F₁ e.val ω-D.kernel e.val ω) ≤ D.kernel e.val ω*(F₁ u ω-D.kernel u ω) ∧
          p*F₁ u ω*(R.kernel e.val ω-D.kernel e.val ω) ≤
            D.kernel e.val ω*(R.kernel u ω-D.kernel u ω)) ∧
        (0 < p → sSup (range (fun e : bridgeComparisonDomain a b c ↦
          Real.log (R.kernel e.val ω)-Real.log (F₁ e.val ω))) ≤
            Real.log (1+γ/p)-Real.log p) := by
  intro u F₁
  obtain ⟨P,hMarkov,hLaw,hP⟩ := exists_quenchedContinuousBridge F mF a b hab
  let := hMarkov
  refine ⟨P,hMarkov,hLaw,hP,?_⟩
  filter_upwards [ae_quenchedBridge_comparison α D F R mD mF mR a b ha hb hab P hLaw hP hc,
    ae_killedSpaceTimeKernel_eq_quenchedBridgeStrictlyPositive D F mD mF a b ha hb hab P hLaw hP,
    D.ae_pos_dirichlet,F.ae_pos_full,ae_continuousSHEVersion_order (le_refl α) D F R R]
    with ω hcmp hkill hD hF hOrd
  have hf : 0 < F₁ u ω := hF (fullSHEEndpointOfHalfLine u)
  refine ⟨?_,?_,?_⟩
  · have hd : 0 < D.kernel u ω := hD u ha hb
    have h := congrArg ENNReal.toReal hkill
    rw [killedSpaceTimeKernel,dite_eq_left (show 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2 from
      ⟨ha,hb,hab⟩),quenchedSpaceTimeKernel,dite_eq_left hab,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hd.le] at h
    change D.kernel u ω = (ENNReal.ofReal (F₁ u ω)).toReal * ((P ω) (bridgeStrictlyPositive a b)).toReal at h
    rwa [ENNReal.toReal_ofReal hf.le] at h
  · intro e
    have hd : 0 < D.kernel e.val ω := hD _ (hc.trans_le e.property.1) (hc.trans_le e.property.2.1)
    exact ⟨le_cross_mul_of_ratio_le hf hd (hcmp.2 e).1,le_cross_mul_of_ratio_le hf hd (hcmp.2 e).2⟩
  · intro hp
    let := nonempty_bridgeComparisonDomain hab hc.le
    apply csSup_le (range_nonempty _)
    rintro _ ⟨e,rfl⟩
    have hd : 0 < D.kernel e.val ω := hD _ (hc.trans_le e.property.1) (hc.trans_le e.property.2.1)
    exact (le_abs_self _).trans (log_abs_sub_le_of_bridge_comparison hp hf hd
      (hOrd e.val).2.1 (hOrd e.val).2.2.1 hcmp.1 (hcmp.2 e).1 (hcmp.2 e).2)

end HalfSpaceKPZ.Polymer

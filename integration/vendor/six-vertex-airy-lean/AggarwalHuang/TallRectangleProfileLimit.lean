import AggarwalHuang.TallRectangleProfileEvent
import AggarwalHuang.TallRectangleEdgeCentering

/-!
# Conditional local Airy profiles

The fixed-boundary limit and the centred continuum expansion yield
the local fitting event once the two boundary-removal comparisons
are available. The estimate is for the exact measurable block event
needed by the Brownian Gibbs conditional identity.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private theorem profileDepth_bound {C c : ℝ} (hC : 1 < C) (hc : (8*C)⁻¹ ≤ c) :
    localAiryDepth c ≤ localAiryDepth (8*C)⁻¹ := by
  have hInv : 0 < (8*C)⁻¹ := inv_pos.mpr (by linarith)
  have hS := Real.sqrt_le_sqrt hc
  unfold localAiryDepth
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num : (0:ℝ) ≤ 2/3)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hS])

/-- The conditional profile estimate at a fixed scale and reference rank. -/
def TallConditionalProfileAt (k n : ℕ) (B R C θ ϖ : ℝ) : Prop :=
  ∀ a b : Fin n → ℝ, StrictAnti a → StrictAnti b →
  TallRectangleEndpointData k B a → TallRectangleEndpointData k B b →
  ∀ {m M N : ℕ}, M ≤ n → M ≤ m+1 → k ≤ M → M ≤ N →
    (Real.log (N:ℝ))^25 ≤ θ^4*onScaleTime k^2 →
    ∀ e ≤ θ^4,
    ∀ (γ : Measure (BridgeFamily n × Ensemble)) (η : Measure (Ensemble × BridgeFamily n))
      [IsFiniteMeasure γ] [IsFiniteMeasure η],
      γ.snd = η.fst →
      γ.fst = freeOrderedBridgeMeasure (fun i => a i/tallBridgeUnitScale k)
        (fun i => b i/tallBridgeUnitScale k) →
      η.snd = freeOrderedBridgeMeasure (fun i => a i/tallBridgeUnitScale k)
        (fun i => b i/tallBridgeUnitScale k) →
      ∀ (A : Set (BridgeFamily n × Ensemble)) (F : Set (Ensemble × BridgeFamily n)),
        MeasurableSet A → MeasurableSet F → γ.real Aᶜ + η.real Fᶜ ≤ ϖ/4 →
        (∀ q ∈ A, ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin n), i.val < M →
          q.2 i.val (t*onScaleTime k)/onScaleTime k^2 ≤ 2*tallNormalizedBridgeHeight k q.1 t i+e) →
        (∀ q ∈ F, ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin n), i.val < M →
          2*tallNormalizedBridgeHeight k q.2 t i ≤ q.1 i.val (t*onScaleTime k)/onScaleTime k^2) →
        (γ.snd.map (extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m))
          (tallBlockGapEvent m N θ R ∩ (tallAiryBlockProfileEvent k m C θ)ᶜ) ≤ ENNReal.ofReal (ϖ/2)

/-- The conditional profile estimate in (16.26)–(16.29), reduced to
Lemma 8.1, Theorem 10.1, and the two couplings of Theorem 12.4. -/
theorem eventually_tallRectangle_conditionalProfileLimit
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    {B R : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R) :
    ∃ C > 1, ∀ θ ∈ Ioo (0:ℝ) (1/2), θ < C⁻¹ → ∀ ϖ > 0, ∀ L ≥ C, ∀ p : ℕ,
      1 ≤ p → L^(3/2:ℝ) = (p:ℝ) →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n → (n:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      TallConditionalProfileAt k n B R C θ ϖ := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨C₀,hC₀,ε,hε,hExpansion⟩ := uncentredTallEdge_of_centred hLimit hEdge
    (U := 10*B^3) (D := B+1) (by positivity) (by positivity)
  let C := max (8*C₀) (max ε⁻¹ (6*C₀+(R+3)+localAiryDepth (8*C₀)⁻¹))
  have hCC : 8*C₀ ≤ C := le_max_left _ _
  have hC : 1 < C := by linarith only [hC₀,hCC]
  have hC0 : 0 < C := zero_lt_one.trans hC
  have hCε : ε⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCD : 6*C₀+(R+3)+localAiryDepth (8*C₀)⁻¹ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro θ hθ hθC ϖ hϖ L hL p hp hMass
  have hL1 : 1 ≤ L := hC.le.trans hL
  have hLC : C₀ ≤ L := (show C₀ ≤ C by linarith only [hC₀,hCC]).trans hL
  have hθε : θ ≤ ε := hθC.le.trans
    (by simpa only [inv_inv] using (inv_le_inv₀ hC0 (inv_pos.mpr hε.1)).mpr hCε)
  filter_upwards [eventually_tallRectangle_conditionalQuantileLimit hLimit hL1 hB hθ.1 hϖ,
    eventually_gt_atTop (0:ℕ)] with k hQ hk n hkn hRatio a b ha hb hDa hDb
  obtain ⟨G,H,ν,hG,hH,hν,hG0,hH0,hQuantile⟩ := hQ n hkn hRatio a b ha hb hDa hDb
  obtain ⟨x,hx,y,hy,z,hz,hExp⟩ :=
    hExpansion L hLC p hp hMass G H hG hH
      (by linarith only [hG0]) (by linarith only [hH0]) ν hν
  have hzPos : 0 < z := (inv_pos.mpr (zero_lt_one.trans hC₀)).trans_le hz.1
  let K (t r : ℝ) := invertedHeight (ν (projIcc 0 1 zero_le_one t)) r
  have hSmall := normalizedAiryProfile_local_bound (G := K) hzPos
    (zero_lt_one.trans hC₀).le hθ hθε hExp
  have hSmall' : ∀ t ∈ Icc (-θ) θ, ∀ r ∈ Icc 0 (2*θ^3),
      |2*invertedHeight (ν (tallBridgeUnitTime t)) r-normalizedAiryProfile (2*x) (y/2) (z/8) t r| ≤
        6*C₀*θ^3 := hSmall
  have hx' : 2*x ∈ Icc (-C) C := ⟨by linarith only [hx.1,hC₀,hCC],by linarith only [hx.2,hC₀,hCC]⟩
  have hy' : y/2 ∈ Icc (-C) C := ⟨by linarith only [hy.1,hC₀,hCC],by linarith only [hy.2,hC₀,hCC]⟩
  have hz₈ : (8*C₀)⁻¹ ≤ z/8 := by rw [mul_inv]; linarith only [hz.1]
  have hz' : z/8 ∈ Icc C⁻¹ C :=
    ⟨((inv_le_inv₀ hC0 (by positivity)).mpr hCC).trans hz₈,by linarith only [hz.2,hC₀,hCC]⟩
  have hErr : 6*C₀+(R+3)+localAiryDepth (z/8) ≤ C :=
    (add_le_add_right (profileDepth_bound hC₀ hz₈) _).trans hCD
  intro m M N hMn hMm hMk hMN hLog e he γ η _ _ hCommon hγ hη A F hA hF hPr hUpper hLower
  have hBound := hQuantile hMn e γ η hCommon hγ hη A F hA hF hPr hUpper hLower
  apply (measure_blockGap_without_profile_le_quantile_failure
    (μ := γ.snd) hk hMN hMk hMm hC hθ he hR hErr hx' hy' hz' hSmall' hLog).trans
  let E := {X | TallRectangleQuantileBounds X
    (fun t r => 2*invertedHeight (ν (tallBridgeUnitTime t)) r) k M θ e}
  change γ.snd Eᶜ ≤ ENNReal.ofReal (ϖ/2)
  have hM : γ.snd Eᶜ ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hM]
  exact ENNReal.ofReal_le_ofReal hBound

end

end AggarwalHuang

import AggarwalHuang.TallPreliminaryUnitWindow
import AggarwalHuang.BridgeCompressionRecovery

/-!
# The exact ICE input to the compressed-bridge coupling
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The actual finite-block ICE event in unit bridge coordinates. -/
def tallUnitInitialCouplingEvent (k m : ℕ) (L D B β R S c : ℝ) : Set (Block m) :=
  (fun p => liftTallBlock k m (scaleBridgeFamily c p)) ⁻¹'
    tallInitialCouplingEvent k (m+1) L D 2 B β R S

theorem measurableSet_tallUnitInitialCouplingEvent (k m : ℕ) (L D B β R S c : ℝ) :
    MeasurableSet (tallUnitInitialCouplingEvent k m L D B β R S c) :=
  ((measurable_liftTallBlock k m).comp (continuous_scaleBridgeFamily c).measurable)
    (isClosed_tallInitialCouplingEvent ..).measurableSet

/-- The full one-step geometric coupling before absorbing the three
error scales. The original and comparison measures are genuine
same-endpoint avoiding bridge laws. -/
theorem exists_tallUnitBridge_oneStep_coupling
    {k m r : ℕ} {L L' D B β R S α c J : ℝ}
    (hk : 0 < k) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hLK : L' ≤ (k:ℝ)^D)
    (hAspect : L^(3*S*tallRectangleChi) ≤ L')
    (hCount : ((m+1:ℕ):ℝ)/(k:ℝ) ≤ L'^(3/2:ℝ))
    (hB : 1 ≤ B) (hS : 1 ≤ S) (hR : 4 ≤ R)
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) (hc : 0 < c)
    (hJ : 0 ≤ J) (hDepth : ∀ i : Fin (m+1), i.val < r →
      onScaleRankHeight i.val ≤ J*onScaleTime k^2)
    (hθ' : tallPreliminaryContraction B L' α < 1/10)
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (f g : UnitPath)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hWall : ∀ t : UnitTime,
      let θ := tallPreliminaryContraction B L' α
      f (bridgeCutTime (tallPreliminaryCutLeft θ) (tallPreliminaryCutRight θ)
        (tallPreliminaryCut_lt (tallPreliminaryContraction_pos (zero_lt_one.trans_le hB)
          (zero_lt_one.trans_le hL')).le (hθ'.trans (by norm_num))).le t) ≤
        (1-θ)*g t+(onScaleTime k^2/c)*((4*R^2+B)*tallPreliminaryTimeError L' β θ)) :
    let μ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    let ν := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
    let θ := tallPreliminaryContraction B L' α
    let E := tallPreliminaryTimeError L' β θ
    let K := onScaleTime k^2/c
    ∃ π : ProbabilityMeasure (Block m × Block m),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧
      π.toMeasure {p | ¬∀ (i : Fin (m+1)), i.val < r → ∀ t : UnitTime,
        p.1 i t-K*(2*(8*R^2+B)*E+2*θ*B*(1+J)) ≤ p.2 i t} ≤
        2*μ (tallUnitInitialCouplingEvent k m L D B β R S c)ᶜ := by
  intro μ ν θ E K
  have hθ : 0 < θ := tallPreliminaryContraction_pos (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hL')
  have hθ₁ : θ < 1 := hθ'.trans (by norm_num)
  let a := tallPreliminaryCutLeft θ
  let b := tallPreliminaryCutRight θ
  have hab : a < b := tallPreliminaryCut_lt hθ.le hθ₁
  have hScale : Real.sqrt ((b:ℝ)-a)=1-θ := tallPreliminaryCut_sqrt_duration hθ.le hθ₁.le
  have hE : 0 ≤ E := by dsimp only [E,tallPreliminaryTimeError]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let H := K*((4*R^2+B)*E)
  let M := K*(4*R^2*E)
  let V := B*K*(1+J)
  let I := tallUnitInitialCouplingEvent k m L D B β R S c
  let A := unitBridgeAvoidanceEvent (n := m+1) (fun t => (f t : EReal)) (fun _ => ⊤)
  let F : Set (Block m) := {p | (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y}
  let G := I ∩ (A ∩ F)
  have hA : MeasurableSet A := measurableSet_unitBridgeAvoidanceEvent
    (continuous_coe_real_ereal.comp f.continuous) continuous_const
  have hF : MeasurableSet F :=
    (measurableSet_eq_fun (Measurable.of_eval fun i =>
      (continuous_eval_const unitTimeZero).measurable.comp (measurable_pi_apply i)) measurable_const).inter
      (measurableSet_eq_fun (Measurable.of_eval fun i =>
        (continuous_eval_const unitTimeOne).measurable.comp (measurable_pi_apply i)) measurable_const)
  have hG : MeasurableSet G := (measurableSet_tallUnitInitialCouplingEvent ..).inter (hA.inter hF)
  have hGood (p : Block m) (hp : p ∈ G) :
      StrictAnti (fun i => p i a) ∧ StrictAnti (fun i => p i b) ∧
      (∀ i, p i a ≤ Real.sqrt ((b:ℝ)-a)*x i+H) ∧
      (∀ i, p i b ≤ Real.sqrt ((b:ℝ)-a)*y i+H) ∧
      (∀ (i : Fin (m+1)), i.val < r → ∀ t : UnitTime,
        |p i (bridgeCutTime a b hab.le t)-p i t| ≤ M ∧ -V ≤ p i t) := by
    have hMod (i : Fin (m+1)) (t : UnitTime) :=
      tallInitialCouplingBlock_contracted_modulus hk hL hL' hLK hAspect hCount
        hB hS hR hβ hα hc hθ' hp.1 i t
    have hLoc (i : Fin (m+1)) (t : UnitTime) := tallInitialCouplingBlock_scaled_location hk hp.1 i t
    have hUpper (i : Fin (m+1)) (t : UnitTime) : p i t ≤ B*K := by
      have hh := (hLoc i t).2
      have hDepthNonneg : 0 ≤ B⁻¹*onScaleRankHeight i.val := by
        unfold onScaleRankHeight
        positivity
      have hBnd : c*p i t ≤ B*onScaleTime k^2 := by linarith only [hh,hDepthNonneg]
      rw [mul_comm c] at hBnd
      exact ((le_div_iff₀ hc).mpr hBnd).trans_eq (by dsimp only [K]; ring)
    refine ⟨(hp.2.1 a).1,(hp.2.1 b).1,?_,?_,?_⟩
    · intro i
      have hMove := hMod i unitTimeZero
      simp only [bridgeCutTime_zero] at hMove
      have hEnd := tallPreliminary_endpoint_order (zero_le_one.trans hB) hK hL'
        (by linarith only [hβ]) hθ.le hθ₁.le (hUpper i unitTimeZero) hMove
      rw [show p i unitTimeZero=x i from congrFun hp.2.2.1 i] at hEnd
      simpa only [tallPreliminaryHeightShift,hScale,H] using hEnd
    · intro i
      have hMove := hMod i unitTimeOne
      simp only [bridgeCutTime_one] at hMove
      have hEnd := tallPreliminary_endpoint_order (zero_le_one.trans hB) hK hL'
        (by linarith only [hβ]) hθ.le hθ₁.le (hUpper i unitTimeOne) hMove
      rw [show p i unitTimeOne=y i from congrFun hp.2.2.2 i] at hEnd
      simpa only [tallPreliminaryHeightShift,hScale,H] using hEnd
    · intro i hi t
      refine ⟨hMod i t,?_⟩
      have hLow := (hLoc i t).1
      have hBound := mul_le_mul_of_nonneg_left (hDepth i hi) (zero_le_one.trans hB)
      have hScaled : -B*(onScaleTime k^2*(1+J)) ≤ c*p i t := by
        linarith only [hLow,hBound]
      apply (le_of_mul_le_mul_left _ hc)
      convert hScaled using 1; dsimp only [V,K]; field_simp [hc.ne']
  have hW (t : UnitTime) : f (bridgeCutTime a b hab.le t) ≤
      Real.sqrt ((b:ℝ)-a)*g t+H := by simpa only [hScale,H] using hWall t
  obtain ⟨π,hLπ,hRπ,hπ⟩ := exists_avoidingBridge_near_coupling hab f g hx hy
    (by dsimp only [H]; positivity) (by dsimp only [M]; positivity)
    (by dsimp only [V]; positivity) (by rw [hScale]; linarith only [hθ'])
    hP hQ hW hG hGood
  have hAae : ∀ᵐ p ∂μ, p ∈ A := ae_cond_mem hA
  have hFae : ∀ᵐ p ∂μ, p ∈ F :=
    cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y)
  have hBad : μ Gᶜ=μ Iᶜ := by
    apply measure_congr
    filter_upwards [hAae,hFae] with p hpA hpF
    change (p ∉ I ∩ (A ∩ F)) ↔ (p ∉ I)
    simp only [mem_inter_iff,hpA,hpF,and_true]
  refine ⟨π,hLπ,hRπ,?_⟩
  have hErr : 2*(M+H)+2*θ*V = K*(2*(8*R^2+B)*E+2*θ*B*(1+J)) := by
    dsimp only [H,M,V]
    ring
  rw [hBad,hScale,show 1-(1-θ)=θ by ring,hErr] at hπ
  exact hπ

end
end AggarwalHuang

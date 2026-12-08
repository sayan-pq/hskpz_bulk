import AggarwalHuang.TallPreliminaryModulus
import AggarwalHuang.TallRectangleBlockLift

/-!
# Exact unit coordinates of the compressed physical window
-/

namespace AggarwalHuang

open Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

def tallPreliminaryCutLeft (θ : ℝ) : UnitTime := tallBridgeUnitTime (-2*(1-θ)^2)

def tallPreliminaryCutRight (θ : ℝ) : UnitTime := tallBridgeUnitTime (2*(1-θ)^2)

theorem tallPreliminaryCut_coordinates {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (tallPreliminaryCutLeft θ:ℝ)=(1-(1-θ)^2)/2 ∧
      (tallPreliminaryCutRight θ:ℝ)=(1+(1-θ)^2)/2 := by
  have hQ : (1-θ)^2 ≤ 1 := by nlinarith only [hθ,hθ₁,sq_nonneg θ]
  have hQ₀ := sq_nonneg (1-θ)
  constructor
  · rw [tallPreliminaryCutLeft,tallBridgeUnitTime_coe_of_mem ⟨by linarith only [hQ],by linarith only [hQ₀]⟩]
    ring
  · rw [tallPreliminaryCutRight,tallBridgeUnitTime_coe_of_mem ⟨by linarith only [hQ₀],by linarith only [hQ]⟩]
    ring

theorem tallPreliminaryCut_lt {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1) :
    tallPreliminaryCutLeft θ < tallPreliminaryCutRight θ := by
  change (tallPreliminaryCutLeft θ:ℝ)<(tallPreliminaryCutRight θ:ℝ)
  rw [(tallPreliminaryCut_coordinates hθ hθ₁.le).1,(tallPreliminaryCut_coordinates hθ hθ₁.le).2]
  nlinarith only [sq_pos_of_pos (sub_pos.mpr hθ₁)]

theorem tallPreliminaryCut_sqrt_duration {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Real.sqrt ((tallPreliminaryCutRight θ:ℝ)-tallPreliminaryCutLeft θ) = 1-θ := by
  rw [(tallPreliminaryCut_coordinates hθ hθ₁).1,(tallPreliminaryCut_coordinates hθ hθ₁).2,
    show (1+(1-θ)^2)/2-(1-(1-θ)^2)/2=(1-θ)^2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr hθ₁)]

theorem tallBridgeUnitTime_unit_coordinate (t : UnitTime) :
    tallBridgeUnitTime (4*(t:ℝ)-2)=t := by
  apply Subtype.ext
  rw [tallBridgeUnitTime_coe_of_mem
    ⟨by linarith only [t.property.1],by linarith only [t.property.2]⟩]
  ring

theorem tallPreliminaryCut_time {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (t : UnitTime) :
    bridgeCutTime (tallPreliminaryCutLeft θ) (tallPreliminaryCutRight θ)
      (tallPreliminaryCut_lt hθ hθ₁).le t =
        tallBridgeUnitTime ((1-θ)^2*(4*(t:ℝ)-2)) := by
  have hT : 4*(t:ℝ)-2 ∈ Icc (-2:ℝ) 2 :=
    ⟨by linarith only [t.property.1],by linarith only [t.property.2]⟩
  have hMem := (tallPreliminary_contractedTime (by norm_num : (0:ℝ)≤2)
    (by norm_num : 2*(2:ℝ)≤4) hθ hθ₁.le hT).1
  apply Subtype.ext
  rw [bridgeCutTime_coe,tallBridgeUnitTime_coe_of_mem hMem,
    (tallPreliminaryCut_coordinates hθ hθ₁.le).1,(tallPreliminaryCut_coordinates hθ hθ₁.le).2]
  ring

theorem liftTallBlock_scaled_unit_eval {k m : ℕ} (hk : 0 < k)
    (p : Block m) (c : ℝ) (i : Fin (m+1)) (t : UnitTime) :
    liftTallBlock k m (scaleBridgeFamily c p) i.val ((4*(t:ℝ)-2)*onScaleTime k) = c*p i t := by
  rw [liftTallBlock_eval hk,tallBridgeUnitTime_unit_coordinate]
  rfl

theorem tallInitialCouplingBlock_scaled_location
    {k m : ℕ} {L D B β R S c : ℝ} {p : Block m}
    (hk : 0 < k)
    (hICE : liftTallBlock k m (scaleBridgeFamily c p) ∈ tallInitialCouplingEvent k (m+1) L D 2 B β R S)
    (i : Fin (m+1)) (t : UnitTime) :
    c*p i t ∈ tallRectangleLocation k i.val B := by
  have ht : (4*(t:ℝ)-2)*onScaleTime k ∈ onScaleInterval k 2 := by
    have h₁ := mul_le_mul_of_nonneg_right
      (show (-2:ℝ) ≤ 4*(t:ℝ)-2 by linarith only [t.property.1]) (onScaleTime_pos hk).le
    have h₂ := mul_le_mul_of_nonneg_right
      (show 4*(t:ℝ)-2 ≤ 2 by linarith only [t.property.2]) (onScaleTime_pos hk).le
    exact ⟨h₁,h₂⟩
  have h := hICE.2 i.val i.isLt _ ht
  rw [liftTallBlock_scaled_unit_eval hk p c i t] at h
  exact h

/-- The physical ICE modulus transferred exactly to unit bridge coordinates. -/
theorem tallInitialCouplingBlock_contracted_modulus
    {k m : ℕ} {L L' D B β R S α c : ℝ} {p : Block m}
    (hk : 0 < k) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hLK : L' ≤ (k:ℝ)^D)
    (hAspect : L^(3*S*tallRectangleChi) ≤ L')
    (hCount : ((m+1:ℕ):ℝ)/(k:ℝ) ≤ L'^(3/2:ℝ))
    (hB : 1 ≤ B) (hS : 1 ≤ S) (hR : 4 ≤ R)
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) (hc : 0 < c)
    (hθ' : tallPreliminaryContraction B L' α < 1/10)
    (hICE : liftTallBlock k m (scaleBridgeFamily c p) ∈ tallInitialCouplingEvent k (m+1) L D 2 B β R S)
    (i : Fin (m+1)) (t : UnitTime) :
    let θ := tallPreliminaryContraction B L' α
    |p i (bridgeCutTime (tallPreliminaryCutLeft θ) (tallPreliminaryCutRight θ)
        (tallPreliminaryCut_lt (tallPreliminaryContraction_pos (zero_lt_one.trans_le hB)
          (zero_lt_one.trans_le hL')).le (hθ'.trans (by norm_num))).le t)-p i t| ≤
      (onScaleTime k^2/c)*(4*R^2*tallPreliminaryTimeError L' β θ) := by
  intro θ
  have hθ : 0 < θ := tallPreliminaryContraction_pos (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hL')
  have hθ₁ : θ < 1 := hθ'.trans (by norm_num)
  have hTime := tallPreliminaryCut_time hθ.le hθ₁ t
  have hMod := tallInitialCouplingEvent_contracted_modulus hk hL hL' hLK hAspect hCount
    (by norm_num : (1:ℝ)≤2) hB hS (by linarith only [hR]) hβ hα hθ' hICE i.isLt
    (show 4*(t:ℝ)-2 ∈ Icc (-2:ℝ) 2 from
      ⟨by linarith only [t.property.1],by linarith only [t.property.2]⟩)
  change |p i (bridgeCutTime _ _ _ t)-p i t| ≤ _
  change |liftTallBlock k m (scaleBridgeFamily c p) i.val
      (((1-θ)^2*(4*(t:ℝ)-2))*onScaleTime k)-
    liftTallBlock k m (scaleBridgeFamily c p) i.val ((4*(t:ℝ)-2)*onScaleTime k)| ≤ _ at hMod
  rw [liftTallBlock_eval hk (scaleBridgeFamily c p) i ((1-θ)^2*(4*(t:ℝ)-2)),
    liftTallBlock_eval hk (scaleBridgeFamily c p) i (4*(t:ℝ)-2),
    hTime.symm,tallBridgeUnitTime_unit_coordinate] at hMod
  change |c*p i (bridgeCutTime _ _ _ t)-c*p i t| ≤ _ at hMod
  rw [← mul_sub,abs_mul,abs_of_pos hc] at hMod
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  have h := hMod
  convert h using 1; ring

end
end AggarwalHuang

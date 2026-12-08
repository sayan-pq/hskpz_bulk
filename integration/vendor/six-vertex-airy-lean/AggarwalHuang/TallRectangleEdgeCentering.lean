import AggarwalHuang.TallRectangleInverseShift

/-!
# Centred continuum expansion and the physical endpoints

The continuum edge theorem is used at the midpoint with normalized
endpoint tops. Returning to the original process adds a common affine
function in time, changing the constant and linear but leaving the
curvature coefficient unchanged.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian
open scoped Topology ENNReal

noncomputable section

/-- The midpoint specialization of the centred edge expansion in
Theorem 10.1, with a bounded upper support as in Proposition 9.11. -/
def HasCenteredTallEdge : Prop :=
  ∀ U ≥ 10, ∃ C > 1, ∃ ε ∈ Ioo (0:ℝ) (1/4),
    ∀ L ≥ C, ∀ m : ℕ, 1 ≤ m → L^(3/2:ℝ) = (m:ℝ) →
      ∀ G H : ℝ → ℝ, TallRectangleEndpointProfile L U G →
      TallRectangleEndpointProfile L U H → G 0 = 0 → H 0 = 0 →
      ∀ ν : UnitTime → Measure ℝ, IsTallFixedBridgeLimit L G H ν →
      ∃ a ∈ Icc (-C) C, ∃ b ∈ Icc (-C) C, ∃ c ∈ Icc C⁻¹ C,
        ∀ τ ∈ Icc (-ε) ε,
          let t := projIcc 0 1 zero_le_one (1/2+τ)
          (∃ z : ℝ, (ν t).real (Ici z) = 0) ∧
            ∀ y ∈ Icc 0 ε,
              |invertedHeight (ν t) y-normalizedAiryProfile a b c τ y| ≤
                C*(|τ|^3+|τ| * y^(2/3:ℝ)+y)

/-- The checked endpoint/limit translations reduce uncentred profiles
with bounded tops to the centred edge theorem. -/
theorem uncentredTallEdge_of_centred
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    {U D : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D) :
    ∃ C > 1, ∃ ε ∈ Ioo (0:ℝ) (1/4),
    ∀ L ≥ C, ∀ m : ℕ, 1 ≤ m → L^(3/2:ℝ) = (m:ℝ) →
    ∀ G H : ℝ → ℝ, TallRectangleEndpointProfile L U G →
      TallRectangleEndpointProfile L U H → -D ≤ G 0 → -D ≤ H 0 →
      ∀ ν : UnitTime → Measure ℝ, IsTallFixedBridgeLimit L G H ν →
      ∃ a ∈ Icc (-C) C, ∃ b ∈ Icc (-C) C, ∃ c ∈ Icc C⁻¹ C,
        ∀ τ ∈ Icc (-ε) ε, ∀ y ∈ Icc 0 ε,
          |invertedHeight (ν (projIcc 0 1 zero_le_one (1/2+τ))) y-
            normalizedAiryProfile a b c τ y| ≤ C*(|τ|^3+|τ| * y^(2/3:ℝ)+y) := by
  let W := tallRectangleCenterBound U D
  have hW : 10 ≤ W := by
    unfold W tallRectangleCenterBound
    have h := (show 0 ≤ U*(1+D)^(3/2:ℝ) by positivity)
    linarith only [hU,h]
  obtain ⟨C,hC,ε,hε,hB⟩ := hEdge W hW
  let T := max U D
  let K := C+2*T
  have hT : 0 ≤ T := hU.trans (le_max_left _ _)
  have hKC : C ≤ K := by dsimp [K]; linarith only [hT]
  have hK : 1 < K := hC.trans_le hKC
  refine ⟨K,hK,ε,hε,?_⟩
  intro L hL m hm hMass G H hG hH hG0 hH0 ν hν
  have hL₀ : 1 ≤ L := hK.le.trans hL
  have hL' : C ≤ L := hKC.trans hL
  have hBound : 0 ≤ L^(3/2:ℝ) := by positivity
  have h0 : (0:ℝ) ∈ Icc 0 (L^(3/2:ℝ)) := ⟨le_rfl,hBound⟩
  have hGmax : G 0 ≤ U := (hG.2.2.1 0 h0).2
  have hHmax : H 0 ≤ U := (hH.2.2.1 0 h0).2
  have hGBox : G 0 ∈ Icc (-T) T :=
    ⟨(neg_le_neg (le_max_right _ _)).trans hG0,hGmax.trans (le_max_left _ _)⟩
  have hHBox : H 0 ∈ Icc (-T) T :=
    ⟨(neg_le_neg (le_max_right _ _)).trans hH0,hHmax.trans (le_max_left _ _)⟩
  let ν₀ := tallTranslatedProcess ν (-G 0) (-H 0)
  obtain ⟨a,ha,b,hb,c,hc,hExp⟩ := hB L hL' m hm hMass _ _
    (tallRectangleEndpointProfile_center hL₀ hU hD hG0 hG)
    (tallRectangleEndpointProfile_center hL₀ hU hD hH0 hH)
    (sub_self _) (sub_self _) ν₀
    (tallFixedBridgeLimit_center hLimit hL₀ hm hMass hU hD hG0 hH0 hG hH hν)
  let a' := a+(G 0+H 0)/2
  let b' := b+H 0-G 0
  have ha' : a' ∈ Icc (-K) K := by
    refine ⟨?_,?_⟩ <;> dsimp [a',K]
    · linarith only [ha.1,hGBox.1,hHBox.1,hT]
    · linarith only [ha.2,hGBox.2,hHBox.2,hT]
  have hb' : b' ∈ Icc (-K) K := by
    refine ⟨?_,?_⟩ <;> dsimp [b',K]
    · linarith only [hb.1,hGBox.2,hHBox.1,hT]
    · linarith only [hb.2,hGBox.1,hHBox.2,hT]
  have hc' : c ∈ Icc K⁻¹ K := ⟨((inv_le_inv₀ (by linarith : 0 < K)
    (by linarith : 0 < C)).mpr hKC).trans hc.1,hc.2.trans hKC⟩
  refine ⟨a',ha',b',hb',c,hc',fun τ hτ y hy => ?_⟩
  let t := projIcc 0 1 zero_le_one (1/2+τ)
  obtain ⟨⟨z,hz⟩,hTaylor⟩ := hExp τ hτ
  change (ν₀ t).real (Ici z) = 0 at hz
  have hz' : (ν t).real (Ici (z-unitChord (-G 0) (-H 0) t)) = 0 := by
    rwa [tallTranslatedProcess_tail] at hz
  have hFin : ν t univ ≠ ∞ := by rw [hν.total]; exact ENNReal.ofReal_ne_top
  have hY : y ∈ Ico 0 ((ν t).real univ) := by
    refine ⟨hy.1,?_⟩
    have hP : 1 ≤ L^(3/2:ℝ) := Real.one_le_rpow hL₀ (by norm_num)
    rw [measureReal_def,hν.total,ENNReal.toReal_ofReal hBound]
    exact hy.2.trans_lt ((hε.2.trans (by norm_num : (1:ℝ)/4 < 1)).trans_le hP)
  have hInv := invertedHeight_tallTranslatedProcess ν (-G 0) (-H 0) t y hFin hY ⟨_,hz'⟩
  have ht : (t:ℝ) = 1/2+τ := by
    have hs : (1/2+τ:ℝ) ∈ Icc 0 1 :=
      ⟨by linarith only [hτ.1,hε.2],by linarith only [hτ.2,hε.2]⟩
    dsimp [t]
    rw [projIcc_of_mem _ hs]
  have hTerm :
      invertedHeight (ν₀ t) y-normalizedAiryProfile a b c τ y =
        invertedHeight (ν t) y-normalizedAiryProfile a' b' c τ y := by
    rw [show invertedHeight (ν₀ t) y = _ from hInv,unitChord_apply,ht]
    unfold normalizedAiryProfile a' b'
    ring
  have hTay := hTaylor y hy
  change |invertedHeight (ν₀ t) y-normalizedAiryProfile a b c τ y| ≤ _ at hTay
  rw [hTerm] at hTay
  have hy₀ : 0 ≤ y := hy.1
  exact hTay.trans (mul_le_mul_of_nonneg_right hKC (by positivity))

end

end AggarwalHuang

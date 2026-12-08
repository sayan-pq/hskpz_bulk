import AggarwalHuang.TallPreliminaryModulus

/-!
# Ordering the compressed boundary and recovering the original heights

The translation of the comparison bridge enters the error when the
height compression is undone.
-/

namespace AggarwalHuang

noncomputable section

theorem tallPreliminary_contraction_le_timeError {L β θ : ℝ}
    (hL : 1 ≤ L) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    θ ≤ tallPreliminaryTimeError L β θ := by
  have hL₀ := zero_le_one.trans hL
  have hS : θ ≤ Real.sqrt θ := by
    have hSquare : θ^2 ≤ θ := by nlinarith only [mul_nonneg hθ (sub_nonneg.mpr hθ₁)]
    have h := Real.sqrt_le_sqrt hSquare
    simpa only [Real.sqrt_sq hθ] using h
  have hβθ := le_mul_of_one_le_left (Real.sqrt_nonneg θ) (Real.one_le_rpow hL hβ)
  have hLog : 0 ≤ L^(3/4:ℝ)*θ*(Real.log θ)^2 := by positivity
  exact hS.trans (hβθ.trans (le_add_of_nonneg_left hLog))

/-- The harmless constant enlargement accounts for the uniform
time-shift modulus and the contraction of an endpoint of positive height. -/
def tallPreliminaryHeightShift (B R K L β θ : ℝ) : ℝ :=
  K*((4*R^2+B)*tallPreliminaryTimeError L β θ)

theorem tallPreliminary_endpoint_order {B R K L β θ x xCut : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 1 ≤ L) (hβ : 0 ≤ β)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hx : x ≤ B*K)
    (hMove : |xCut-x| ≤ K*(4*R^2*tallPreliminaryTimeError L β θ)) :
    xCut ≤ (1-θ)*x + tallPreliminaryHeightShift B R K L β θ := by
  have hGain := mul_le_mul_of_nonneg_left hx hθ
  have hE := mul_le_mul_of_nonneg_right
    (tallPreliminary_contraction_le_timeError hL hβ hθ hθ₁) (mul_nonneg hB hK)
  have hMove' := (abs_le.mp hMove).2
  unfold tallPreliminaryHeightShift
  nlinarith only [hGain,hE,hMove']

theorem tallPreliminary_floor_order {B R K L α β x xCut f : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K) (hL : 2*B^2 ≤ L)
    (hθ : tallPreliminaryContraction B L α ≤ 1)
    (hx : x ≤ (B-B⁻¹*L)*K) (hf : x-L^α*K ≤ f)
    (hMove : |xCut-x| ≤ K*(4*R^2*
      tallPreliminaryTimeError L β (tallPreliminaryContraction B L α))) :
    let θ := tallPreliminaryContraction B L α
    xCut ≤ (1-θ)*f + tallPreliminaryHeightShift B R K L β θ := by
  intro θ
  have hFloor : x ≤ (1-θ)*f := tallPreliminary_contractedFloor hB hL hK hθ hx hf
  have hMove' := (abs_le.mp hMove).2
  have hM : 0 ≤ tallPreliminaryTimeError L β θ := by
    have hLp : 0 < L := (by positivity : 0 < 2*B^2).trans_le hL
    have hθp : 0 ≤ θ := (tallPreliminaryContraction_pos hB hLp).le
    unfold tallPreliminaryTimeError
    positivity
  have hExtra := mul_nonneg hK (mul_nonneg hB.le hM)
  unfold tallPreliminaryHeightShift
  nlinarith only [hFloor,hMove',hExtra]

theorem tallPreliminary_recover_height_of_compression {θ x y E G : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1/2)
    (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hx : -G ≤ x) (hxy : x-E ≤ (1-θ)*y) :
    x-(2*E+2*θ*G) ≤ y := by
  apply (mul_le_mul_iff_left₀ (show 0 < 1-θ by linarith only [hθ₁])).mp
  have hMul : -θ*x ≤ θ*G := by
    have h := mul_le_mul_of_nonneg_left hx hθ
    linarith only [h]
  have hD : 0 ≤ 2*E+2*θ*G := by positivity
  have hD' := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-θ by linarith only [hθ₁]) hD
  exact (show (x-(2*E+2*θ*G))*(1-θ) ≤ x-E by nlinarith only [hMul,hD']).trans
    (by simpa only [mul_comm y] using hxy)

/-- Equation (13.31) with the bridge translation retained in the first
error term. This bound has the same three powers of the aspect ratio. -/
theorem tallPreliminary_uncompress_height {B R K J L β θ x xCut y : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1/2)
    (hx : -B*(K+J) ≤ x)
    (hMove : |xCut-x| ≤ K*(4*R^2*tallPreliminaryTimeError L β θ))
    (hCouple : xCut ≤ (1-θ)*y + tallPreliminaryHeightShift B R K L β θ) :
    x-(2*K*((8*R^2+B)*tallPreliminaryTimeError L β θ)+2*θ*B*(K+J)) ≤ y := by
  let E := K*((8*R^2+B)*tallPreliminaryTimeError L β θ)
  let G := B*(K+J)
  have hMove' := (abs_le.mp hMove).1
  have hxy : x-E ≤ (1-θ)*y := by
    unfold tallPreliminaryHeightShift at hCouple
    dsimp only [E]
    nlinarith only [hMove',hCouple]
  have hE : 0 ≤ E := by dsimp only [E,tallPreliminaryTimeError]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hx' : -G ≤ x := by simpa only [G,neg_mul] using hx
  have hRec := tallPreliminary_recover_height_of_compression hθ hθ₁ hE hG hx' hxy
  convert hRec using 1; dsimp only [E,G]; ring

end
end AggarwalHuang

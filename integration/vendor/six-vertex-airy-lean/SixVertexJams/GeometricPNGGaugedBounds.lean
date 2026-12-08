import SixVertexJams.GeometricPNGKernelBounds
import SixVertexJams.GeometricPNGShiftedBounds

/-! # Gauging the geometric kernel on a finite set of ordered times -/

namespace SixVertexJams.GeometricLPP

open Filter
open scoped Topology

noncomputable section

/-- The exponent offsets absorb extra positive decay when the coordinates
are bounded below. -/
private theorem leverage_decay {A B δ L X Y : ℝ} (hA : δ ≤ A) (hB : δ ≤ B)
    (hX : -L ≤ X) (hY : -L ≤ Y) :
    Real.exp (-A*X-B*Y) ≤ Real.exp ((A+B-2*δ)*L) * Real.exp (-δ*X-δ*Y) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hA),
    mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hB)]

/-- All spatial entries of a pair of scaled slices satisfy an integrable
product envelope after a diagonal gauge. For a forward pair, `r' > r`
leaves room to move its transition contour between the two gauge offsets. -/
theorem eventually_pngScaledExtendedKernel_gauged_bound
    {ι : Type*} {l : Filter ι}
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hc : 0 < c) (hd : 0 < d)
    {ε : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    (p q p' q' : ι → ℕ) (x₀ y₀ : ι → ℝ)
    (hn₁ : Tendsto (fun m => pngEndpointMid (p m) (q m) * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    (hn₂ : Tendsto (fun m => pngEndpointMid (p' m) (q' m) * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ σ x y : ℝ}
    (hu₁ : Tendsto (fun m => pngEndpointTime (p m) (q m) * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hu₂ : Tendsto (fun m => pngEndpointTime (p' m) (q' m) * (ε m)^2) l (𝓝 (σ / pngQuadraticConstant a)))
    (hx₁ : Tendsto (fun m => (x₀ m - pngHeightConstant a * pngEndpointMid (p m) (q m)) * ε m) l (𝓝 (x - τ^2)))
    (hx₂ : Tendsto (fun m => (y₀ m - pngHeightConstant a * pngEndpointMid (p' m) (q' m)) * ε m) l (𝓝 (y - σ^2)))
    (hDecay₁ : 0 < (pngCubicConstant a)⁻¹ * a * c / (1 + 2 * pngAngularRate b) -
      |τ / pngQuadraticConstant a| * pngAngularRate b)
    (hDecay₂ : 0 < (pngCubicConstant a)⁻¹ * a * d / (1 + 2 * pngAngularRate b) -
      |σ / pngQuadraticConstant a| * pngAngularRate b)
    (hOrder : ∀ᶠ m in l, (pngEndpointTime (p m) (q m) < pngEndpointTime (p' m) (q' m) ↔ τ < σ))
    (hForward : τ < σ → ∀ᶠ m in l,
      |pngEndpointMid (p' m) (q' m)-pngEndpointMid (p m) (q m)| ≤
      pngEndpointTime (p' m) (q' m)-pngEndpointTime (p m) (q m))
    (L r r' δ : ℝ) (hcr : δ ≤ c-r) (hdr : δ ≤ d+r') (hgap : τ < σ → 2*δ ≤ r'-r) :
    ∃ C > 0, ∀ᶠ m in l, ∀ X Y : ℤ,
      let U := ((X : ℝ)-x₀ m)*ε m;
      let V := ((Y : ℝ)-y₀ m)*ε m;
      (-L ≤ U) → (-L ≤ V) →
      |Real.exp (r*U-r'*V) *
        pngScaledExtendedKernel a (pngEndpointMid (p m) (q m)) (pngEndpointTime (p m) (q m)) X
          (pngEndpointMid (p' m) (q' m)) (pngEndpointTime (p' m) (q' m)) Y (ε m) c d| ≤
        C * Real.exp (-δ*U-δ*V) := by
  let n₁ (m : ι) := pngEndpointMid (p m) (q m)
  let n₂ (m : ι) := pngEndpointMid (p' m) (q' m)
  let u₁ (m : ι) := pngEndpointTime (p m) (q m)
  let u₂ (m : ι) := pngEndpointTime (p' m) (q' m)
  have hn₁p : ∀ᶠ m in l, 0 ≤ n₁ m := Eventually.of_forall fun m => by unfold n₁ pngEndpointMid; positivity
  have hn₂p : ∀ᶠ m in l, 0 ≤ n₂ m := Eventually.of_forall fun m => by unfold n₂ pngEndpointMid; positivity
  obtain ⟨C₁,hC₁,hPos⟩ := eventually_pngScaledPositiveKernel_exp_bound ha hab hb hc hd he hε hn₁p hn₂p
    hn₁ hn₂ hu₁ hu₂ hx₁ hx₂ hDecay₁ hDecay₂
  let P := C₁*Real.exp ((c-r + (d+r') - 2*δ)*L)
  have hP : 0 < P := mul_pos hC₁ (Real.exp_pos _)
  have hPos' : ∀ᶠ m in l, ∀ X Y : ℤ,
      let U := ((X : ℝ)-x₀ m)*ε m;
      let V := ((Y : ℝ)-y₀ m)*ε m;
      (-L ≤ U) → (-L ≤ V) →
      |Real.exp (r*U-r'*V) * pngScaledPositiveKernel a (n₁ m) (u₁ m) X (n₂ m) (u₂ m) Y (ε m) c d| ≤
        P*Real.exp (-δ*U-δ*V) := by
    filter_upwards [hPos, hε] with m hm hem X Y U V hU hV
    have hX : x₀ m+U/ε m = (X : ℝ) := by unfold U; field_simp [hem.ne']; ring
    have hY : y₀ m+V/ε m = (Y : ℝ) := by unfold V; field_simp [hem.ne']; ring
    have h := hm U V
    rw [hX,hY] at h
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
    rw [mul_left_comm, ← Real.exp_add]
    have heq : r*U-r'*V + (-c*U-d*V) = -(c-r)*U-(d+r')*V := by ring
    rw [heq]
    unfold P
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (leverage_decay hcr hdr hU hV) hC₁.le
  by_cases ht : τ < σ
  · let s := (r+r')/2
    have hS₁ : δ ≤ s-r := by dsimp [s]; linarith [hgap ht]
    have hS₂ : δ ≤ r'-s := by dsimp [s]; linarith [hgap ht]
    obtain ⟨C₂,hC₂,hTrans⟩ :=
      eventually_pngScaledShiftedTransition_exp_bound (c := s) ha hab hb he hε hn₁ hn₂ ht hu₁ hu₂
        hx₁ hx₂ (hForward ht)
    have hρ : ∀ᶠ m in l, a*Real.exp |ε m*s| < 1 := by
      have h := (he.mul_const s).abs
      rw [zero_mul, abs_zero] at h
      have h' : Tendsto (fun m => a*Real.exp |ε m*s|) l (𝓝 a) := by
        simpa only [Real.exp_zero,mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp h).const_mul a
      exact h'.eventually (gt_mem_nhds (hab.trans hb))
    let Q := C₂*Real.exp ((s-r+(r'-s)-2*δ)*L)
    have hQ : 0 < Q := mul_pos hC₂ (Real.exp_pos _)
    refine ⟨P+Q,add_pos hP hQ,?_⟩
    filter_upwards [hPos', hTrans, hε, hρ, hOrder] with m hPm hTm hem hRm hOm X Y U V hU hV
    have hX : x₀ m+U/ε m = (X : ℝ) := by unfold U; field_simp [hem.ne']; ring
    have hY : y₀ m+V/ε m = (Y : ℝ) := by unfold V; field_simp [hem.ne']; ring
    have h := hTm U V
    rw [hX,hY, pngScaledShiftedTransition_eq_unshifted ha (hab.trans hb) hem hRm] at h
    have hTrans' :
        |Real.exp (r*U-r'*V) * pngScaledTransition a (n₁ m) (u₁ m) X (n₂ m) (u₂ m) Y (ε m)| ≤
        Q*Real.exp (-δ*U-δ*V) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
      rw [mul_left_comm, ← Real.exp_add]
      have heq : r*U-r'*V + s*(V-U) = -(s-r)*U-(r'-s)*V := by ring
      rw [heq]
      unfold Q
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (leverage_decay hS₁ hS₂ hU hV) hC₂.le
    rw [pngScaledExtendedKernel, if_pos (hOm.mpr ht), mul_sub, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hPm X Y hU hV) hTrans')
  · refine ⟨P,hP,?_⟩
    filter_upwards [hPos',hOrder] with m hm hOm X Y U V hU hV
    rw [pngScaledExtendedKernel, if_neg (ht ∘ hOm.mp), sub_zero]
    exact hm X Y hU hV

end

end SixVertexJams.GeometricLPP

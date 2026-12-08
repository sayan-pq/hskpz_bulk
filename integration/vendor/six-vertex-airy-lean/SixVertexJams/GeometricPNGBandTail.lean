import SixVertexJams.GeometricPNGJointCDF

/-! # The excluded upper portion of a geometric gap band -/

namespace SixVertexJams.GeometricLPP

open Filter
open scoped Topology

noncomputable section

private theorem mesh_over_geometric_le {ε D : ℝ} (hε : 0 < ε) (he : ε ≤ 1) (hD : 0 < D) :
    ε/(1-Real.exp (-D*ε)) ≤ (1+D)/D := by
  have hx : 0 < D*ε := mul_pos hD hε
  have hE : 0 < 1 + D*ε := by positivity
  have hInv : (Real.exp (D*ε))⁻¹ ≤ (1+D*ε)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) hE).mpr (by simpa only [add_comm] using Real.add_one_le_exp (D*ε))
  have hB : D*ε/(1+D*ε) ≤ 1-Real.exp (-D*ε) := by
    rw [neg_mul, Real.exp_neg]
    calc
      _ = 1 - (1+D*ε)⁻¹ := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hInv _
  calc
    _ ≤ ε/(D*ε/(1+D*ε)) :=
      div_le_div_of_nonneg_left hε.le (div_pos hx hE) hB
    _ = (1+D*ε)/D := by field_simp [hD.ne',hε.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_of_le_one_right hD.le he) _) hD.le

/-- The infinite diagonal mass above a growing Fredholm band tends to
zero. This estimate applies to any slice of the space-like path. -/
theorem tendsto_pngBandDiagonalTail_zero {a B c d δ t β : ℝ}
    (ha : 0 < a) (hab : a < B) (hb : B < 1) (hc : 0 < c) (hd : 0 < d) (hδ : 0 < δ)
    (hδc : δ ≤ c) (hδd : δ ≤ d)
    {size : ℕ → ℕ} (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) (he : Tendsto ε atTop (𝓝 0))
    (hCap : Tendsto (fun N : ℕ => ((size N : ℝ)+1)*ε N) atTop atTop)
    (p q : ℕ → ℕ)
    (hm : Tendsto (fun N => pngEndpointMid (p N) (q N) * (ε N)^3)
      atTop (𝓝 (pngCubicConstant a)⁻¹))
    (hu : Tendsto (fun N => pngEndpointTime (p N) (q N) * (ε N)^2)
      atTop (𝓝 (t/pngQuadraticConstant a)))
    (hC : 0 < (pngCubicConstant a)⁻¹*a*c/(1+2*pngAngularRate B) -
      |t/pngQuadraticConstant a| *pngAngularRate B)
    (hD : 0 < (pngCubicConstant a)⁻¹*a*d/(1+2*pngAngularRate B) -
      |t/pngQuadraticConstant a| *pngAngularRate B) :
    (∀ᶠ N in atTop, Summable (fun k : ℕ =>
      let x := pngBandHeight β (ε N) (pngCurvedCenter a (ε N) t (p N) (q N)) (size N+1+k)
      |pngIntegerKernel a (p N) (q N) x (p N) (q N) x (ε N*c) (ε N*d)|)) ∧
    Tendsto (fun N => ∑' k : ℕ,
      let x := pngBandHeight β (ε N) (pngCurvedCenter a (ε N) t (p N) (q N)) (size N+1+k)
      |pngIntegerKernel a (p N) (q N) x (p N) (q N) x (ε N*c) (ε N*d)|) atTop (𝓝 0) := by
  let b (N : ℕ) := pngCurvedCenter a (ε N) t (p N) (q N)
  let H (N k : ℕ) := pngBandHeight β (ε N) (b N) (size N+1+k)
  let f (N k : ℕ) := |pngIntegerKernel a (p N) (q N) (H N k) (p N) (q N) (H N k) (ε N*c) (ε N*d)|
  have hx : Tendsto (fun N => (b N-pngHeightConstant a*pngEndpointMid (p N) (q N))*ε N)
      atTop (𝓝 (0-t^2)) := by
    have h (N : ℕ) : (b N-pngHeightConstant a*pngEndpointMid (p N) (q N))*ε N = 0-t^2 := by
      unfold b pngCurvedCenter
      field_simp [(hε N).ne']
      ring
    simp_rw [h]
    exact tendsto_const_nhds
  have hOrd : ∀ᶠ N in atTop,
      (pngEndpointTime (p N) (q N) < pngEndpointTime (p N) (q N) ↔ t < t) :=
    Eventually.of_forall fun N => by simp
  have hForward : t < t → ∀ᶠ N in atTop,
      |pngEndpointMid (p N) (q N)-pngEndpointMid (p N) (q N)| ≤
      pngEndpointTime (p N) (q N)-pngEndpointTime (p N) (q N) := by simp
  obtain ⟨C,hC₀,hBound⟩ := eventually_pngScaledExtendedKernel_gauged_bound ha hab hb hc hd he
    (Eventually.of_forall hε) p q p q b b hm hm hu hu hx hx hC hD hOrd hForward 0 0 0 δ
    (by simpa using hδc) (by simpa using hδd) (fun ht => (lt_irrefl t ht).elim)
  have hR (r : ℝ) : ∀ᶠ N in atTop, a*Real.exp (ε N*r) < 1 := by
    have h := he.mul_const r
    rw [zero_mul] at h
    have h' : Tendsto (fun N => a*Real.exp (ε N*r)) atTop (𝓝 a) := by
      simpa only [Real.exp_zero,mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp h).const_mul a
    exact h'.eventually (gt_mem_nhds (hab.trans hb))
  let D := 2*δ
  have hDp : 0 < D := by positivity
  let M := C*Real.exp (-D*β)
  have hMp : 0 ≤ M := by unfold M; positivity
  let g (N : ℕ) := M*((1+D)/D)*Real.exp (-D*(((size N : ℝ)+1)*ε N))
  have hG : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_neg_atTop_atBot.comp (hCap.const_mul_atTop hDp))
    simpa only [g, mul_zero, Function.comp_apply, neg_mul] using
      (Real.tendsto_exp_atBot.comp h).const_mul (M*((1+D)/D))
  suffices hh : ∀ᶠ N in atTop, Summable (f N) ∧ (∑' k : ℕ, f N k) ≤ g N by
    exact ⟨hh.mono fun _ h => h.1,
      squeeze_zero' (Eventually.of_forall fun N => tsum_nonneg (fun k => abs_nonneg _))
        (hh.mono fun _ h => h.2) hG⟩
  filter_upwards [hBound,hR c,hR (-c),hR d,hR (-d),he.eventually (gt_mem_nhds zero_lt_one),
    hCap.eventually_ge_atTop (-β)] with N hBN hcN hcN' hdN hdN' heN hN
  have hεN := hε N
  have hTerm (k : ℕ) : f N k ≤ M*ε N*Real.exp (-D*(((size N : ℝ)+1)*ε N))*(Real.exp (-D*ε N))^k := by
    let s := ((H N k : ℝ)-b N)*ε N
    have hS : β+(((size N : ℝ)+1)+(k : ℝ))*ε N ≤ s := by
      have h := (pngBandHeight_comparison (a := β) (center := b N) hεN (size N+1+k)).1
      push_cast at h
      unfold s H
      nlinarith only [h]
    have hs : 0 ≤ s := by
      nlinarith only [hS,hN,mul_nonneg (Nat.cast_nonneg k) hεN.le]
    have h := hBN (H N k) (H N k) (by simpa using hs) (by simpa using hs)
    simp only [zero_mul,sub_zero,Real.exp_zero,one_mul] at h
    change |pngScaledExtendedKernel _ _ _ _ _ _ _ _ _ _| ≤ C*Real.exp (-δ*s-δ*s) at h
    have he' := pngIntegerKernel_div_eq_scaled ha (hab.trans hb) hεN hcN
      (by simpa only [mul_neg] using hcN') hdN (by simpa only [mul_neg] using hdN')
      (p N) (q N) (H N k) (p N) (q N) (H N k)
    rw [← he',abs_div,abs_of_pos hεN] at h
    apply ((div_le_iff₀ hεN).mp h).trans
    change C*Real.exp (-δ*s-δ*s)*ε N ≤ _
    have hS' : -δ*s-δ*s ≤ -D*β-D*(((size N : ℝ)+1)*ε N)+((k : ℝ)*(-D*ε N)) := by
      unfold D
      nlinarith only [mul_le_mul_of_nonpos_left hS (neg_nonpos.mpr hδ.le)]
    rw [← Real.exp_nat_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hS') hC₀.le) hεN.le).trans_eq
    rw [Real.exp_add, sub_eq_add_neg,Real.exp_add]
    unfold M
    ring
  let R := Real.exp (-D*ε N)
  have hR₀ : 0 ≤ R := Real.exp_nonneg _
  have hR₁ : R < 1 := by
    apply Real.exp_lt_one_iff.mpr
    rw [neg_mul]
    exact neg_lt_zero.mpr (mul_pos hDp hεN)
  let B := M*ε N*Real.exp (-D*(((size N : ℝ)+1)*ε N))
  have hB := (summable_geometric_of_lt_one hR₀ hR₁).mul_left B
  have hf : Summable (f N) := Summable.of_nonneg_of_le (fun k => abs_nonneg _) hTerm hB
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∑' k : ℕ, B*R^k := hf.tsum_le_tsum hTerm hB
    _ = M*Real.exp (-D*(((size N : ℝ)+1)*ε N))*(ε N/(1-R)) := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hR₀ hR₁]
      unfold B
      ring
    _ ≤ g N := by
      apply (mul_le_mul_of_nonneg_left (mesh_over_geometric_le hεN heN.le hDp)
        (mul_nonneg hMp (Real.exp_pos _).le)).trans_eq
      unfold g
      ring

end

end SixVertexJams.GeometricLPP

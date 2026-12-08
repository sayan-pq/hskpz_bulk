import SixVertexJams.GeometricPNGFredholmBands
import SixVertexJams.AiryBandFredholm
import SixVertexJams.GeometricPNGGaugedBounds

/-! # Multitime convergence of the geometric kernel gap determinants -/

namespace SixVertexJams.GeometricLPP

open Filter Set MeasureTheory SixVertexJams.Airy
open scoped Topology

noncomputable section

/-- The actual integer height at the upper endpoint of a tagged cell.
The band begins one step above the lower-tail CDF threshold. -/
def pngBandHeight (a ε center : ℝ) (k : ℕ) : ℤ :=
  ⌊a/ε+center⌋ + (k : ℤ) + 1

theorem pngBandHeight_comparison {a ε center : ℝ} (hε : 0 < ε) (k : ℕ) :
    a+((k : ℝ)+1)*ε-ε ≤ ((pngBandHeight a ε center k : ℝ)-center)*ε ∧
      ((pngBandHeight a ε center k : ℝ)-center)*ε ≤ a+((k : ℝ)+1)*ε := by
  have h₀ := Int.floor_le (a/ε+center)
  have h₁ := Int.lt_floor_add_one (a/ε+center)
  have hA : (a/ε)*ε = a := div_mul_cancel₀ _ hε.ne'
  have h₂ := mul_le_mul_of_nonneg_right h₀ hε.le
  have h₃ := mul_le_mul_of_nonneg_right h₁.le hε.le
  unfold pngBandHeight
  push_cast
  rw [add_mul, hA] at h₂
  rw [add_mul, hA, add_mul, one_mul] at h₃
  constructor <;> nlinarith only [h₂,h₃]

def pngIntegerKernel (a : ℝ) (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) (c d : ℝ) : ℝ :=
  pngUnscaledPositiveKernel a p q x p' q' y c d -
    if pngEndpointTime p q < pngEndpointTime p' q' then pngUnscaledTransition a p q x p' q' y 0 else 0

theorem pngIntegerKernel_div_eq_scaled {a ε c d : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hε : 0 < ε) (hc₁ : a * Real.exp (ε*c) < 1) (hc₂ : a * Real.exp (-(ε*c)) < 1)
    (hd₁ : a * Real.exp (ε*d) < 1) (hd₂ : a * Real.exp (-(ε*d)) < 1)
    (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) :
    pngIntegerKernel a p q x p' q' y (ε*c) (ε*d) / ε =
      pngScaledExtendedKernel a (pngEndpointMid p q) (pngEndpointTime p q) x
        (pngEndpointMid p' q') (pngEndpointTime p' q') y ε c d := by
  unfold pngIntegerKernel pngScaledExtendedKernel
  rw [pngScaledPositiveKernel_eq_unscaled ha ha' hε hc₁ hc₂ hd₁ hd₂,
    pngScaledTransition_eq_unscaled ha ha' hε]
  split_ifs <;> ring

def pngCurvedCenter (a ε t : ℝ) (p q : ℕ) : ℝ :=
  pngHeightConstant a*pngEndpointMid p q - t^2/ε

/-- Finite band matrix for the actual contour kernel. It is defined on
all integer heights above the rounded CDF thresholds. -/
def pngBandMatrix (T : Finset ℝ) (a ε c d : ℝ) (p q : T → ℕ) (b : T → ℝ)
    (N : ℕ) : Matrix (T × Fin (N+1)) (T × Fin (N+1)) ℝ := fun i j =>
  pngIntegerKernel a (p i.1) (q i.1)
    (pngBandHeight (b i.1) ε (pngCurvedCenter a ε i.1.val (p i.1) (q i.1)) i.2.val)
    (p j.1) (q j.1)
    (pngBandHeight (b j.1) ε (pngCurvedCenter a ε j.1.val (p j.1) (q j.1)) j.2.val)
    (ε*c) (ε*d)

set_option maxHeartbeats 4000000 in
/-- After boundary rounding and exact finite-band integration, the
homogeneous kernel gap determinants converge to the Airy joint CDF.
The sampled endpoint midpoints and times can vary independently. -/
theorem tendsto_pngBandMatrix_jointCDF {μ : Measure LineEnsemble.Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (β : T → ℝ) (r : T → ℝ) {a B c d δ : ℝ}
    (ha : 0 < a) (hab : a < B) (hb : B < 1) (hc : 0 < c) (hd : 0 < d) (hδ : 0 < δ)
    {M : ℕ → ℕ} (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) (he : Tendsto ε atTop (𝓝 0))
    (hCap : Tendsto (fun N : ℕ => ((M N : ℝ)+1)*ε N) atTop atTop)
    (p q : ℕ → T → ℕ)
    (hm : ∀ t : T, Tendsto (fun N => pngEndpointMid (p N t) (q N t) * (ε N)^3)
      atTop (𝓝 (pngCubicConstant a)⁻¹))
    (hu : ∀ t : T, Tendsto (fun N => pngEndpointTime (p N t) (q N t) * (ε N)^2)
      atTop (𝓝 ((t : ℝ)/pngQuadraticConstant a)))
    (hOrder : ∀ t s : T, ∀ᶠ N in atTop,
      pngEndpointTime (p N t) (q N t) < pngEndpointTime (p N s) (q N s) ↔ t.val < s.val)
    (hSp : ∀ t s : T, t.val < s.val → ∀ᶠ N in atTop, p N t ≤ p N s ∧ q N s ≤ q N t)
    (hc' : ∀ t : T, t.val < c ∧ -t.val < d)
    (hC : ∀ t : T, 0 < (pngCubicConstant a)⁻¹*a*c/(1+2*pngAngularRate B) -
      |t.val/pngQuadraticConstant a| *pngAngularRate B)
    (hD : ∀ t : T, 0 < (pngCubicConstant a)⁻¹*a*d/(1+2*pngAngularRate B) -
      |t.val/pngQuadraticConstant a| *pngAngularRate B)
    (hcr : ∀ t, δ ≤ c-r t) (hdr : ∀ t, δ ≤ d+r t)
    (hGap : ∀ t s : T, t.val < s.val → 2*δ ≤ r s-r t) :
    Tendsto (fun N => (1 - pngBandMatrix T a (ε N) c d (p N) (q N) β (M N)).det) atTop
      (𝓝 (μ {P | ∀ t : T, P 0 t.val ≤ β t}).toReal) := by
  classical
  let L := -(∑ t : T, |β t|)
  have hL (t : T) : L ≤ β t :=
    (neg_le_neg (Finset.single_le_sum (fun i _ => abs_nonneg (β i)) (Finset.mem_univ t))).trans
      (neg_abs_le (β t))
  let center (N : ℕ) (t : T) := pngCurvedCenter a (ε N) t.val (p N t) (q N t)
  let H (N : ℕ) (i : T × Fin (M N+1)) := pngBandHeight (β i.1) (ε N) (center N i.1) i.2.val
  let S (N : ℕ) (i : T × Fin (M N+1)) := ((H N i : ℝ)-center N i.1)*ε N
  let G (N : ℕ) (i : T × Fin (M N+1)) := Real.exp (r i.1*S N i)
  let K (N : ℕ) := pngBandMatrix T a (ε N) c d (p N) (q N) β (M N)
  let K' (N : ℕ) : Matrix (T × Fin (M N+1)) (T × Fin (M N+1)) ℝ :=
    Matrix.of fun i j => conjugateKernel (G N) (fun z => K N z.1 z.2) (i,j)
  let g (z : T × ℝ) := Real.exp (r z.1*z.2)*pngAiryGauge z.1.val z.2
  let Klim := conjugateKernel g (fun z : (T × ℝ) × (T × ℝ) =>
    extendedKernel z.1.1.val z.1.2 z.2.1.val z.2.2)
  have hReal (N : ℕ) (i j : T × Fin (M N+1)) : K' N i j = Real.exp (r i.1*S N i-r j.1*S N j)*K N i j := by
    simp only [K', Matrix.of_apply, conjugateKernel, G, Real.exp_sub, div_eq_mul_inv]
  have hPos : ∀ᶠ N in atTop, a*Real.exp (ε N*c) < 1 ∧ a*Real.exp (-(ε N*c)) < 1 ∧
      a*Real.exp (ε N*d) < 1 ∧ a*Real.exp (-(ε N*d)) < 1 := by
    have hNear (s : ℝ) : ∀ᶠ N in atTop, a*Real.exp (ε N*s) < 1 := by
      have h := he.mul_const s
      rw [zero_mul] at h
      have h' : Tendsto (fun N => a*Real.exp (ε N*s)) atTop (𝓝 a) := by
        simpa only [Real.exp_zero,mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp h).const_mul a
      exact h'.eventually (gt_mem_nhds (hab.trans hb))
    filter_upwards [hNear c, hNear (-c), hNear d, hNear (-d)] with N h₁ h₂ h₃ h₄
    exact ⟨h₁,by simpa only [mul_neg] using h₂,h₃,by simpa only [mul_neg] using h₄⟩
  have hS (N : ℕ) (i : T × Fin (M N+1)) :
      pngBandGrid β (ε N) i.1 i.2.val-ε N ≤ S N i ∧ S N i ≤ pngBandGrid β (ε N) i.1 i.2.val :=
    pngBandHeight_comparison (hε N) i.2.val
  have hCenter (N : ℕ) (t : T) :
      (center N t-pngHeightConstant a*pngEndpointMid (p N t) (q N t))*ε N = -t.val^2 := by
    unfold center pngCurvedCenter
    field_simp [(hε N).ne']
    ring
  have hTrans (t s : T) (hts : t.val<s.val) : ∀ᶠ N in atTop,
      |pngEndpointMid (p N s) (q N s)-pngEndpointMid (p N t) (q N t)| ≤
        pngEndpointTime (p N s) (q N s)-pngEndpointTime (p N t) (q N t) := by
    filter_upwards [hSp t s hts] with N hN
    rw [abs_le]
    unfold pngEndpointMid pngEndpointTime
    constructor <;> linarith [show (p N t : ℝ) ≤ p N s by exact_mod_cast hN.1,
      show (q N s : ℝ) ≤ q N t by exact_mod_cast hN.2]
  have hPair (t s : T) : ∃ C > 0, ∀ᶠ N in atTop, ∀ i j : Fin (M N+1),
      |K' N (t,i) (s,j)/ε N| ≤ C * Real.exp (-δ*pngBandGrid β (ε N) t i.val) *
        Real.exp (-δ*pngBandGrid β (ε N) s j.val) := by
    obtain ⟨C,hC₀,hBnd⟩ := eventually_pngScaledExtendedKernel_gauged_bound ha hab hb hc hd he
      (Eventually.of_forall hε) (fun N => p N t) (fun N => q N t)
      (fun N => p N s) (fun N => q N s) (fun N => center N t) (fun N => center N s) (hm t) (hm s)
      (hu t) (hu s) (show Tendsto _ atTop (𝓝 (0-t.val^2)) by simp [hCenter])
      (show Tendsto _ atTop (𝓝 (0-s.val^2)) by simp [hCenter])
      (hC t) (hD s) (hOrder t s) (hTrans t s) (1-L) (r t) (r s) δ (hcr t) (hdr s) (hGap t s)
    refine ⟨C*Real.exp (2*δ),mul_pos hC₀ (Real.exp_pos _),?_⟩
    filter_upwards [hBnd,hPos,he.eventually (gt_mem_nhds zero_lt_one)] with N hN hPN heN i j
    have ht : -(1-L) ≤ S N (t,i) := by
      have hGrid : β t ≤ pngBandGrid β (ε N) t i.val := by unfold pngBandGrid; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hε N).le)
      linarith [hL t, (hS N (t,i)).1]
    have hs : -(1-L) ≤ S N (s,j) := by
      have hGrid : β s ≤ pngBandGrid β (ε N) s j.val := by unfold pngBandGrid; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hε N).le)
      linarith [hL s, (hS N (s,j)).1]
    have h := hN (H N (t,i)) (H N (s,j)) ht hs
    rw [hReal,mul_div_assoc]
    change |Real.exp (r t*S N (t,i)-r s*S N (s,j))*(pngIntegerKernel a
      (p N t) (q N t) (H N (t,i)) (p N s) (q N s) (H N (s,j)) (ε N*c) (ε N*d)/ε N)| ≤ _
    rw [pngIntegerKernel_div_eq_scaled ha (hab.trans hb) (hε N) hPN.1 hPN.2.1 hPN.2.2.1 hPN.2.2.2]
    apply h.trans
    calc
      _ ≤ C*Real.exp (2*δ - δ*pngBandGrid β (ε N) t i.val - δ*pngBandGrid β (ε N) s j.val) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀.le
        change -δ*S N (t,i) - δ*S N (s,j) ≤ _
        have h₁ := mul_le_mul_of_nonpos_left (hS N (t,i)).1 (neg_nonpos.mpr hδ.le)
        have h₂ := mul_le_mul_of_nonpos_left (hS N (s,j)).1 (neg_nonpos.mpr hδ.le)
        nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left heN.le hδ.le]
      _ = _ := by
        rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
  choose A hA hB using hPair
  let C := ∑ t : T, ∑ s : T, A t s
  have hC₀ : 0 ≤ C := Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun s _ => (hA t s).le
  have hB' : ∀ᶠ N in atTop, ∀ t s : T, ∀ i j : Fin (M N+1),
      |K' N (t,i) (s,j)/ε N| ≤ A t s * Real.exp (-δ*pngBandGrid β (ε N) t i.val) *
        Real.exp (-δ*pngBandGrid β (ε N) s j.val) :=
    (Filter.eventually_all).2 fun t => (Filter.eventually_all).2 (hB t)
  have hEnv : ∀ᶠ N in atTop, ∀ i j : T × Fin (M N+1), |K' N i j/ε N| ≤
      C*Real.exp (-δ*pngBandGrid β (ε N) i.1 i.2.val)*Real.exp (-δ*pngBandGrid β (ε N) j.1 j.2.val) := by
    filter_upwards [hB'] with N hN i j
    apply (hN i.1 j.1 i.2 j.2).trans
    have h : A i.1 j.1 ≤ C :=
      (Finset.single_le_sum (fun s _ => (hA i.1 s).le) (Finset.mem_univ j.1)).trans
        (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun s _ => (hA t s).le) (Finset.mem_univ i.1))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (Real.exp_pos _).le
  have hPoint (t s : T) (x y : ℝ) (i j : ∀ N, Fin (M N+1))
      (hx : Tendsto (fun N => pngBandGrid β (ε N) t (i N).val) atTop (𝓝 x))
      (hy : Tendsto (fun N => pngBandGrid β (ε N) s (j N).val) atTop (𝓝 y)) :
      Tendsto (fun N => K' N (t,i N) (s,j N)/ε N) atTop (𝓝 (Klim ((t,x),(s,y)))) := by
    have hsx : Tendsto (fun N => S N (t,i N)) atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hx.sub he) hx
        (Eventually.of_forall fun N => (hS N _).1) (Eventually.of_forall fun N => (hS N _).2)
    have hsy : Tendsto (fun N => S N (s,j N)) atTop (𝓝 y) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hy.sub he) hy
        (Eventually.of_forall fun N => (hS N _).1) (Eventually.of_forall fun N => (hS N _).2)
    have hCenterT (t : T) (i : ∀ N, Fin (M N+1)) (z : ℝ)
        (ht : Tendsto (fun N => S N (t,i N)) atTop (𝓝 z)) :
        Tendsto (fun N => ((H N (t,i N) : ℝ)-pngHeightConstant a*pngEndpointMid (p N t) (q N t))*ε N)
          atTop (𝓝 (z-t.val^2)) := by
      apply (ht.sub_const (t.val^2)).congr
      intro N
      have h := hCenter N t
      unfold S
      nlinarith only [h]
    have hNp (t : T) : ∀ᶠ N in atTop, 0 ≤ pngEndpointMid (p N t) (q N t) :=
      Eventually.of_forall fun N => by unfold pngEndpointMid; positivity
    have hK := tendsto_pngScaledExtendedKernel ha hab hb hc hd he (Eventually.of_forall hε)
      (hNp t) (hNp s) (hm t) (hm s) (hu t) (hu s) (hCenterT t i x hsx) (hCenterT s j y hsy)
      (hc' t).1 (hc' s).2 (hC t) (hD s) (hOrder t s)
    have hG' := Real.continuous_exp.continuousAt.tendsto.comp ((hsx.const_mul (r t)).sub (hsy.const_mul (r s)))
    have h := hG'.mul hK
    have hEq : Real.exp (r t*x-r s*y) *
        (pngAiryGauge t.val x * pngAiryGauge (-s.val) y * extendedKernel t.val x s.val y) =
        Klim ((t,x),(s,y)) := by
      unfold Klim conjugateKernel g pngAiryGauge
      rw [Real.exp_sub, mul_inv_rev, ← Real.exp_neg]
      have he' : (-s.val)^3/3-y*(-s.val) = -(s.val^3/3-y*s.val) := by ring
      rw [he']
      ring
    rw [hEq] at h
    apply h.congr'
    filter_upwards [hPos] with N hN
    rw [hReal,mul_div_assoc]
    rw [show K N (t,i N) (s,j N) / ε N = _ from pngIntegerKernel_div_eq_scaled ha (hab.trans hb) (hε N)
      hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 _ _ _ _ _ _]
    rfl
  have h := tendsto_pngBandFredholm K' Klim β L hL ε hε he hCap hPoint hC₀ hδ hEnv
  change Tendsto _ atTop (𝓝 (fredholmSeries _ (thresholdConjugatedAiryKernel T (β ∘ Prod.fst) g))) at h
  rw [fredholmSeries_thresholdConjugatedAiryKernel hμ T β g (fun z => mul_ne_zero (Real.exp_pos _).ne'
    (Real.exp_pos _).ne') L hL] at h
  apply h.congr
  intro N
  exact det_one_sub_conjugateKernel (G N) (K N) (fun _ => (Real.exp_pos _).ne')

end

end SixVertexJams.GeometricLPP

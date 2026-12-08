import AggarwalHuang.SquareRootQuantileWindows

/-!
# Quantitative count separation in the paper's rank windows
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

def edgeLeftCountSlope (a b : ℝ) : ℝ := a/((2/3:ℝ)*b)^(1/3:ℝ)
def edgeRightCountSlope (a b : ℝ) : ℝ := a/(Real.sqrt 2*((2/3:ℝ)*b)^(1/3:ℝ))
def edgeFullDepthCountSlope (a b : ℝ) : ℝ := a/(2*Real.sqrt 2*((2/3:ℝ)*b))

theorem edgeCountSlopes_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0<edgeLeftCountSlope a b ∧ 0<edgeRightCountSlope a b ∧ 0<edgeFullDepthCountSlope a b := by
  unfold edgeLeftCountSlope edgeRightCountSlope edgeFullDepthCountSlope
  constructor
  · positivity
  · constructor <;> positivity

theorem quantile_rankWindow_mass_scale {N k M : ℝ} (hN : 0<N) (hk : 0<k) :
    N*(M*k^(-(1/3:ℝ))/N^(2/3:ℝ))*(k/N)^(1/3:ℝ)=M := by
  have hNP : N^(2/3:ℝ)*N^(1/3:ℝ)=N := by
    rw [←Real.rpow_add hN]
    norm_num
  have hKP : k^(1/3:ℝ)≠0 := (Real.rpow_pos_of_pos hk _).ne'
  have hN₂ : N^(2/3:ℝ)≠0 := (Real.rpow_pos_of_pos hN _).ne'
  have hN₁ : N^(1/3:ℝ)≠0 := (Real.rpow_pos_of_pos hN _).ne'
  rw [Real.div_rpow hk.le hN.le,Real.rpow_neg hk.le]
  field_simp [hKP,hN₂,hN₁]
  nlinarith only [congrArg (fun z : ℝ => M*z) hNP]

theorem edgeQuantile_sqrtDepth_ge_mass {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b x p : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hp : 0≤p) (hMass : (∫ y in x..E,f y)=p) :
    edgeLeftCountSlope a b*p^(1/3:ℝ)≤a*Real.sqrt (E-x) := by
  let B := (2/3:ℝ)*b
  have hB : 0<B := by unfold B; positivity
  have hUpper := (edgeMass_bounds_of_squareRootDensity hf h hx).2
  rw [hMass] at hUpper
  have hR := Real.rpow_le_rpow hp hUpper (by norm_num : (0:ℝ)≤1/3)
  rw [Real.mul_rpow hB.le (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _),
    ←Real.rpow_mul (sub_nonneg.mpr hx.2),show (3/2:ℝ)*(1/3)=1/2 by norm_num,
    ←Real.sqrt_eq_rpow] at hR
  have hPow : 0<B^(1/3:ℝ) := Real.rpow_pos_of_pos hB _
  have hMul := mul_le_mul_of_nonneg_left hR (div_nonneg ha.le hPow.le)
  change (a/B^(1/3:ℝ))*p^(1/3:ℝ)≤_
  exact hMul.trans_eq (by field_simp)

theorem edgeQuantile_halfSqrtDepth_ge_mass {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b x p : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hp : 0≤p) (hMass : (∫ y in x..E,f y)=p) :
    edgeRightCountSlope a b*p^(1/3:ℝ)≤a*Real.sqrt ((E-x)/2) := by
  have hRoot := edgeQuantile_sqrtDepth_ge_mass hf ha hb h hx hp hMass
  have hS : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h := div_le_div_of_nonneg_right hRoot hS.le
  calc
    edgeRightCountSlope a b*p^(1/3:ℝ)=(edgeLeftCountSlope a b*p^(1/3:ℝ))/Real.sqrt 2 := by
      unfold edgeRightCountSlope edgeLeftCountSlope
      ring
    _ ≤ (a*Real.sqrt (E-x))/Real.sqrt 2 := h
    _ = a*Real.sqrt ((E-x)/2) := by rw [Real.sqrt_div (sub_nonneg.mpr hx.2)]; ring

theorem edgeQuantile_left_countWindow_lower {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b x N k M : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hN : 0<N) (hk : 0<k) (hM : 0≤M)
    (hMass : (∫ y in x..E,f y)=k/N) :
    let ε := M*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    edgeLeftCountSlope a b*M≤N*ε*(a*Real.sqrt (E-x)) := by
  intro ε
  have hRoot := edgeQuantile_sqrtDepth_ge_mass hf ha hb h hx (div_nonneg hk.le hN.le) hMass
  have hE : 0≤ε := by unfold ε; positivity
  have hMul := mul_le_mul_of_nonneg_left hRoot (mul_nonneg hN.le hE)
  have hScale := quantile_rankWindow_mass_scale (M:=M) hN hk
  exact (le_of_eq (by calc
    edgeLeftCountSlope a b*M=edgeLeftCountSlope a b*(N*ε*(k/N)^(1/3:ℝ)) := by rw [hScale]
    _ = (N*ε)*(edgeLeftCountSlope a b*(k/N)^(1/3:ℝ)) := by ring)).trans hMul

theorem edgeQuantile_right_countWindow_lower {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b x N k M : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hN : 0<N) (hk : 0<k) (hM : 0≤M)
    (hMass : (∫ y in x..E,f y)=k/N) :
    let ε := M*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    min (edgeRightCountSlope a b*M) (edgeFullDepthCountSlope a b*k)≤
      N*min ε ((E-x)/2)*(a*Real.sqrt ((E-x)/2)) := by
  intro ε
  have hRoot := edgeQuantile_halfSqrtDepth_ge_mass hf ha hb h hx (div_nonneg hk.le hN.le) hMass
  have hE : 0≤ε := by unfold ε; positivity
  by_cases hSmall : ε≤(E-x)/2
  · rw [min_eq_left hSmall]
    apply (min_le_left _ _).trans
    have hMul := mul_le_mul_of_nonneg_left hRoot (mul_nonneg hN.le hE)
    have hScale := quantile_rankWindow_mass_scale (M:=M) hN hk
    exact (le_of_eq (by calc
      edgeRightCountSlope a b*M=edgeRightCountSlope a b*(N*ε*(k/N)^(1/3:ℝ)) := by rw [hScale]
      _ = (N*ε)*(edgeRightCountSlope a b*(k/N)^(1/3:ℝ)) := by ring)).trans hMul
  · rw [min_eq_right (le_of_not_ge hSmall)]
    apply (min_le_right _ _).trans
    let B := (2/3:ℝ)*b
    have hB : 0<B := by unfold B; positivity
    have hD : 0≤E-x := sub_nonneg.mpr hx.2
    have hUpper := (edgeMass_bounds_of_squareRootDensity hf h hx).2
    rw [hMass] at hUpper
    have hS : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hRpow : (E-x)^(3/2:ℝ)=(E-x)*Real.sqrt (E-x) := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add' hD (by norm_num : (1:ℝ)+(1/2:ℝ)≠0),
        Real.rpow_one,←Real.sqrt_eq_rpow]
    rw [hRpow] at hUpper
    have hMul := mul_le_mul_of_nonneg_left hUpper (show 0≤N*(a/(2*Real.sqrt 2*B)) by positivity)
    have hKN : N*(a/(2*Real.sqrt 2*B))*(k/N)=edgeFullDepthCountSlope a b*k := by
      unfold edgeFullDepthCountSlope B
      field_simp [hN.ne',hS.ne',hB.ne']
    rw [hKN] at hMul
    exact hMul.trans_eq (by rw [Real.sqrt_div hD]; unfold B; field_simp [hB.ne',hS.ne'])


theorem edgeQuantile_left_countMass_increase {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b x N k M : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hN : 0<N) (hk : 0<k) (hM : 0≤M)
    (hMass : (∫ y in x..E,f y)=k/N)
    (hLeft : L≤x-M*k^(-(1/3:ℝ))/N^(2/3:ℝ)) :
    let ε := M*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    edgeLeftCountSlope a b*M≤N*((∫ y in x-ε..E,f y)-(∫ y in x..E,f y)) := by
  intro ε
  have hE : 0≤ε := by unfold ε; positivity
  have hWindow := edgeQuantile_left_countWindow_lower hf ha hb h hx hN hk hM hMass
  have hIntegral := mul_le_mul_of_nonneg_left (edgeMass_increase_of_left_shift hf ha h hE hx.2 hLeft) hN.le
  nlinarith only [hWindow,hIntegral]

theorem edgeQuantile_right_countMass_decrease {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b x N k M : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hN : 0<N) (hk : 0<k) (hM : 0≤M)
    (hMass : (∫ y in x..E,f y)=k/N) :
    let ε := M*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    min (edgeRightCountSlope a b*M) (edgeFullDepthCountSlope a b*k)≤
      N*((∫ y in x..E,f y)-(∫ y in min (x+ε) E..E,f y)) := by
  intro ε
  have hE : 0≤ε := by unfold ε; positivity
  have hWindow := edgeQuantile_right_countWindow_lower hf ha hb h hx hN hk hM hMass
  have hIntegral := mul_le_mul_of_nonneg_left (edgeMass_decrease_of_right_shift hf ha h hE hx) hN.le
  nlinarith only [hWindow,hIntegral]

def edgeCountWindowSlope (a b : ℝ) : ℝ :=
  min (edgeLeftCountSlope a b) (min (edgeRightCountSlope a b) (edgeFullDepthCountSlope a b))

theorem edgeCountWindowSlope_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<edgeCountWindowSlope a b := by
  obtain ⟨hL,hR,hD⟩ := edgeCountSlopes_pos ha hb
  exact lt_min hL (lt_min hR hD)

theorem edgeQuantile_right_countMass_decrease_logWindow {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b x N k ℓ : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hN : 0<N) (hk : 0<k) (hℓ : 1≤ℓ) (hkLarge : ℓ^6≤k)
    (hMass : (∫ y in x..E,f y)=k/N) :
    let ε := ℓ^17*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    edgeCountWindowSlope a b*ℓ^6≤N*((∫ y in x..E,f y)-(∫ y in min (x+ε) E..E,f y)) := by
  intro ε
  have hℓN : 0≤ℓ := zero_le_one.trans hℓ
  have hPow : ℓ^6≤ℓ^17 := pow_le_pow_right₀ hℓ (by norm_num : (6:ℕ)≤17)
  have hc := (edgeCountWindowSlope_pos ha hb).le
  have hRight : edgeCountWindowSlope a b≤edgeRightCountSlope a b :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hDepth : edgeCountWindowSlope a b≤edgeFullDepthCountSlope a b :=
    (min_le_right _ _).trans (min_le_right _ _)
  apply (le_min ?_ ?_).trans (edgeQuantile_right_countMass_decrease hf ha hb h hx hN hk
    (pow_nonneg hℓN 17) hMass)
  · exact mul_le_mul hRight hPow (pow_nonneg hℓN 6) (edgeCountSlopes_pos ha hb).2.1.le
  · exact mul_le_mul hDepth hkLarge (pow_nonneg hℓN 6) (edgeCountSlopes_pos ha hb).2.2.le

end
end AggarwalHuang

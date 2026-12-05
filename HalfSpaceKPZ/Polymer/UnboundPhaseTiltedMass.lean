module

public import HalfSpaceKPZ.Polymer.UpperWindowBounds
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Near-origin concentration of the drifted half-Brownian mass -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A shrinking window controls the log of the normalized tilted mass.
The tail estimate reserves half the deterministic drift for integration. -/
theorem log_tiltedProfileTail_bound_of_local_and_linear {p a δ ε C : ℝ}
    (hp : 0 < p) (ha : 2 ≤ a) (hδ : 0 < δ) (hε : 0 ≤ ε)
    {V : ℝ → ℝ} (mV : Measurable V)
    (hLocal : ∀ y ∈ Ioc 0 δ, |V y| ≤ ε) (hGlobal : ∀ y ∈ Ioi 0, V y ≤ C+y)
    (hFar : C ≤ a*δ/2) (hDen : log 2 ≤ p*a*δ) :
    IntegrableOn (tiltedProfile p (p*a) 0 V) (Ioi 0) ∧
      0 < tiltedProfileTail p (p*a) 0 V ∧
      |log (tiltedProfileTail p (p*a) 0 V)/p| ≤ ε+log 3/p := by
  let q := p*a
  let J := tiltedProfile p q 0 V
  let W (b y : ℝ) := b*exp (-b*(y-0))
  have hq : 0 < q := mul_pos hp (by linarith)
  have hq₂ : 0 < q/2 := by positivity
  have mJ : Measurable J := by
    unfold J tiltedProfile
    fun_prop
  have hJ₀ (y : ℝ) : 0 ≤ J y := by unfold J tiltedProfile; positivity
  have hJbound (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : J y ≤ (2*exp (p*C))*W (q/2) y := by
    have hE : p*V y-q*y ≤ p*C-(q/2)*y := by
      have h₁ := mul_le_mul_of_nonneg_left (hGlobal y hy) hp.le
      have h₂ : p ≤ q/2 := by unfold q; nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr ha)]
      have h₃ := mul_le_mul_of_nonneg_right h₂ hy.le
      linarith
    calc
      _ = q*exp (p*V y-q*y) := by unfold J tiltedProfile; rw [sub_zero,sub_eq_add_neg,exp_add]; ring_nf
      _ ≤ q*exp (p*C-(q/2)*y) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hE) hq.le
      _ = _ := by unfold W; rw [sub_zero,sub_eq_add_neg,exp_add]; ring_nf
  have hJ : IntegrableOn J (Ioi 0) := by
    refine ((integrableOn_tiltDensity 0 0 hq₂).const_mul (2*exp (p*C))).mono'
      mJ.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ ?_))
    rw [Real.norm_of_nonneg (hJ₀ y)]
    exact hJbound y hy
  have hJW := hJ.mono_set (s := Ioc 0 δ) Ioc_subset_Ioi_self
  have hJT := hJ.mono_set (s := Ioi δ) (Ioi_subset_Ioi hδ.le)
  have hW := (integrableOn_tiltDensity 0 0 hq).mono_set (s := Ioc 0 δ) Ioc_subset_Ioi_self
  have hWin : (∫ y in Ioc (0:ℝ) δ, W q y) = 1-exp (-q*δ) := by
    simpa only [W,zero_add] using integral_tiltDensity_window 0 hδ.le hq
  have hLocalLo : exp (-p*ε)*(1-exp (-q*δ)) ≤ ∫ y in Ioc (0:ℝ) δ, J y := by
    rw [← hWin,← integral_const_mul]
    apply setIntegral_mono_on (hW.const_mul _) hJW measurableSet_Ioc
    intro y hy
    have hl := (abs_le.mp (hLocal y hy)).1
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by rw [neg_mul]; linarith [mul_le_mul_of_nonneg_left hl hp.le])) (by
      exact mul_nonneg hq.le (exp_nonneg _))
  have hLocalHi : (∫ y in Ioc (0:ℝ) δ, J y) ≤ exp (p*ε)*(1-exp (-q*δ)) := by
    rw [← hWin,← integral_const_mul]
    apply setIntegral_mono_on hJW (hW.const_mul _) measurableSet_Ioc
    intro y hy
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hLocal y hy)).2 hp.le))
      (mul_nonneg hq.le (exp_nonneg _))
  have hTail : (∫ y in Ioi δ, J y) ≤ 2*exp (p*(C-a*δ/2)) := by
    have hT := setIntegral_mono_on hJT ((integrableOn_tiltDensity 0 δ hq₂).const_mul (2*exp (p*C)))
      measurableSet_Ioi (fun y hy ↦ hJbound y (hδ.trans hy))
    rw [integral_const_mul,integral_tiltDensity_tail 0 δ hq₂,sub_zero] at hT
    convert hT using 1
    rw [mul_assoc,← exp_add]
    congr 2
    unfold q
    ring
  have hSplit : tiltedProfileTail p q 0 V = (∫ y in Ioc (0:ℝ) δ, J y)+(∫ y in Ioi δ, J y) := by
    unfold tiltedProfileTail
    have hDisj : Disjoint (Ioc (0:ℝ) δ) (Ioi δ) :=
      disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂
    rw [← Ioc_union_Ioi_eq_Ioi hδ.le,
      setIntegral_union hDisj measurableSet_Ioi hJW hJT]
  have hHalf : (1/2:ℝ) ≤ 1-exp (-q*δ) := by
    have h := exp_le_exp.mpr (show -q*δ ≤ -log 2 by rw [neg_mul]; exact neg_le_neg hDen)
    rw [exp_neg,exp_log two_pos] at h
    linarith
  have hLower : exp (-p*ε)/2 ≤ tiltedProfileTail p q 0 V := by
    rw [hSplit]
    have hh : exp (-p*ε)/2 ≤ exp (-p*ε)*(1-exp (-q*δ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hHalf) (exp_nonneg _)
    exact (hh.trans hLocalLo).trans
      (le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ hJ₀ y))
  have hUpper : tiltedProfileTail p q 0 V ≤ 3*exp (p*ε) := by
    have hNear := hLocalHi.trans (mul_le_of_le_one_right (exp_nonneg _) (by linarith [exp_nonneg (-q*δ)]))
    have ht : exp (p*(C-a*δ/2)) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hFar))
    have hTail' : (∫ y in Ioi δ, J y) ≤ 2 := hTail.trans (mul_le_of_le_one_right (by norm_num) ht)
    rw [hSplit]
    have hOne : 1 ≤ exp (p*ε) := one_le_exp_iff.mpr (by positivity)
    linarith
  have hPos : 0 < tiltedProfileTail p q 0 V := (div_pos (exp_pos _) two_pos).trans_le hLower
  refine ⟨hJ,hPos,abs_le.mpr ⟨?_,?_⟩⟩
  · have h := log_le_log (div_pos (exp_pos _) two_pos) hLower
    rw [log_div (exp_ne_zero _) two_ne_zero,log_exp] at h
    rw [le_div_iff₀ hp,neg_mul,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith [log_le_log two_pos (by norm_num : (2:ℝ) ≤ 3)]
  · have h := log_le_log hPos hUpper
    rw [log_mul (by norm_num) (exp_ne_zero _),log_exp] at h
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith

/-- A local modulus and a tight linear upper envelope give the tilted-mass
limit in probability along any sequence of diverging scales. -/
theorem tendstoInMeasure_log_tiltedProfileTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p a δ : ℕ → ℝ) (V : ℕ → Ω → ℝ → ℝ)
    (mV : ∀ n ω, Measurable (V n ω)) (hp : Tendsto p atTop atTop) (ha : Tendsto a atTop atTop)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hCut : Tendsto (fun n ↦ a n*δ n/2) atTop atTop)
    (hLocal : ∀ ε, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ∃ y ∈ Ioc 0 (δ n), ε < |V n ω y|}) atTop (𝓝 0))
    (hGlobal : ∀ η, 0 < η → ∃ C : ℝ, ∀ᶠ n in atTop,
      μ.real {ω | ∃ y ∈ Ioi 0, C+y < V n ω y} ≤ η) :
    TendstoInMeasure μ (fun n ω ↦ log (tiltedProfileTail (p n) (p n*a n) 0 (V n ω))/p n) atTop
      (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ tendsto_order.2 ⟨?_,?_⟩
  · exact fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg
  · intro η hη
    obtain ⟨C,hC⟩ := hGlobal (η/2) (half_pos hη)
    have hA : ∀ᶠ n in atTop, 2 ≤ a n := (tendsto_atTop.1 ha) 2
    have hP : ∀ᶠ n in atTop, 1 ≤ p n := (tendsto_atTop.1 hp) 1
    have hD : ∀ᶠ n in atTop, C ≤ a n*δ n/2 := (tendsto_atTop.1 hCut) C
    have hN : ∀ᶠ n in atTop, log 2/2 ≤ a n*δ n/2 := (tendsto_atTop.1 hCut) (log 2/2)
    have ht : Tendsto (fun n ↦ log 3/p n) atTop (𝓝 (0:ℝ)) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp hp).const_mul (log 3)
    have he : ∀ᶠ n in atTop, log 3/p n < ε/2 := (tendsto_order.1 ht).2 _ (half_pos hε)
    have hL := (tendsto_order.1 (hLocal (ε/2) (half_pos hε))).2 (η/2) (half_pos hη)
    filter_upwards [hC,hA,hP,hδ,hD,hN,he,hL] with n hcn han hpn hδn hdn hnn hen hln
    have hp₀ : 0 < p n := zero_lt_one.trans_le hpn
    have hDen : log 2 ≤ p n*a n*δ n := by
      have hB : log 2 ≤ a n*δ n := by linarith
      calc
        _ ≤ p n*log 2 := le_mul_of_one_le_left (log_nonneg one_le_two) hpn
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hp₀.le
    let A := {ω | ∃ y ∈ Ioc 0 (δ n), ε/2 < |V n ω y|}
    let B := {ω | ∃ y ∈ Ioi 0, C+y < V n ω y}
    have hIncl : {ω | ε ≤ ‖log (tiltedProfileTail (p n) (p n*a n) 0 (V n ω))/p n-0‖} ⊆ A ∪ B := by
      intro ω hω
      by_contra hBad
      have hLoc (y : ℝ) (hy : y ∈ Ioc 0 (δ n)) : |V n ω y| ≤ ε/2 :=
        le_of_not_gt fun h ↦ hBad (Or.inl ⟨y,hy,h⟩)
      have hGlob (y : ℝ) (hy : y ∈ Ioi 0) : V n ω y ≤ C+y :=
        le_of_not_gt fun h ↦ hBad (Or.inr ⟨y,hy,h⟩)
      have h := (log_tiltedProfileTail_bound_of_local_and_linear hp₀ han hδn (half_pos hε).le
        (mV n ω) hLoc hGlob hdn hDen).2.2
      simp only [mem_ofPred_eq,sub_zero,Real.norm_eq_abs] at hω
      linarith
    exact (measureReal_mono hIncl).trans_lt ((measureReal_union_le (μ := μ) A B).trans_lt (by
      change μ.real A < η/2 at hln
      change μ.real B ≤ η/2 at hcn
      linarith))

end HalfSpaceKPZ.Polymer

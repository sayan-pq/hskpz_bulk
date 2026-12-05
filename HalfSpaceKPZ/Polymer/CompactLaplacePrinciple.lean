module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Compact Laplace principle for uniformly converging fields -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The scaled logarithm of the positive-temperature composition restricted to an interval. -/
@[expose] def compactLaplaceValue (β a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.log (∫ x in Icc a b, Real.exp (β*f x)) / β

private theorem interval_inside_ball {a b z δ : ℝ} (hz : z ∈ Icc a b) (hδ : 0 < δ) :
    ∃ u v : ℝ, min (b-a) (δ/2) ≤ v-u ∧
      Icc u v ⊆ Icc a b ∧ ∀ x ∈ Icc u v, |x-z| < δ := by
  let u := max a (z-δ/2)
  let v := min b (z+δ/2)
  let c := min (b-a) (δ/2)
  have hca : c ≤ b-a := min_le_left _ _
  have hcd : c ≤ δ/2 := min_le_right _ _
  refine ⟨u,v,?_,?_,?_⟩
  · change c ≤ v-u
    apply le_sub_iff_add_le.mpr
    unfold u v
    rw [add_max,max_le_iff]
    exact ⟨le_min (by linarith) (by linarith [hz.1]),le_min (by linarith [hz.2]) (by linarith)⟩
  · intro x hx
    exact ⟨(le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩
  · intro x hx
    have h₁ := (le_max_right a (z-δ/2)).trans hx.1
    have h₂ := hx.2.trans (min_le_right b (z+δ/2))
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem compactLaplaceValue_bounds {a b β c M L : ℝ} (hab : a < b) (hβ : 0 < β)
    (hc : 0 < c) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hM : ∀ x ∈ Icc a b, f x ≤ M)
    {u v : ℝ} (huv : c ≤ v-u) (hsub : Icc u v ⊆ Icc a b)
    (hL : ∀ x ∈ Icc u v, L ≤ f x) :
    L + Real.log c / β ≤ compactLaplaceValue β a b f ∧
      compactLaplaceValue β a b f ≤ M + Real.log (b-a) / β := by
  let g (x : ℝ) := Real.exp (β*f x)
  let I := ∫ x in Icc a b, g x
  have mg : ContinuousOn g (Icc a b) := Real.continuous_exp.comp_continuousOn (hf.const_mul β)
  have hg : IntegrableOn g (Icc a b) := mg.integrableOn_compact isCompact_Icc
  have hvol : 0 < v-u := hc.trans_le huv
  have hvol' : u ≤ v := by linarith
  have hlow : c*Real.exp (β*L) ≤ I := by
    calc
      _ ≤ (v-u)*Real.exp (β*L) := mul_le_mul_of_nonneg_right huv (Real.exp_nonneg _)
      _ = ∫ _ in Icc u v, Real.exp (β*L) := by
        rw [setIntegral_const,Real.volume_real_Icc_of_le hvol',smul_eq_mul]
      _ ≤ ∫ x in Icc u v, g x := setIntegral_mono_on
        (integrableOn_const measure_Icc_lt_top.ne) (hg.mono_set hsub)
        measurableSet_Icc (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hL x hx) hβ.le))
      _ ≤ I := setIntegral_mono_set hg (ae_of_all _ fun _ => Real.exp_nonneg _) (Eventually.of_forall hsub)
  have hhi : I ≤ (b-a)*Real.exp (β*M) := by
    rw [← show (∫ _ in Icc a b, Real.exp (β*M)) = (b-a)*Real.exp (β*M) by
      rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul]]
    exact setIntegral_mono_on hg (integrableOn_const measure_Icc_lt_top.ne)
      measurableSet_Icc (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM x hx) hβ.le))
  have hcp : 0 < c*Real.exp (β*L) := mul_pos hc (Real.exp_pos _)
  have hI : 0 < I := hcp.trans_le hlow
  have hlo' := Real.log_le_log hcp hlow
  have hhi' := Real.log_le_log hI hhi
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hlo'
  rw [Real.log_mul (sub_pos.mpr hab).ne' (Real.exp_pos _).ne',Real.log_exp] at hhi'
  change L+Real.log c/β ≤ Real.log I/β ∧ Real.log I/β ≤ M+Real.log (b-a)/β
  constructor
  · apply (le_div_iff₀ hβ).mpr
    rw [add_mul,div_mul_cancel₀ _ hβ.ne',mul_comm L]
    linarith only [hlo']
  · apply (div_le_iff₀ hβ).mpr
    rw [add_mul,div_mul_cancel₀ _ hβ.ne',mul_comm M]
    linarith only [hhi']

/-- The compact Laplace principle holds uniformly in auxiliary endpoints if the limiting
fields have a common spatial modulus on the integration interval. -/
theorem tendstoUniformlyOn_compactLaplaceValue {ι P : Type*} {l : Filter ι} {K : Set P}
    {a b : ℝ} (hab : a < b) {β : ι → ℝ} (hβ : Tendsto β l atTop)
    {F : ι → P × ℝ → ℝ} {f : P × ℝ → ℝ} {M : P → ℝ}
    (hF : ∀ᶠ i in l, ∀ p ∈ K, ContinuousOn (fun x => F i (p,x)) (Icc a b))
    (hU : TendstoUniformlyOn F f l (K ×ˢ Icc a b))
    (hM : ∀ p ∈ K, ∃ z ∈ Icc a b, f (p,z) = M p ∧ IsMaxOn (fun x => f (p,x)) (Icc a b) z)
    (hm : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ K, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |x-y| < δ → |f (p,x)-f (p,y)| < ε) :
    TendstoUniformlyOn (fun i p => compactLaplaceValue (β i) a b (fun x => F i (p,x))) M l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let e := ε/4
  have he : 0 < e := by positivity
  obtain ⟨δ,hδ,hmod⟩ := hm e he
  let c := min (b-a) (δ/2)
  have hc : 0 < c := lt_min (sub_pos.mpr hab) (by positivity)
  have hβpos : ∀ᶠ i in l, 0 < β i := hβ.eventually (eventually_gt_atTop 0)
  have hUL := Metric.tendstoUniformlyOn_iff.mp hU e he
  have hC (k : ℝ) : ∀ᶠ i in l, |k / β i| < e := by
    have h := (tendsto_inv_atTop_zero.comp hβ).const_mul k
    simpa only [div_eq_mul_inv, mul_zero, Real.dist_eq, sub_zero, Function.comp_apply] using
      (Metric.tendsto_nhds.mp h e he)
  filter_upwards [hF,hβpos,hUL,hC (Real.log c),hC (Real.log (b-a))] with i hi hβi hlocal hlo hhi
  intro p hp
  obtain ⟨z,hz,hMz,hmax⟩ := hM p hp
  obtain ⟨u,v,huv,hsub,hball⟩ := interval_inside_ball hz hδ
  have hclose (x : ℝ) (hx : x ∈ Icc a b) : |f (p,x)-F i (p,x)| < e := by
    simpa only [Real.dist_eq] using hlocal (p,x) ⟨hp,hx⟩
  have hupper (x : ℝ) (hx : x ∈ Icc a b) : F i (p,x) ≤ M p + e := by
    have h₁ : f (p,x) ≤ f (p,z) := hmax hx
    have h₂ := (abs_lt.mp (hclose x hx)).1
    linarith [hMz]
  have hlower (x : ℝ) (hx : x ∈ Icc u v) : M p - 2*e ≤ F i (p,x) := by
    have h₁ := (abs_lt.mp (hmod p hp x (hsub hx) z hz (hball x hx))).1
    have h₂ := (abs_lt.mp (hclose x (hsub hx))).2
    linarith [hMz]
  obtain ⟨hl,hr⟩ := compactLaplaceValue_bounds hab hβi hc (hi p hp) hupper huv hsub hlower
  rw [Real.dist_eq,abs_lt]
  have h₁ := (abs_lt.mp hlo).1
  have h₂ := (abs_lt.mp hhi).2
  dsimp [e] at *
  constructor <;> linarith

/-- Uniform convergence of one-dimensional fields implies convergence of the compact soft
maximum, including when the maximizer is at either boundary of the interval. -/
theorem tendsto_compactLaplaceValue {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a < b)
    {β : ι → ℝ} (hβ : Tendsto β l atTop) {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ i in l, ContinuousOn (F i) (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hU : TendstoUniformlyOn F f l (Icc a b)) {z : ℝ} (hz : z ∈ Icc a b)
    (hmax : IsMaxOn f (Icc a b) z) :
    Tendsto (fun i => compactLaplaceValue (β i) a b (F i)) l (𝓝 (f z)) := by
  have hF' : ∀ᶠ i in l, ∀ p : Unit, p ∈ (univ : Set Unit) →
      ContinuousOn (fun x => F i ((p,x) : Unit × ℝ).2) (Icc a b) :=
    hF.mono (fun _ h _ _ => h)
  have hU' : TendstoUniformlyOn (fun i (p : Unit × ℝ) => F i p.2) (fun p => f p.2) l
      (univ ×ˢ Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    exact (hU ε hε).mono (fun _ h p hp => h p.2 hp.2)
  have hm (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ p : Unit, p ∈ (univ : Set Unit) →
        ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| < δ → |f x-f y| < ε := by
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf
    rcases Metric.uniformContinuousOn_iff.mp hu ε hε with ⟨δ,hδ,hδ'⟩
    exact ⟨δ,hδ,fun _ _ x hx y hy hxy => by
      simpa only [Real.dist_eq] using hδ' x hx y hy (by simpa only [Real.dist_eq] using hxy)⟩
  have h := tendstoUniformlyOn_compactLaplaceValue hab hβ hF' hU'
    (M := fun _ => f z) (fun _ _ => ⟨z,hz,rfl,hmax⟩) hm
  exact h.tendsto_at (mem_univ ())

/-- Uniform convergence on a product compact passes from soft composition to the spatial
supremum of the limiting field. Joint continuity supplies the common spatial modulus. -/
theorem tendstoUniformlyOn_compactLaplaceValue_csSup {ι P : Type*} [PseudoMetricSpace P]
    {l : Filter ι} {K : Set P} (hK : IsCompact K) {a b : ℝ} (hab : a < b)
    {β : ι → ℝ} (hβ : Tendsto β l atTop) {F : ι → P × ℝ → ℝ} {f : P × ℝ → ℝ}
    (hF : ∀ᶠ i in l, ContinuousOn (F i) (K ×ˢ Icc a b)) (hf : ContinuousOn f (K ×ˢ Icc a b))
    (hU : TendstoUniformlyOn F f l (K ×ˢ Icc a b)) :
    TendstoUniformlyOn (fun i p => compactLaplaceValue (β i) a b (fun x => F i (p,x)))
      (fun p => sSup ((fun x => f (p,x)) '' Icc a b)) l K := by
  have hslice (g : P × ℝ → ℝ) (hg : ContinuousOn g (K ×ˢ Icc a b)) (p : P) (hp : p ∈ K) :
      ContinuousOn (fun x => g (p,x)) (Icc a b) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hp,hx⟩)
  apply tendstoUniformlyOn_compactLaplaceValue hab hβ (hF.mono (fun i hi => hslice (F i) hi)) hU
  · intro p hp
    obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) (hslice f hf p hp)
    have hg : IsGreatest ((fun x => f (p,x)) '' Icc a b) (f (p,z)) :=
      ⟨mem_image_of_mem _ hz, by rintro _ ⟨x,hx,rfl⟩; exact hmax hx⟩
    exact ⟨z,hz,hg.csSup_eq.symm,hmax⟩
  · intro ε hε
    have hu := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
    obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    refine ⟨δ,hδ,fun p hp x hx y hy hxy => ?_⟩
    have hd : dist (p,x) (p,y) < δ := by
      simpa only [Prod.dist_eq,dist_self,max_eq_right (abs_nonneg (x-y)),Real.dist_eq] using hxy
    simpa only [Real.dist_eq] using hmod (p,x) ⟨hp,hx⟩ (p,y) ⟨hp,hy⟩ hd

/-- On a compact interval, the normalized exponential weights outside
any neighborhood of the unique limiting maximizer tend to zero. -/
theorem tendsto_compactLaplaceMass_outside_ball {ι : Type*} {l : Filter ι}
    {a b : ℝ} (hab : a < b) {β : ι → ℝ} (hβ : Tendsto β l atTop)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ i in l, ContinuousOn (F i) (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hU : TendstoUniformlyOn F f l (Icc a b)) {z : ℝ} (hz : z ∈ Icc a b)
    (hUnique : ∀ x ∈ Icc a b, x ≠ z → f x < f z) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i ↦ (∫ x in Icc a b \ Metric.ball z r, Real.exp (β i*F i x)) /
      (∫ x in Icc a b, Real.exp (β i*F i x))) l (𝓝 0) := by
  let K := Icc a b \ Metric.ball z r
  by_cases hK : K.Nonempty
  · have hKC : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    obtain ⟨w,hw,hW⟩ := hKC.exists_isMaxOn hK (hf.mono sdiff_subset)
    have hwz : w ≠ z := fun h ↦ hw.2 (h ▸ Metric.mem_ball_self hr)
    let e := (f z-f w)/4
    have he : 0 < e := div_pos (sub_pos.mpr (hUnique w hw.1 hwz)) (by norm_num)
    have hLocal := (Metric.continuousWithinAt_iff.mp (hf z hz)) e he
    obtain ⟨δ,hδ,hδ'⟩ := hLocal
    obtain ⟨u,v,huv,hsub,hball⟩ := interval_inside_ball hz hδ
    let c := min (b-a) (δ/2)
    have hc : 0 < c := lt_min (sub_pos.mpr hab) (by positivity)
    have huv' : u ≤ v := sub_nonneg.mp (hc.le.trans huv)
    have hβp : ∀ᶠ i in l, 0 < β i := hβ.eventually (eventually_gt_atTop 0)
    have hUniform := Metric.tendstoUniformlyOn_iff.mp hU e he
    have hLimit : Tendsto (fun i ↦ (b-a)/c*Real.exp (-(β i*e))) l (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hβ.atTop_mul_const he))
      simpa only [Function.comp_apply,mul_zero] using h.const_mul ((b-a)/c)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    · apply Eventually.of_forall
      intro i
      change 0 ≤ (∫ x in K, Real.exp (β i*F i x))/(∫ x in Icc a b, Real.exp (β i*F i x))
      exact div_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    · filter_upwards [hF,hβp,hUniform] with i hi hβi hUi
      let g (x : ℝ) := Real.exp (β i*F i x)
      have hG : IntegrableOn g (Icc a b) :=
        (Real.continuous_exp.comp_continuousOn (hi.const_mul (β i))).integrableOn_compact isCompact_Icc
      have hClose (x : ℝ) (hx : x ∈ Icc a b) : |f x-F i x| < e := by
        simpa only [Real.dist_eq] using hUi x hx
      have hUpper (x : ℝ) (hx : x ∈ K) : g x ≤ Real.exp (β i*(f z-3*e)) := by
        have h1 : f x ≤ f w := hW hx
        have h2 := (abs_lt.mp (hClose x hx.1)).1
        apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβi.le)
        dsimp only [e] at *
        linarith only [h1,h2]
      have hLower (x : ℝ) (hx : x ∈ Icc u v) : Real.exp (β i*(f z-2*e)) ≤ g x := by
        have hd : dist x z < δ := by simpa only [Real.dist_eq] using hball x hx
        have h1 : |f x-f z| < e := by simpa only [Real.dist_eq] using hδ' (hsub hx) hd
        have h2 := abs_lt.mp (hClose x (hsub hx))
        apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβi.le)
        linarith only [(abs_lt.mp h1).1,h2.2]
      have hLow : c*Real.exp (β i*(f z-2*e)) ≤ ∫ x in Icc a b, g x := by
        calc
          _ ≤ (v-u)*Real.exp (β i*(f z-2*e)) :=
            mul_le_mul_of_nonneg_right huv (Real.exp_nonneg _)
          _ = ∫ _ in Icc u v, Real.exp (β i*(f z-2*e)) := by
            rw [setIntegral_const,Real.volume_real_Icc_of_le huv',smul_eq_mul]
          _ ≤ ∫ x in Icc u v, g x := setIntegral_mono_on
            (integrableOn_const measure_Icc_lt_top.ne) (hG.mono_set hsub) measurableSet_Icc hLower
          _ ≤ _ := setIntegral_mono_set hG (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
            (Eventually.of_forall hsub)
      have hHigh : (∫ x in K, g x) ≤ (b-a)*Real.exp (β i*(f z-3*e)) := by
        let C := Real.exp (β i*(f z-3*e))
        have hConst : IntegrableOn (fun _ : ℝ ↦ C) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
        calc
          _ ≤ ∫ _ in K, C := setIntegral_mono_on (hG.mono_set sdiff_subset)
            (hConst.mono_set sdiff_subset) hKC.isClosed.measurableSet hUpper
          _ ≤ ∫ _ in Icc a b, C := setIntegral_mono_set hConst
            (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (Eventually.of_forall sdiff_subset)
          _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul]
      have hPos : 0 < c*Real.exp (β i*(f z-2*e)) := mul_pos hc (Real.exp_pos _)
      change (∫ x in K, g x)/(∫ x in Icc a b, g x) ≤ _
      calc
        _ ≤ ((b-a)*Real.exp (β i*(f z-3*e)))/(c*Real.exp (β i*(f z-2*e))) :=
          div_le_div₀ (by positivity) hHigh hPos hLow
        _ = _ := by
          rw [mul_div_mul_comm,← Real.exp_sub]
          congr 2
          ring
  · have hEmpty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    simpa only [← show K = Icc a b \ Metric.ball z r from rfl,hEmpty,setIntegral_empty,zero_div]
      using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0:ℝ)) l (𝓝 0))

end HalfSpaceKPZ.Polymer

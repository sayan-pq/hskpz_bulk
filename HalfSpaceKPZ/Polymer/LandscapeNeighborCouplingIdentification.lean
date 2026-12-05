module

public import HalfSpaceKPZ.Polymer.LandscapeNeighborGapFromMarginals
public import HalfSpaceKPZ.Polymer.AirySheetIncrementSqueeze
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Identifying the sheet using neighboring increments and marginal tails -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Target increments of a fixed source row. -/
@[expose] def landscapeRowIncrement (A : C(ℝ × ℝ,ℝ)) (x y z : ℝ) : ℝ := A (x,z)-A (x,y)

/-- The limiting conditional bracket obtained from the finite geometric
comparison at fixed depth whenever both neighboring increment gaps are
strictly positive. -/
@[expose] def LandscapeNeighborGapBracketLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℕ → C(ℝ,ℝ)) (X : Ω → C(ℝ × ℝ,ℝ)) : Prop :=
  ∀ a x b : {q : ℚ // 0 < q}, a.val < x.val → x.val < b.val →
    ∀ w y z v : ℚ, w < y → y ≤ z → z < v → ∀ᶠ k : ℕ in atTop,
      ∀ᵐ ω ∂μ,
        airySheetLastPassageIncrement (f ω) a.val w y k < landscapeRowIncrement (X ω) x.val w y →
        landscapeRowIncrement (X ω) x.val z v < airySheetLastPassageIncrement (f ω) b.val z v k →
        airySheetLastPassageIncrement (f ω) a.val y z k ≤ landscapeRowIncrement (X ω) x.val y z ∧
          landscapeRowIncrement (X ω) x.val y z ≤ airySheetLastPassageIncrement (f ω) b.val y z k

private theorem ae_landscapeNeighbor_fixedSlope_bracket {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℕ → C(ℝ,ℝ)) (A X : Ω → C(ℝ × ℝ,ℝ))
    (l : Filter ℕ) [NeBot l] (hl : l ≤ atTop)
    (hA : ∀ᵐ ω ∂μ, ∀ (a : {q : ℚ // 0 < q}) (y z : ℚ),
      Tendsto (fun k ↦ airySheetLastPassageIncrement (f ω) a.val y z k) l
        (𝓝 (landscapeRowIncrement (A ω) a.val y z)))
    (hBracket : LandscapeNeighborGapBracketLaw μ f X)
    (a x b : {q : ℚ // 0 < q}) (hax : a.val < x.val) (hxb : x.val < b.val)
    (hA₁ : UniformParabolicRowPointTails μ a.val (fun u ω ↦ A ω (a.val,u)))
    (hX : UniformParabolicRowPointTails μ x.val (fun u ω ↦ X ω (x.val,u)))
    (hA₂ : UniformParabolicRowPointTails μ b.val (fun u ω ↦ A ω (b.val,u)))
    (y z : ℚ) (hyz : y ≤ z) :
    ∀ᵐ ω ∂μ, landscapeRowIncrement (A ω) a.val y z ≤ landscapeRowIncrement (X ω) x.val y z ∧
      landscapeRowIncrement (X ω) x.val y z ≤ landscapeRowIncrement (A ω) b.val y z := by
  let F := {ω | ¬(landscapeRowIncrement (A ω) a.val y z ≤ landscapeRowIncrement (X ω) x.val y z ∧
    landscapeRowIncrement (X ω) x.val y z ≤ landscapeRowIncrement (A ω) b.val y z)}
  rw [ae_iff]
  change μ F = 0
  refine le_antisymm ?_ zero_le
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [zero_add]
  let d : ℝ≥0∞ := ε*(8:ℝ≥0∞)⁻¹
  have h8 : (8:ℝ≥0∞) ≠ ∞ := by norm_num
  have h8₀ : (8:ℝ≥0∞) ≠ 0 := by norm_num
  have hd : 0 < d := ENNReal.mul_pos hε.ne' (ENNReal.inv_ne_zero.mpr h8)
  have he : 8*d = ε := by
    unfold d
    rw [mul_left_comm,ENNReal.mul_inv_cancel h8₀ h8,mul_one]
  obtain ⟨w,v,hw,hv,hBad⟩ := exists_rational_neighbor_gaps_of_uniformParabolicRowPointTails μ
    (fun u ω ↦ A ω (a.val,u)) (fun u ω ↦ X ω (x.val,u)) (fun u ω ↦ A ω (b.val,u))
    (by exact_mod_cast hax) (by exact_mod_cast hxb) hA₁ hX hA₂ y z 1 zero_lt_one hd
  have hw' : w < y := by exact_mod_cast hw
  have hv' : z < v := by exact_mod_cast hv
  let E := {ω | landscapeRowIncrement (X ω) x.val w y < landscapeRowIncrement (A ω) a.val w y+1 ∨
    landscapeRowIncrement (A ω) b.val z v < landscapeRowIncrement (X ω) x.val z v+1}
  change μ E ≤ 8*d at hBad
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hBracket a x b hax hxb w y z v hw' hyz hv')
  have hAll : ∀ᵐ ω ∂μ, ∀ k : {k : ℕ // K ≤ k},
      airySheetLastPassageIncrement (f ω) a.val w y k < landscapeRowIncrement (X ω) x.val w y →
      landscapeRowIncrement (X ω) x.val z v < airySheetLastPassageIncrement (f ω) b.val z v k →
      airySheetLastPassageIncrement (f ω) a.val y z k ≤ landscapeRowIncrement (X ω) x.val y z ∧
        landscapeRowIncrement (X ω) x.val y z ≤ airySheetLastPassageIncrement (f ω) b.val y z k :=
    ae_all_iff.mpr fun k ↦ hK k k.property
  have hSub : ∀ᵐ ω ∂μ, ω ∈ F → ω ∈ E := by
    filter_upwards [hA,hAll] with ω hAω hAllω hf
    by_contra heω
    have hGap₁ : landscapeRowIncrement (A ω) a.val w y < landscapeRowIncrement (X ω) x.val w y := by
      have h' : landscapeRowIncrement (A ω) a.val w y+1 ≤ landscapeRowIncrement (X ω) x.val w y :=
        le_of_not_gt (fun h ↦ heω (Or.inl h))
      linarith
    have hGap₂ : landscapeRowIncrement (X ω) x.val z v < landscapeRowIncrement (A ω) b.val z v := by
      have h' : landscapeRowIncrement (X ω) x.val z v+1 ≤ landscapeRowIncrement (A ω) b.val z v :=
        le_of_not_gt (fun h ↦ heω (Or.inr h))
      linarith
    have hBand : ∀ᶠ k in l,
        airySheetLastPassageIncrement (f ω) a.val y z k ≤ landscapeRowIncrement (X ω) x.val y z ∧
          landscapeRowIncrement (X ω) x.val y z ≤ airySheetLastPassageIncrement (f ω) b.val y z k := by
      filter_upwards [(hAω a w y).eventually_lt_const hGap₁,
        (hAω b z v).eventually_const_lt hGap₂,(eventually_ge_atTop K).filter_mono hl] with k h₁ h₂ hk
      exact hAllω ⟨k,hk⟩ h₁ h₂
    exact hf ⟨le_of_tendsto (hAω a y z) (hBand.mono fun _ hk ↦ hk.1),
      ge_of_tendsto (hAω b y z) (hBand.mono fun _ hk ↦ hk.2)⟩
  exact (measure_mono_ae hSub).trans (hBad.trans_eq he)

/-- Almost-sure convergence of the reference last-passage increments and
the positive-gap bracket identify the rational increments of the other
sheet. Both fields need only uniform parabolically centered point tails. -/
theorem ae_landscapeRowIncrement_eq_of_neighbor_gapBracketLaw_along
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℕ → C(ℝ,ℝ)) (A X : Ω → C(ℝ × ℝ,ℝ))
    (l : Filter ℕ) [NeBot l] (hl : l ≤ atTop)
    (hA : ∀ᵐ ω ∂μ, ∀ (a : {q : ℚ // 0 < q}) (y z : ℚ),
      Tendsto (fun k ↦ airySheetLastPassageIncrement (f ω) a.val y z k) l
        (𝓝 (landscapeRowIncrement (A ω) a.val y z)))
    (hA' : ∀ x : {q : ℚ // 0 < q}, UniformParabolicRowPointTails μ x.val (fun u ω ↦ A ω (x.val,u)))
    (hX : ∀ x : {q : ℚ // 0 < q}, UniformParabolicRowPointTails μ x.val (fun u ω ↦ X ω (x.val,u)))
    (hBracket : LandscapeNeighborGapBracketLaw μ f X) :
    ∀ᵐ ω ∂μ, ∀ (x : {q : ℚ // 0 < q}) (y z : ℚ),
      landscapeRowIncrement (X ω) x.val y z = landscapeRowIncrement (A ω) x.val y z := by
  have hSides (x : {q : ℚ // 0 < q}) (y z : ℚ) (hyz : y ≤ z) : ∀ᵐ ω ∂μ,
      ∀ a b : {q : ℚ // 0 < q}, a.val < x.val → x.val < b.val →
        landscapeRowIncrement (A ω) a.val y z ≤ landscapeRowIncrement (X ω) x.val y z ∧
          landscapeRowIncrement (X ω) x.val y z ≤ landscapeRowIncrement (A ω) b.val y z := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases hx : a.val < x.val ∧ x.val < b.val
    · exact (ae_landscapeNeighbor_fixedSlope_bracket μ f A X l hl hA hBracket a x b hx.1 hx.2
        (hA' a) (hX x) (hA' b) y z hyz).mono fun _ h _ _ ↦ h
    · exact ae_of_all _ fun _ h₁ h₂ ↦ (hx ⟨h₁,h₂⟩).elim
  have hEq (x : {q : ℚ // 0 < q}) (y z : ℚ) (hyz : y ≤ z) : ∀ᵐ ω ∂μ,
      landscapeRowIncrement (X ω) x.val y z = landscapeRowIncrement (A ω) x.val y z := by
    filter_upwards [hSides x y z hyz] with ω hω
    let g (a : ℝ) := landscapeRowIncrement (A ω) a y z
    let e := landscapeRowIncrement (X ω) x.val y z
    have hg : Continuous g :=
      ((A ω).continuous.comp (continuous_id.prodMk continuous_const)).sub
        ((A ω).continuous.comp (continuous_id.prodMk continuous_const))
    have hx : 0 < (x.val:ℝ) := by exact_mod_cast x.property
    change e = g x.val
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨δ,hδ,hClose⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := (x.val:ℝ))) ε hε
    obtain ⟨a,ha,hax⟩ := exists_rat_btwn (max_lt hx (show (x.val:ℝ)-δ < x.val by linarith))
    obtain ⟨b,hxb,hb⟩ := exists_rat_btwn (show (x.val:ℝ) < x.val+δ by linarith)
    have ha₀ : 0 < (a:ℝ) := (le_max_left _ _).trans_lt ha
    have hb₀ : 0 < (b:ℝ) := hx.trans hxb
    have h₁ : dist (a:ℝ) (x.val:ℝ) < δ := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hax)]
      linarith only [(le_max_right (0:ℝ) ((x.val:ℝ)-δ)).trans_lt ha]
    have h₂ : dist (b:ℝ) (x.val:ℝ) < δ := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hxb)]; linarith
    have h₁' := hClose h₁
    have h₂' := hClose h₂
    have h := hω ⟨a,by exact_mod_cast ha₀⟩ ⟨b,by exact_mod_cast hb₀⟩
      (by exact_mod_cast hax) (by exact_mod_cast hxb)
    change g a ≤ e ∧ e ≤ g b at h
    rw [Real.dist_eq] at h₁' h₂'
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [(abs_lt.mp h₁').1,h.1],by linarith only [(abs_lt.mp h₂').2,h.2]⟩
  have hAll (x : {q : ℚ // 0 < q}) (y z : ℚ) : ∀ᵐ ω ∂μ,
      landscapeRowIncrement (X ω) x.val y z = landscapeRowIncrement (A ω) x.val y z := by
    by_cases hyz : y ≤ z
    · exact hEq x y z hyz
    · filter_upwards [hEq x z y (le_of_not_ge hyz)] with ω hω
      unfold landscapeRowIncrement at hω ⊢
      linarith only [hω]
  exact ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ae_all_iff.mpr (hAll x y)

/-- When the reference increments stabilize, their identification gives
the eventual last-passage identities of the other sheet. -/
theorem ae_isAirySheetLastPassagePair_of_neighbor_gapBracketLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℕ → C(ℝ,ℝ)) (A X : Ω → C(ℝ × ℝ,ℝ))
    (hA : ∀ᵐ ω ∂μ, IsAirySheetLastPassagePair (f ω) (A ω))
    (hTop : ∀ᵐ ω ∂μ, ∀ y : ℝ, X ω (0,y) = f ω 0 y)
    (hA' : ∀ x : {q : ℚ // 0 < q}, UniformParabolicRowPointTails μ x.val (fun u ω ↦ A ω (x.val,u)))
    (hX : ∀ x : {q : ℚ // 0 < q}, UniformParabolicRowPointTails μ x.val (fun u ω ↦ X ω (x.val,u)))
    (hBracket : LandscapeNeighborGapBracketLaw μ f X) :
    ∀ᵐ ω ∂μ, IsAirySheetLastPassagePair (f ω) (X ω) := by
  have hConv : ∀ᵐ ω ∂μ, ∀ (a : {q : ℚ // 0 < q}) (y z : ℚ),
      Tendsto (fun k ↦ airySheetLastPassageIncrement (f ω) a.val y z k) atTop
        (𝓝 (landscapeRowIncrement (A ω) a.val y z)) := by
    filter_upwards [hA] with ω hAω a y z
    have he : (fun k ↦ airySheetLastPassageIncrement (f ω) a.val y z k) =ᶠ[atTop]
        (fun _ ↦ landscapeRowIncrement (A ω) a.val y z) := hAω.2 a y z
    exact tendsto_const_nhds.congr' he.symm
  have hEq := ae_landscapeRowIncrement_eq_of_neighbor_gapBracketLaw_along μ f A X atTop le_rfl hConv hA' hX hBracket
  filter_upwards [hA,hTop,hEq]
    with ω hAω hTopω hAllω
  refine ⟨hTopω,fun x y z ↦ (hAω.2 x y z).mono fun k hk ↦ ?_⟩
  change _ = landscapeRowIncrement (A ω) x.val y z at hk
  change _ = landscapeRowIncrement (X ω) x.val y z
  rwa [hAllω x y z]

end HalfSpaceKPZ.Polymer

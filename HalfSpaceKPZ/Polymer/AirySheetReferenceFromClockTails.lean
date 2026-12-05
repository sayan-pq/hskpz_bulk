module

public import HalfSpaceKPZ.Polymer.AiryCharacteristicClockComparison
public import HalfSpaceKPZ.Polymer.BrownianRectangleClockCoalescence

/-! # Geometric Airy reference from stabilization and characteristic clock tails -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- If increments stabilize pointwise and converge in probability to a
reference increment, their eventual value is the reference increment. -/
theorem ae_eventuallyEq_of_tendstoInMeasure_of_ae_stabilizes
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hConv : TendstoInMeasure μ Z atTop X)
    (hStab : ∀ᵐ ω ∂μ, ∃ v : ℝ, ∀ᶠ n in atTop, Z n ω = v) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z n ω = X ω := by
  obtain ⟨u,hu,hU⟩ := hConv.exists_seq_tendsto_ae
  filter_upwards [hStab,hU] with ω hs hc
  obtain ⟨v,hv⟩ := hs
  have he : (fun n ↦ Z (u n) ω) =ᶠ[atTop] fun _ ↦ v := hu.tendsto_atTop.eventually hv
  have hV := tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm)
  simpa only [hV] using hv

private theorem exists_positive_rational_neighbor_sequences (x : {q : ℚ // 0 < q}) :
    ∃ a b : ℕ → {q : ℚ // 0 < q}, (∀ m, (a m).val < x.val) ∧
      (∀ m, x.val < (b m).val) ∧
      Tendsto (fun m ↦ ((a m).val:ℝ)) atTop (𝓝 (x.val:ℝ)) ∧
      Tendsto (fun m ↦ ((b m).val:ℝ)) atTop (𝓝 (x.val:ℝ)) := by
  let r (m : ℕ) : ℚ := 1/((m:ℚ)+1)
  have hr (m : ℕ) : 0 < r m := by unfold r; positivity
  let a (m : ℕ) : {q : ℚ // 0 < q} := ⟨x.val/(1+r m),by
    exact div_pos x.property (by linarith [hr m])⟩
  let b (m : ℕ) : {q : ℚ // 0 < q} := ⟨x.val*(1+r m),by
    exact mul_pos x.property (by linarith [hr m])⟩
  have hR : Tendsto (fun m ↦ (r m:ℝ)) atTop (𝓝 0) := by
    simpa only [r,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast] using
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun m ↦ 1+(r m:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro m
    change x.val/(1+r m) < x.val
    exact (div_lt_iff₀ (by linarith [hr m])).mpr (by nlinarith only [mul_pos x.property (hr m)])
  · intro m
    change x.val < x.val*(1+r m)
    nlinarith only [mul_pos x.property (hr m)]
  · have h := (tendsto_const_nhds (x := (x.val:ℝ))).div h1 one_ne_zero
    rw [div_one] at h
    refine h.congr fun m ↦ ?_
    simp only [Pi.div_apply,a,Rat.cast_div,Rat.cast_add,Rat.cast_one]
  · simpa only [b,Rat.cast_mul,Rat.cast_add,Rat.cast_one,mul_one] using h1.const_mul (x.val:ℝ)

/-- The Brownian rectangle couplings provide a geometric Airy reference once
the characteristic increments stabilize and the two neighboring clock tails
vanish. The stabilization constant need not be identified in advance. -/
theorem airySheetReferenceCoupling_of_stabilization_and_brownianRectangle_clock_tails
    (hStab : ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ (x : {q : ℚ // 0 < q}) (y z : ℚ),
      ∃ v : ℝ, ∀ᶠ n in atTop, airySheetLastPassageIncrement f x.val y z n = v)
    (hTails : ∀ (d : ℕ → ℕ), StrictMono d →
      ∀ (ν : ProbabilityMeasure
        ((RectangleRankedPaths × RectangleSheetPaths) × (BrownianRectangleRationalQuery → ℕ → ℝ))),
      Tendsto (fun n ↦ (standardBrownianRectangleJointLaw (d n)).map (fun p ↦ (p,
        fun i : BrownianRectangleRationalQuery ↦ brownianRectangleRightmostClocks
          i.1.val i.2 (d n) p.1))) atTop (𝓝 ν) →
      ∀ (x : {q : ℚ // 0 < q}) (y : ℚ),
        (∀ a : {q : ℚ // 0 < q}, a.val < x.val → Tendsto (fun k : ℕ ↦ ν.toMeasure
          {p | airySheetLastPassageStart x.val k < p.2 (a,y) (k+1)}) atTop (𝓝 0)) ∧
        (∀ b : {q : ℚ // 0 < q}, x.val < b.val → Tendsto (fun k : ℕ ↦ ν.toMeasure
          {p | p.2 (b,y) (k+1) < airySheetLastPassageStart x.val k}) atTop (𝓝 0))) :
    AirySheetReferenceCoupling := by
  obtain ⟨u,π,hu,hπ,hRank,hPoints,_⟩ := exists_subseq_standardBrownianRectangleJointLaw
  let s (i : BrownianRectangleRationalQuery) : ℝ := i.1.val
  let t (i : BrownianRectangleRationalQuery) : ℝ := i.2
  have hs (i : BrownianRectangleRationalQuery) : 0 < s i := by
    unfold s
    exact_mod_cast i.1.property
  obtain ⟨v,ν,hv,hν,hProj,hGeo⟩ := exists_subseq_standardBrownianRectangleGeodesicJointLaw
    s t hs hu.tendsto_atTop hπ
  have hClock := hTails (u ∘ v) (hu.comp hv) ν hν
  have hπRank : π.toMeasure.map Prod.fst = parabolicAiryRankedPathLaw := by
    rw [← ProbabilityMeasure.toMeasure_map,hRank]
    rfl
  have hProj' : ν.toMeasure.map Prod.fst = π.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map,hProj]
  have hPres : MeasurePreserving Prod.fst ν.toMeasure π.toMeasure := ⟨measurable_fst,hProj'⟩
  let f (p : ((RectangleRankedPaths × RectangleSheetPaths) × (BrownianRectangleRationalQuery → ℕ → ℝ))) := p.1.1
  let A (p : ((RectangleRankedPaths × RectangleSheetPaths) × (BrownianRectangleRationalQuery → ℕ → ℝ))) := p.1.2
  have hF : ν.toMeasure.map f = parabolicAiryRankedPathLaw := by
    change ν.toMeasure.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hProj',hπRank]
  have hPresF : MeasurePreserving f ν.toMeasure parabolicAiryRankedPathLaw :=
    ⟨measurable_fst.comp measurable_fst,hF⟩
  have hTop := hPres.quasiMeasurePreserving.ae
    (ae_standardBrownianRectangleJointLaw_limit_zeroSource hu.tendsto_atTop hπ)
  have hStable := hPresF.quasiMeasurePreserving.ae hStab
  have hInc (x : {q : ℚ // 0 < q}) (y z : ℚ) (hyz : y ≤ z) : ∀ᵐ p ∂ν.toMeasure,
      ∀ᶠ n in atTop, airySheetLastPassageIncrement (f p) x.val y z n =
        landscapeRowIncrement (A p) x.val y z := by
    obtain ⟨a,b,ha,hb,ta,tb⟩ := exists_positive_rational_neighbor_sequences x
    apply ae_eventuallyEq_of_tendstoInMeasure_of_ae_stabilizes
    · apply tendstoInMeasure_airySheetLastPassageIncrement_of_neighbor_clock_tails
        ν.toMeasure f A (measurable_snd.comp measurable_fst) (fun i : {q : ℚ // 0 < q} ↦ i.val)
        a b (fun i p ↦ p.2 (i,y)) (fun i p ↦ p.2 (i,z)) (hs (x,y))
        (by exact_mod_cast hyz) ta tb
      · intro i k
        filter_upwards [hGeo] with p hp
        have hY : p.2 (i,y) 0 = (y:ℝ) := (hp.1 (i,y)).1
        exact ⟨hY ▸ (hp.1 (i,y)).2.1 (Nat.zero_le (k+1)),
          hp.2 (i,y) (i,z) rfl (by change (y:ℝ) ≤ (z:ℝ); exact_mod_cast hyz) k⟩
      · exact fun m ↦ (hClock x z).1 (a m) (ha m)
      · exact fun m ↦ (hClock x y).2 (b m) (hb m)
    · filter_upwards [hStable] with p hp
      exact hp x y z
  have hAll (x : {q : ℚ // 0 < q}) (y z : ℚ) : ∀ᵐ p ∂ν.toMeasure,
      ∀ᶠ n in atTop, airySheetLastPassageIncrement (f p) x.val y z n =
        landscapeRowIncrement (A p) x.val y z := by
    by_cases h : y ≤ z
    · exact hInc x y z h
    · filter_upwards [hInc x z y (le_of_not_ge h)] with p hp
      filter_upwards [hp] with n hn
      simp only [airySheetLastPassageIncrement,landscapeRowIncrement] at hn ⊢
      linarith only [hn]
  refine ⟨π,hπRank,?_,fun x y ↦ ?_⟩
  · rw [← hProj',ae_map_iff measurable_fst.aemeasurable isMeasurableSet_airySheetLastPassagePairs]
    filter_upwards [hTop,ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ae_all_iff.mpr (hAll x y)]
      with p hp hAll
    exact ⟨hp,hAll⟩
  · rw [Measure.map_map ((ContinuousMap.measurable_eval ((x.val:ℝ),y)).add_const _) measurable_snd]
    exact hPoints x.val y

end HalfSpaceKPZ.Polymer

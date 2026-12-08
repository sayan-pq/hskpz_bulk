import AggarwalHuang.TallRectangleRankEnvelope

/-!
# Measures represented by descending rank profiles

A descending continuous rank profile pushes Lebesgue mass to the
desired finite measure. The rank inverse of the resulting measure is
exactly the profile, including its upper support point at rank zero.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private def clampTallRank (M r : ℝ) : ℝ := max 0 (min r M)

private theorem clampTallRank_mem {M : ℝ} (hM : 0 ≤ M) (r : ℝ) :
    clampTallRank M r ∈ Icc 0 M :=
  ⟨le_max_left _ _,max_le hM (min_le_right _ _)⟩

private theorem clampTallRank_eq {M r : ℝ} (hr : r ∈ Icc 0 M) :
    clampTallRank M r = r := by
  unfold clampTallRank
  rw [min_eq_left hr.2,max_eq_right hr.1]

private theorem continuous_clampTallRank (M : ℝ) : Continuous (clampTallRank M) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem monotone_clampTallRank (M : ℝ) : Monotone (clampTallRank M) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- The law of the profile under Lebesgue measure on the rank interval. -/
def tallRankProfileMeasure (G : ℝ → ℝ) (M : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 M)).map (G ∘ clampTallRank M)

theorem measurable_tallRankProfile_of_continuousOn {G : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hC : ContinuousOn G (Icc 0 M)) :
    Measurable (G ∘ clampTallRank M) :=
  (hC.comp_continuous (continuous_clampTallRank M) (clampTallRank_mem hM)).measurable

theorem measurable_tallRankProfile_of_antitoneOn {G : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hG : AntitoneOn G (Icc 0 M)) :
    Measurable (G ∘ clampTallRank M) := by
  apply Antitone.measurable
  intro r s hrs
  exact hG (clampTallRank_mem hM r) (clampTallRank_mem hM s) (monotone_clampTallRank _ hrs)

theorem tallRankProfileMeasure_total {G : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hG : Measurable (G ∘ clampTallRank M)) :
    (tallRankProfileMeasure G M).real univ = M := by
  rw [tallRankProfileMeasure,measureReal_def,Measure.map_apply hG MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hM]

theorem tallRankProfileMeasure_supported {G : ℝ → ℝ} {M a b : ℝ}
    (hG : Measurable (G ∘ clampTallRank M))
    (hRange : ∀ r ∈ Icc 0 M, G r ∈ Icc a b) :
    tallRankProfileMeasure G M (Icc a b)ᶜ = 0 := by
  rw [tallRankProfileMeasure,Measure.map_apply hG measurableSet_Icc.compl,
    Measure.restrict_apply (hG measurableSet_Icc.compl)]
  have hE : ((G ∘ clampTallRank M) ⁻¹' (Icc a b)ᶜ) ∩ Ioc 0 M = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨hr₁,hr₂⟩
    have hr := Ioc_subset_Icc_self hr₂
    exact hr₁ (by change G (clampTallRank M r) ∈ Icc a b; rw [clampTallRank_eq hr]; exact hRange r hr)
  rw [hE,measure_empty]

theorem tallRankProfileMeasure_tail {G : ℝ → ℝ} {M : ℝ}
    (hG : Measurable (G ∘ clampTallRank M)) (z : ℝ) :
    (tallRankProfileMeasure G M).real (Ici z) =
      volume.real {r | r ∈ Ioc 0 M ∧ z ≤ G r} := by
  rw [tallRankProfileMeasure,measureReal_def,Measure.map_apply hG measurableSet_Ici,
    Measure.restrict_apply (hG measurableSet_Ici)]
  apply congrArg ENNReal.toReal
  apply congrArg volume
  ext r
  constructor
  · rintro ⟨hr₁,hr₂⟩
    exact ⟨hr₂,by
      change z ≤ G (clampTallRank M r) at hr₁
      rwa [clampTallRank_eq (Ioc_subset_Icc_self hr₂)] at hr₁⟩
  · rintro ⟨hr₁,hr₂⟩
    exact ⟨by change z ≤ G (clampTallRank M r); rwa [clampTallRank_eq (Ioc_subset_Icc_self hr₁)],hr₁⟩

private theorem tallRankTail_ge {G : ℝ → ℝ} {M r z : ℝ}
    (hG : Measurable (G ∘ clampTallRank M)) (hOrd : AntitoneOn G (Icc 0 M))
    (hr : r ∈ Icc 0 M) (hz : z ≤ G r) :
    r ≤ (tallRankProfileMeasure G M).real (Ici z) := by
  rw [tallRankProfileMeasure_tail hG]
  have hSub : Ioc 0 r ⊆ {s | s ∈ Ioc 0 M ∧ z ≤ G s} := by
    intro s hs
    have hs' : s ∈ Ioc 0 M := ⟨hs.1,hs.2.trans hr.2⟩
    exact ⟨hs',hz.trans (hOrd (Ioc_subset_Icc_self hs') hr hs.2)⟩
  have hFinite : volume {s | s ∈ Ioc 0 M ∧ z ≤ G s} ≠ ∞ := by
    apply ne_of_lt
    exact (measure_mono (show {s | s ∈ Ioc 0 M ∧ z ≤ G s} ⊆ Ioc 0 M from fun _ h => h.1)).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have h := measureReal_mono (μ := volume) hSub hFinite
  rwa [Real.volume_real_Ioc_of_le hr.1,sub_zero] at h

private theorem tallRankTail_le {G : ℝ → ℝ} {M r z : ℝ}
    (hG : Measurable (G ∘ clampTallRank M)) (hOrd : AntitoneOn G (Icc 0 M))
    (hr : r ∈ Icc 0 M) (hz : G r < z) :
    (tallRankProfileMeasure G M).real (Ici z) ≤ r := by
  rw [tallRankProfileMeasure_tail hG]
  have hSub : {s | s ∈ Ioc 0 M ∧ z ≤ G s} ⊆ Ioc 0 r := by
    intro s hs
    have hs' : s ∈ Ioc 0 M := hs.1
    have hZ : z ≤ G s := hs.2
    refine ⟨hs'.1,?_⟩
    by_contra! hsr
    exact hz.not_ge (hZ.trans (hOrd hr (Ioc_subset_Icc_self hs') hsr.le))
  have h := measureReal_mono (μ := volume) hSub (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rwa [Real.volume_real_Ioc_of_le hr.1,sub_zero] at h

/-- Inverting the measure of a continuous descending profile recovers
the original profile on its whole rank interval. -/
theorem invertedHeight_tallRankProfileMeasure {G : ℝ → ℝ} {M r : ℝ}
    (hM : 0 < M) (hC : ContinuousOn G (Icc 0 M)) (hOrd : AntitoneOn G (Icc 0 M))
    (hr : r ∈ Icc 0 M) :
    invertedHeight (tallRankProfileMeasure G M) r = G r := by
  have hG := measurable_tallRankProfile_of_continuousOn hM.le hC
  let T (z : ℝ) := (tallRankProfileMeasure G M).real (Ici z)
  obtain rfl | hr0 := hr.1.eq_or_lt
  · let S : Set ℝ := {z | T z = 0}
    have hSub : Ioi (G 0) ⊆ S := by
      intro z hz
      have h := tallRankTail_le hG hOrd hr hz
      exact le_antisymm h ENNReal.toReal_nonneg
    have hZero : ∀ z ∈ S, G 0 ≤ z := by
      intro z hz
      by_contra! h
      have hCo := Metric.continuousWithinAt_iff.mp (hC 0 hr)
      obtain ⟨δ,hδ,hNear⟩ := hCo (G 0-z) (sub_pos.mpr h)
      let u := min (M/2) (δ/2)
      have hu : 0 < u := lt_min (half_pos hM) (half_pos hδ)
      have huM : u ∈ Icc 0 M := ⟨hu.le,(min_le_left _ _).trans (half_le_self hM.le)⟩
      have huδ : dist u 0 < δ := by
        rw [Real.dist_eq,sub_zero,abs_of_pos hu]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hd := hNear huM huδ
      rw [Real.dist_eq] at hd
      have huH : z ≤ G u := by
        have hh := neg_abs_le (G u-G 0)
        linarith only [hd,hh]
      have htail := tallRankTail_ge hG hOrd huM huH
      change T z = 0 at hz
      change u ≤ T z at htail
      rw [hz] at htail
      exact hu.not_ge htail
    have hNon : S.Nonempty := (nonempty_Ioi : (Ioi (G 0)).Nonempty).mono hSub
    have hBdd : BddBelow S := ⟨G 0,hZero⟩
    rw [invertedHeight,if_pos rfl]
    exact le_antisymm ((csInf_le_csInf hBdd nonempty_Ioi hSub).trans_eq csInf_Ioi)
      (le_csInf hNon hZero)
  · let S : Set ℝ := {z | r ≤ T z}
    have hIn : G r ∈ S := tallRankTail_ge hG hOrd hr le_rfl
    have hUp (z : ℝ) (hz : z ∈ S) : z ≤ G r := by
      by_contra! h
      have hCo := Metric.continuousWithinAt_iff.mp (hC r hr)
      obtain ⟨δ,hδ,hNear⟩ := hCo (z-G r) (sub_pos.mpr h)
      let d := min (r/2) (δ/2)
      let u := r-d
      have hd : 0 < d := lt_min (half_pos hr0) (half_pos hδ)
      have hu : u ∈ Icc 0 M :=
        ⟨by dsimp [u,d]; linarith only [min_le_left (r/2) (δ/2),hr0],
          (sub_le_self _ hd.le).trans hr.2⟩
      have huδ : dist u r < δ := by
        rw [Real.dist_eq]
        change |r-d-r| < δ
        rw [show r-d-r = -d by ring,abs_neg,abs_of_pos hd]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hn := hNear hu huδ
      rw [Real.dist_eq] at hn
      have huH : G u < z := by
        have hh := le_abs_self (G u-G r)
        linarith only [hn,hh]
      have htail := tallRankTail_le hG hOrd hu huH
      have hh : r ≤ u := (show r ≤ T z from hz).trans htail
      dsimp [u] at hh
      linarith only [hd,hh]
    rw [invertedHeight_of_pos _ hr0]
    exact le_antisymm (csSup_le ⟨G r,hIn⟩ hUp) (le_csSup ⟨G r,fun z hz => hUp z hz⟩ hIn)

theorem antitoneOn_invertedHeight_tallEmpiricalMeasure {N k : ℕ} {x : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hX : Antitone x) :
    AntitoneOn (invertedHeight (tallEmpiricalMeasure k x)) (Icc 0 ((N:ℝ)/k)) := by
  intro r hr s hs hrs
  obtain ⟨i,hi,_,_,hGi⟩ := invertedHeight_tallEmpiricalMeasure_rank hk hN hX hr
  obtain ⟨j,hj,_,_,hGj⟩ := invertedHeight_tallEmpiricalMeasure_rank hk hN hX hs
  have h := max_le_max (show (1:ℕ) ≤ 1 from le_rfl)
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right hrs (Nat.cast_nonneg k)))
  rw [← hi,← hj] at h
  rw [hGi,hGj]
  exact hX (Nat.le_of_add_le_add_right h)

/-- The tail of the empirical measure agrees with that of its rank
profile evaluated at a Lebesgue-uniform rank. -/
theorem tallRankProfileMeasure_empirical_tail {N k : ℕ} {x : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hX : Antitone x) (z : ℝ) :
    (tallRankProfileMeasure (invertedHeight (tallEmpiricalMeasure k x)) ((N:ℝ)/k)).real (Ici z) =
      (tallEmpiricalMeasure k x).real (Ici z) := by
  classical
  let G := invertedHeight (tallEmpiricalMeasure k x)
  let M := (N:ℝ)/(k:ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let m := (Finset.univ.filter fun i : Fin N => z ≤ x i).card
  have hmN : m ≤ N := by
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin N => z ≤ x i) Finset.univ)
    simpa [m] using h
  have hT : tallEmpiricalTail k x z = (m:ℝ)/k := rfl
  have hG := measurable_tallRankProfile_of_antitoneOn hM
    (antitoneOn_invertedHeight_tallEmpiricalMeasure hk hN hX)
  have hh : {r | r ∈ Ioc 0 M ∧ z ≤ G r} = Ioc 0 ((m:ℝ)/k) := by
    ext r
    constructor
    · rintro ⟨hr,hz⟩
      obtain ⟨i,hi,hri,_,hGi⟩ := invertedHeight_tallEmpiricalMeasure_rank hk hN hX (Ioc_subset_Icc_self hr)
      have hz' : z ≤ x i := by rw [← hGi]; exact hz
      have h := tallEmpiricalTail_lower (k := k) hX i hz'
      rw [hT] at h
      exact ⟨hr.1,hri.trans h⟩
    · intro hr
      have hrM : r ∈ Ioc 0 M :=
        ⟨hr.1,hr.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmN) hk'.le)⟩
      obtain ⟨i,hi,hGi⟩ := invertedHeight_tallEmpiricalMeasure_positive hk hX hr.1 hrM.2
      refine ⟨hrM,?_⟩
      change z ≤ invertedHeight (tallEmpiricalMeasure k x) r
      rw [hGi]
      by_contra! h
      have hU := tallEmpiricalTail_upper (k := k) hX i h
      rw [hT] at hU
      have hiz : m ≤ i.val := by exact_mod_cast ((div_le_div_iff_of_pos_right hk').mp hU)
      have him : i.val+1 ≤ m := hi.le.trans (Nat.ceil_le.mpr ((le_div_iff₀ hk').mp hr.2))
      omega
  rw [tallRankProfileMeasure_tail hG,hh,tallEmpiricalMeasure_tail,hT,
    Real.volume_real_Ioc_of_le (by positivity : (0:ℝ) ≤ (m:ℝ)/k),sub_zero]

private theorem tallEmpiricalMeasure_range_of_supported {N k : ℕ} {x : Fin N → ℝ} {a b : ℝ}
    (hS : tallEmpiricalMeasure k x (Icc a b)ᶜ = 0) (i : Fin N) :
    x i ∈ Icc a b := by
  classical
  by_contra! hOut
  have hA : (Measure.dirac (x i)) (Icc a b)ᶜ = 1 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl,Set.indicator_of_mem hOut,Pi.one_apply]
  have hB : 1 ≤ ∑ j : Fin N, (Measure.dirac (x j)) (Icc a b)ᶜ := by
    calc
      _ = (Measure.dirac (x i)) (Icc a b)ᶜ := hA.symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun j : Fin N => (Measure.dirac (x j)) (Icc a b)ᶜ)
        (fun j _ => zero_le) (Finset.mem_univ i)
  rw [tallEmpiricalMeasure, Measure.smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ measurableSet_Icc.compl, tsum_fintype] at hS
  have hP : 0 < ((k:ℝ≥0∞)⁻¹) := ENNReal.inv_pos.mpr (by simp)
  have hQ : 0 < (∑ j : Fin N, (Measure.dirac (x j)) (Icc a b)ᶜ) := zero_lt_one.trans_le hB
  exact (ne_of_gt (ENNReal.mul_pos hP.ne' hQ.ne')) hS

/-- An admissible endpoint represented by a regular descending rank profile. -/
def TallRectangleEndpointProfile (L U : ℝ) (H : ℝ → ℝ) : Prop :=
  let M := L^(3/2:ℝ)
  ContinuousOn H (Icc 0 M) ∧ AntitoneOn H (Icc 0 M) ∧
  (∀ r ∈ Icc 0 M, H r ∈ Icc (-U*L) U) ∧
  (∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M, r ≤ s →
    H r-H s ≤ U*(s^(2/3:ℝ)-r^(2/3:ℝ))) ∧
  TallRectangleLimitClass L U 0 (tallRankProfileMeasure H M)

/-- The endpoint approximation with an explicit regular rank profile. -/
theorem approximate_tallEmpiricalProfile_by_zeroSlack
    {N k : ℕ} {L U κ : ℝ} {x : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hU : 0 ≤ U) (hκ : 0 ≤ κ) (hX : Antitone x)
    (hEmp : TallRectangleLimitClass L U κ (tallEmpiricalMeasure k x)) :
    ∃ H : ℝ → ℝ, TallRectangleEndpointProfile L U H ∧
      ∀ z : ℝ,
        (tallEmpiricalMeasure k x).real (Ici (z+κ)) ≤
          (tallRankProfileMeasure H (L^(3/2:ℝ))).real (Ici z) ∧
        (tallRankProfileMeasure H (L^(3/2:ℝ))).real (Ici z) ≤
          (tallEmpiricalMeasure k x).real (Ici z) := by
  let μ := tallEmpiricalMeasure k x
  let G := invertedHeight μ
  let M := (N:ℝ)/(k:ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hMass : M = L^(3/2:ℝ) := (tallEmpiricalMeasure_total k x).symm.trans hEmp.1
  have hG : AntitoneOn G (Icc 0 M) := antitoneOn_invertedHeight_tallEmpiricalMeasure hk hN hX
  have hR (r : ℝ) (hr : r ∈ Icc 0 M) : G r ∈ Icc (-U*L) U := by
    obtain ⟨i,_,_,_,hI⟩ := invertedHeight_tallEmpiricalMeasure_rank hk hN hX hr
    change invertedHeight (tallEmpiricalMeasure k x) r ∈ _
    rw [hI]
    exact tallEmpiricalMeasure_range_of_supported hEmp.2.1 i
  have hGAP (r : ℝ) (hr : r ∈ Icc 0 M) (s : ℝ) (hs : s ∈ Icc 0 M) (hrs : r ≤ s) :
      G r-G s ≤ U*(s^(2/3:ℝ)-r^(2/3:ℝ))+κ :=
    hEmp.2.2.2 r s hr.1 hrs (hs.2.trans_eq hMass)
  let H := tallRankLowerEnvelope G M U
  obtain ⟨hC,hH,hNear,hSmooth⟩ := tallRankLowerEnvelope_spec hM.le hU hκ hG hR hGAP
  let ν := tallRankProfileMeasure H M
  have hHM := measurable_tallRankProfile_of_continuousOn hM.le hC
  have hGM := measurable_tallRankProfile_of_antitoneOn hM.le hG
  have hVol (F : ℝ → ℝ) (z : ℝ) : volume {r | r ∈ Ioc 0 M ∧ z ≤ F r} ≠ ∞ := by
    apply ne_of_lt
    exact (measure_mono (show {r | r ∈ Ioc 0 M ∧ z ≤ F r} ⊆ Ioc 0 M from fun _ h => h.1)).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hTail (z : ℝ) : μ.real (Ici (z+κ)) ≤ ν.real (Ici z) ∧ ν.real (Ici z) ≤ μ.real (Ici z) := by
    have hEq (t : ℝ) :
      μ.real (Ici t) = volume.real {r | r ∈ Ioc 0 M ∧ t ≤ G r} :=
      (tallRankProfileMeasure_empirical_tail hk hN hX t).symm.trans
        (tallRankProfileMeasure_tail hGM t)
    rw [hEq (z+κ),hEq z,tallRankProfileMeasure_tail hHM]
    constructor
    · apply measureReal_mono _ (hVol H z)
      rintro r ⟨hr,hz⟩
      have h := (hNear r (Ioc_subset_Icc_self hr)).2.1
      exact ⟨hr,by linarith only [h,hz]⟩
    · apply measureReal_mono _ (hVol G z)
      rintro r ⟨hr,hz⟩
      exact ⟨hr,hz.trans (hNear r (Ioc_subset_Icc_self hr)).2.2⟩
  have hClass : TallRectangleLimitClass L U 0 ν := by
    refine ⟨(tallRankProfileMeasure_total hM.le hHM).trans hMass,
      tallRankProfileMeasure_supported hHM (fun r hr => (hNear r hr).1),?_,?_⟩
    · intro z hz
      exact (hTail z).2.trans (hEmp.2.2.1 z hz)
    · intro r s hr hrs hs
      have hr' : r ∈ Icc 0 M := ⟨hr,hrs.trans (hs.trans_eq hMass.symm)⟩
      have hs' : s ∈ Icc 0 M := ⟨hr.trans hrs,hs.trans_eq hMass.symm⟩
      rw [invertedHeight_tallRankProfileMeasure hM hC hH hr',
        invertedHeight_tallRankProfileMeasure hM hC hH hs',add_zero]
      exact hSmooth r hr' s hs' hrs
  refine ⟨H,?_,?_⟩
  · unfold TallRectangleEndpointProfile
    rw [← hMass]
    exact ⟨hC,hH,fun r hr => (hNear r hr).1,hSmooth,hClass⟩
  · rw [← hMass]
    exact hTail

/-- The continuum endpoint has the same tail envelope as the empirical
endpoint and zero spacing slack. The horizontal tolerance is `κ`. -/
theorem approximate_tallEmpiricalMeasure_by_zeroSlack
    {N k : ℕ} {L U κ : ℝ} {x : Fin N → ℝ}
    (hk : 0 < k) (hN : 0 < N) (hU : 0 ≤ U) (hκ : 0 ≤ κ) (hX : Antitone x)
    (hEmp : TallRectangleLimitClass L U κ (tallEmpiricalMeasure k x)) :
    ∃ ν : Measure ℝ, TallRectangleLimitClass L U 0 ν ∧
      ∀ z : ℝ,
        (tallEmpiricalMeasure k x).real (Ici (z+κ)) ≤ ν.real (Ici z) ∧
          ν.real (Ici z) ≤ (tallEmpiricalMeasure k x).real (Ici z) := by
  obtain ⟨H,hH,hClose⟩ := approximate_tallEmpiricalProfile_by_zeroSlack hk hN hU hκ hX hEmp
  exact ⟨tallRankProfileMeasure H (L^(3/2:ℝ)),hH.2.2.2.2,hClose⟩

theorem antitone_tallEmpiricalTail {N k : ℕ} (x : Fin N → ℝ) :
    Antitone (tallEmpiricalTail k x) := by
  classical
  intro a b hab
  unfold tallEmpiricalTail
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  have hSub : (Finset.univ.filter fun i : Fin N => b ≤ x i) ⊆
      (Finset.univ.filter fun i : Fin N => a ≤ x i) := by
    intro i hi
    obtain ⟨hmem,hix⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hmem,hab.trans hix⟩
  exact_mod_cast Finset.card_le_card hSub

private theorem eventually_tallEndpoint_spacingError
    {B L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ N : ℕ, k ≤ N →
      (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      (B/2)*(1/(k:ℝ))^(2/3:ℝ) + (Real.log (N:ℝ))^30/(2*onScaleTime k^2) ≤ ε := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hPowC : Tendsto (fun r : ℝ => r^(2/3:ℝ)) (𝓝 0) (𝓝 (0:ℝ)) := by
    have h := (continuousAt_id.rpow_const (x := (0:ℝ)) (p := (2/3:ℝ)) (Or.inr (by norm_num))).tendsto
    simpa only [id_eq,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using h
  have hInv : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hRank := (tendsto_const_nhds (x := B/2) (f := atTop)).mul (hPowC.comp hInv)
  rw [mul_zero] at hRank
  have hLittle := (isLittleO_log_rpow_rpow_atTop (s := 2/3) 30
    (by norm_num : (0:ℝ)<2/3)).bound (show 0 < ε/L by positivity)
  obtain ⟨A,hA⟩ := eventually_atTop.mp hLittle
  filter_upwards [hRank.eventually_le_const (half_pos hε),eventually_ge_atTop ⌈max A 1⌉₊,
    eventually_gt_atTop (0:ℕ)] with k hK hk hk0
  refine ⟨hk0,fun N hKN hEq => ?_⟩
  have hN : max A 1 ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk.trans hKN)
  have hN1 := (le_max_right A (1:ℝ)).trans hN
  have hLog := hA (N:ℝ) ((le_max_left _ _).trans hN)
  have hP : (N:ℝ)^(2/3:ℝ) = L*onScaleTime k^2 := by
    rw [hEq,Real.mul_rpow (by positivity) (Nat.cast_nonneg k),← Real.rpow_mul hL0.le,
      show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one,onScaleTime_sq]
  change ‖Real.log (N:ℝ) ^ (30:ℝ)‖ ≤ (ε/L)*‖(N:ℝ)^(2/3:ℝ)‖ at hLog
  rw [show (30:ℝ)=((30:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hN1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),hP] at hLog
  have hScale := onScaleTime_pos hk0
  have hD : 0 < 2*onScaleTime k^2 := by positivity
  have hBound : (Real.log (N:ℝ))^30/(2*onScaleTime k^2) ≤ ε/2 := by
    apply (div_le_iff₀ hD).mpr
    convert hLog using 1
    field_simp
  change (B/2)*(1/(k:ℝ))^(2/3:ℝ) ≤ ε/2 at hK
  linarith only [hBound,hK]

/-- The endpoint approximation of Lemma 16.6 via an explicit
rank profile. This uses the outer constant `10 B³` of Proposition
16.3 and works for every fixed aspect ratio. -/
theorem eventually_tallRectangleEndpoint_profileApprox
    {B L ε : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ≤ N →
      (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      ∀ a : Fin N → ℝ, Antitone a → TallRectangleEndpointData k B a →
      ∃ H : ℝ → ℝ, TallRectangleEndpointProfile L (10*B^3) H ∧
        TallTailClose k (fun j => a j/(2*onScaleTime k^2))
          (fun x => (tallRankProfileMeasure H (L^(3/2:ℝ))).real (Ici x)) ε := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  filter_upwards [eventually_tallEndpoint_spacingError (B := B) hL hε] with k hk N hkN hEq a hOrd hData
  let x (j : Fin N) := a j/(2*onScaleTime k^2)
  have hN : 0 < N := hk.1.trans_le hkN
  have hD : 0 < 2*onScaleTime k^2 := mul_pos (by norm_num) (sq_pos_of_pos (onScaleTime_pos hk.1))
  have hX : Antitone x := fun _ _ hij => div_le_div_of_nonneg_right (hOrd hij) hD.le
  let κ := (B/2)*(1/(k:ℝ))^(2/3:ℝ)+(Real.log (N:ℝ))^30/(2*onScaleTime k^2)
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hκE : κ ≤ ε := hk.2 N hkN hEq
  have hData' := tallEmpiricalMeasure_mem_limitClass_of_endpointData hk.1 hN hL hB hEq hOrd hData
  obtain ⟨H,hH,hTail⟩ := approximate_tallEmpiricalProfile_by_zeroSlack hk.1 hN
    (show 0 ≤ 10*B^3 by positivity) hκ hX hData'
  refine ⟨H,hH,?_⟩
  intro z
  have hl := (hTail z).1
  have hu := (hTail z).2
  rw [tallEmpiricalMeasure_tail] at hl hu
  have hAnt := antitone_tallEmpiricalTail (k := k) x
  exact ⟨(sub_le_self _ hε.le).trans ((hAnt (by linarith only [hκE] :
      z+κ ≤ z+ε)).trans hl),
    hu.trans ((hAnt (by linarith only [hε] : z-ε ≤ z)).trans (le_add_of_nonneg_right hε.le))⟩

theorem eventually_tallRectangleEndpoint_classApprox
    {B L ε : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ≤ N →
      (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      ∀ a : Fin N → ℝ, Antitone a → TallRectangleEndpointData k B a →
      ∃ ν : Measure ℝ, TallRectangleLimitClass L (10*B^3) 0 ν ∧
        TallTailClose k (fun j => a j/(2*onScaleTime k^2))
          (fun x => ν.real (Ici x)) ε := by
  filter_upwards [eventually_tallRectangleEndpoint_profileApprox hB hL hε] with k hk N hN hRatio a hOrd hData
  obtain ⟨H,hH,hClose⟩ := hk N hN hRatio a hOrd hData
  exact ⟨tallRankProfileMeasure H (L^(3/2:ℝ)),hH.2.2.2.2,hClose⟩

end

end AggarwalHuang

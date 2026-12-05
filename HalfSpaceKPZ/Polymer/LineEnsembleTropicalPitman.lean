module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageLineCut
import Mathlib.Topology.Order.IntermediateValue

/-! # The tropical Pitman transform preserves finite last passage -/

noncomputable section

public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- The running maximum, clamped at the left endpoint for earlier times. -/
@[expose] def pitmanRunningMaximum (d : C(ℝ,ℝ)) (a t : ℝ) : ℝ :=
  sSup ((fun v : ℝ ↦ d (a+(max a t-a)*v)) '' Icc 0 1)

theorem continuous_pitmanRunningMaximum (d : C(ℝ,ℝ)) (a : ℝ) :
    Continuous (pitmanRunningMaximum d a) := by
  apply isCompact_Icc.continuous_sSup
  exact d.continuous.comp (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ a+(max a p.1-a)*p.2))

theorem pitmanRunningMaximum_eq_sSup (d : C(ℝ,ℝ)) {a t : ℝ} (hat : a ≤ t) :
    pitmanRunningMaximum d a t = sSup (d '' Icc a t) := by
  unfold pitmanRunningMaximum
  rw [max_eq_right hat]
  have himage : (fun v : ℝ ↦ a+(t-a)*v) '' Icc 0 1 = Icc a t := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hv₁ := mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hat)
      exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hat) hv.1],by linarith⟩
    · intro hx
      rcases eq_or_lt_of_le hat with rfl | h
      · have he : x = a := le_antisymm hx.2 hx.1
        exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [he]⟩
      · have hb := sub_pos.mpr h
        refine ⟨(x-a)/(t-a),⟨div_nonneg (sub_nonneg.mpr hx.1) hb.le,
          (div_le_one hb).mpr (sub_le_sub_right hx.2 _)⟩,?_⟩
        change a+(t-a)*((x-a)/(t-a)) = x
        rw [mul_div_cancel₀ _ hb.ne']
        ring
  rw [← himage,image_image]

theorem exists_pitmanRunningMaximum_eq (d : C(ℝ,ℝ)) {a t : ℝ} (hat : a ≤ t) :
    (∃ x ∈ Icc a t, d x = pitmanRunningMaximum d a t) ∧
      ∀ x ∈ Icc a t, d x ≤ pitmanRunningMaximum d a t := by
  rw [pitmanRunningMaximum_eq_sSup d hat]
  obtain ⟨x,hx,he,hm⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr hat) d.continuous.continuousOn
  exact ⟨⟨x,hx,he.symm⟩,fun y hy ↦ (hm y hy).trans_eq he.symm⟩

theorem pitmanRunningMaximum_mono (d : C(ℝ,ℝ)) {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    pitmanRunningMaximum d a s ≤ pitmanRunningMaximum d a t := by
  obtain ⟨x,hx,he⟩ := (exists_pitmanRunningMaximum_eq d has).1
  rw [← he]
  exact (exists_pitmanRunningMaximum_eq d (has.trans hst)).2 x ⟨hx.1,hx.2.trans hst⟩

private theorem pitmanRunningMaximum_split (d : C(ℝ,ℝ)) {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    pitmanRunningMaximum d a t = max (pitmanRunningMaximum d a s) (pitmanRunningMaximum d s t) := by
  obtain ⟨⟨v,hv,he⟩,hB⟩ := exists_pitmanRunningMaximum_eq d (has.trans hst)
  obtain ⟨⟨w,hw,hw'⟩,hW⟩ := exists_pitmanRunningMaximum_eq d hst
  apply le_antisymm
  · rw [← he]
    rcases le_total v s with hvs | hsv
    · exact ((exists_pitmanRunningMaximum_eq d has).2 v ⟨hv.1,hvs⟩).trans (le_max_left _ _)
    · exact (hW v ⟨hsv,hv.2⟩).trans (le_max_right _ _)
  · exact max_le (pitmanRunningMaximum_mono d has hst)
      (hw' ▸ hB w ⟨has.trans hw.1,hw.2⟩)

private theorem exists_first_pitman_level (d : C(ℝ,ℝ)) {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (hCross : pitmanRunningMaximum d a s < pitmanRunningMaximum d s t) :
    ∃ v ∈ Icc s t, d v = pitmanRunningMaximum d a s ∧
      pitmanRunningMaximum d a v = pitmanRunningMaximum d a s := by
  let A := pitmanRunningMaximum d a s
  have hDs : d s ≤ A := (exists_pitmanRunningMaximum_eq d has).2 s ⟨has,le_rfl⟩
  obtain ⟨b,hb,hb'⟩ := (exists_pitmanRunningMaximum_eq d hst).1
  let K := Icc s t ∩ d ⁻¹' Ici A
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_Ici.preimage d.continuous)
  have hKne : K.Nonempty := ⟨b,hb,by change A ≤ d b; rw [hb']; exact hCross.le⟩
  obtain ⟨v,hv,hMin⟩ := hK.exists_isLeast hKne
  have hvs : v ∈ Icc s t := hv.1
  have hDv : A ≤ d v := hv.2
  have hDeq : d v = A := by
    apply le_antisymm _ hDv
    by_contra! hStrict
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hvs.1 d.continuous.continuousOn ⟨hDs,hStrict.le⟩
    have hyK : y ∈ K := ⟨⟨hy.1,hy.2.trans hvs.2⟩,hy'.ge⟩
    have hye : y = v := le_antisymm hy.2 (hMin hyK)
    exact hStrict.ne' (hye ▸ hy')
  refine ⟨v,hvs,hDeq,le_antisymm ?_ (pitmanRunningMaximum_mono d has hvs.1)⟩
  obtain ⟨y,hy,hy'⟩ := (exists_pitmanRunningMaximum_eq d (has.trans hvs.1)).1
  rw [← hy']
  rcases le_total y s with hys | hsy
  · exact (exists_pitmanRunningMaximum_eq d has).2 y ⟨hy.1,hys⟩
  · by_contra! hStrict
    have hyK : y ∈ K := ⟨⟨hsy,hy.2.trans hvs.2⟩,hStrict.le⟩
    have hye : y = v := le_antisymm hy.2 (hMin hyK)
    exact hStrict.ne' (hye.symm ▸ hDeq)

private theorem pitmanRunningMaximum_gap_identity (d : C(ℝ,ℝ)) {a s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) :
    let M : ℝ → ℝ := pitmanRunningMaximum d a
    let e : C(ℝ,ℝ) := ⟨fun v ↦ d v-2*M v,
      d.continuous.sub (continuous_const.mul (continuous_pitmanRunningMaximum d a))⟩
    M s+M t+pitmanRunningMaximum e s t = pitmanRunningMaximum d s t := by
  intro M e
  let A := M s
  let B := pitmanRunningMaximum d s t
  have hM : M t = max A B := pitmanRunningMaximum_split d has hst
  obtain ⟨⟨u,hu,he⟩,hE⟩ := exists_pitmanRunningMaximum_eq e hst
  obtain ⟨⟨v,hv,hv'⟩,hD⟩ := exists_pitmanRunningMaximum_eq d hst
  rcases le_or_gt B A with hBA | hAB
  · have hConst (x : ℝ) (hx : x ∈ Icc s t) : M x = A := by
      apply le_antisymm _ (pitmanRunningMaximum_mono d has hx.1)
      exact (pitmanRunningMaximum_mono d (has.trans hx.1) hx.2).trans_eq (hM.trans (max_eq_left hBA))
    have h₁ := hE v hv
    have h₂ := hD u hu
    change d v-2*M v ≤ pitmanRunningMaximum e s t at h₁
    change d u-2*M u = pitmanRunningMaximum e s t at he
    change d v = B at hv'
    change d u ≤ B at h₂
    rw [hConst v hv,hv'] at h₁
    rw [hConst u hu] at he
    rw [hM,max_eq_left hBA]
    change A+A+pitmanRunningMaximum e s t = B
    linarith only [h₁,h₂,he]
  · obtain ⟨x,hx,hx',hMx⟩ := exists_first_pitman_level d has hst hAB
    have h₁ := hE x hx
    change d x-2*M x ≤ pitmanRunningMaximum e s t at h₁
    change d x = A at hx'
    change M x = A at hMx
    rw [hx',hMx] at h₁
    have h₂ : d u ≤ M u := (exists_pitmanRunningMaximum_eq d (has.trans hu.1)).2
      u ⟨has.trans hu.1,le_rfl⟩
    have h₃ : A ≤ M u := pitmanRunningMaximum_mono d has hu.1
    change d u-2*M u = pitmanRunningMaximum e s t at he
    rw [hM,max_eq_right hAB.le]
    change A+B+pitmanRunningMaximum e s t = B
    linarith only [h₁,h₂,h₃,he]

/-- The tropical Pitman transform of the adjacent pair `base`, `base+1`
with running maximum started at `a`. -/
@[expose] def lineEnsembleTropicalPitmanPair (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (a : ℝ)
    (n : ℕ) : C(ℝ,ℝ) :=
  let M := pitmanRunningMaximum (f (base+1)-f base) a
  have hM := continuous_pitmanRunningMaximum (f (base+1)-f base) a
  ⟨fun x ↦ f n x + (if n = base then M x else if n = base+1 then -M x else 0),
    (f n).continuous.add (by split_ifs <;> first | exact hM | exact hM.neg | exact continuous_const)⟩

theorem lineEnsembleTropicalPitmanPair_off (f : ℕ → C(ℝ,ℝ)) {base n : ℕ} (a : ℝ)
    (h₀ : n ≠ base) (h₁ : n ≠ base+1) : lineEnsembleTropicalPitmanPair f base a n = f n := by
  ext x
  simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,h₀,h₁,ite_false,add_zero]

theorem lineEnsembleLastPassage_one_eq_gap_max (f : ℕ → C(ℝ,ℝ)) (base : ℕ) {s t : ℝ}
    (hst : s ≤ t) : lineEnsembleLastPassage f base 1 s t =
      f base t-f (base+1) s+pitmanRunningMaximum (f (base+1)-f base) s t := by
  let d : C(ℝ,ℝ) := f (base+1)-f base
  let G (v : ℝ) := (f (base+(0+1)) v-f (base+(0+1)) s)+lineEnsembleLastPassage f base 0 v t
  have hG : Continuous G := ((f (base+1)).continuous.sub continuous_const).add
    ((continuous_lineEnsembleLastPassage base 0).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  rw [lineEnsembleLastPassage_succ_eq_sSup f base 0 hst]
  obtain ⟨v,hv,he,hMax⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr hst) hG.continuousOn
  obtain ⟨⟨u,hu,hu'⟩,hB⟩ := exists_pitmanRunningMaximum_eq d hst
  have hEq (x : ℝ) (hx : x ∈ Icc s t) : G x = f base t-f (base+1) s+d x := by
    unfold G d
    rw [lineEnsembleLastPassage_zero f base hx.2]
    change (f (base+1) x-f (base+1) s)+(f base t-f base x) =
      f base t-f (base+1) s+(f (base+1) x-f base x)
    ring
  change sSup (G '' Icc s t) = _
  rw [he,hEq v hv,← hu']
  have hL := hMax u hu
  rw [hEq u hu,hEq v hv] at hL
  linarith only [hL,hB v hv,hu']

/-- Passing through both transformed lines preserves every two-line
last-passage value whose start is at or after the running-maximum origin. -/
theorem lineEnsembleLastPassage_one_tropicalPitmanPair (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    lineEnsembleLastPassage (lineEnsembleTropicalPitmanPair f base a) base 1 s t =
      lineEnsembleLastPassage f base 1 s t := by
  let d := f (base+1)-f base
  let g := lineEnsembleTropicalPitmanPair f base a
  let M := pitmanRunningMaximum d a
  have hg₀ (x : ℝ) : g base x = f base x+M x := by
    simp [g,lineEnsembleTropicalPitmanPair,M,d]
  have hg₁ (x : ℝ) : g (base+1) x = f (base+1) x-M x := by
    simp [g,lineEnsembleTropicalPitmanPair,M,d,sub_eq_add_neg]
  have he : g (base+1)-g base = ⟨fun v ↦ d v-2*M v,
      d.continuous.sub (continuous_const.mul (continuous_pitmanRunningMaximum d a))⟩ := by
    ext x
    change g (base+1) x-g base x = d x-2*M x
    rw [hg₀,hg₁]
    change f (base+1) x-M x-(f base x+M x) = (f (base+1) x-f base x)-2*M x
    ring
  change lineEnsembleLastPassage g base 1 s t = _
  rw [lineEnsembleLastPassage_one_eq_gap_max _ _ hst,lineEnsembleLastPassage_one_eq_gap_max _ _ hst,
    hg₀,hg₁]
  have h := pitmanRunningMaximum_gap_identity d has hst
  change M s+M t+pitmanRunningMaximum _ s t = pitmanRunningMaximum d s t at h
  rw [he]
  linarith only [h]

end HalfSpaceKPZ.Polymer

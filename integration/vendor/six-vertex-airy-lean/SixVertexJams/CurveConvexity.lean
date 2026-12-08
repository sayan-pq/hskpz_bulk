import SixVertexJams.PowerSecant

/-!
# The sign-changing residual in Proposition 3.12

A residual obtained from a strictly convex function of a monotone
coordinate has a positive second moment when its zeroth and first
moments vanish.
-/

namespace SixVertexJams.Spectral

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

private theorem integral_pos_of_nonnegative_and_not_ae_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hNonnegative : 0 ≤ f) (hInt : Integrable f μ) (hNe : ¬ f =ᵐ[μ] 0) :
    0 < ∫ x, f x ∂μ :=
  (integral_nonneg hNonnegative).lt_of_ne' fun h =>
    hNe ((integral_eq_zero_iff_of_nonneg hNonnegative hInt).1 h)

private def negativeSet (R : ℝ → ℝ) : Set ℝ := {x | R x < 0}

private theorem nonpositive_at_csSup {R : ℝ → ℝ} (hR : Continuous R)
    (hNe : (negativeSet R).Nonempty) (hBdd : BddAbove (negativeSet R)) :
    R (sSup (negativeSet R)) = 0 := by
  let s := negativeSet R
  have hSup : sSup s ∈ closure s := csSup_mem_closure hNe hBdd
  have hClosed : IsClosed {x | R x ≤ 0} := isClosed_le hR continuous_const
  have hSub : s ⊆ {x | R x ≤ 0} :=
    fun x h => (show R x < 0 from h).le
  have hh := closure_minimal hSub hClosed hSup
  have hLe : R (sSup s) ≤ 0 := hh
  apply le_antisymm hLe
  by_contra! hLt
  have ho : IsOpen s := isOpen_lt hR continuous_const
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hLt)
  have hRight : sSup s + ε / 2 ∈ s := hBall (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith)
  linarith [le_csSup hBdd hRight]

private theorem nonpositive_at_csInf {R : ℝ → ℝ} (hR : Continuous R)
    (hNe : (negativeSet R).Nonempty) (hBdd : BddBelow (negativeSet R)) :
    R (sInf (negativeSet R)) = 0 := by
  let s := negativeSet R
  have hInf : sInf s ∈ closure s := csInf_mem_closure hNe hBdd
  have hClosed : IsClosed {x | R x ≤ 0} := isClosed_le hR continuous_const
  have hSub : s ⊆ {x | R x ≤ 0} :=
    fun x h => (show R x < 0 from h).le
  have hh := closure_minimal hSub hClosed hInf
  have hLe : R (sInf s) ≤ 0 := hh
  apply le_antisymm hLe
  by_contra! hLt
  have ho : IsOpen s := isOpen_lt hR continuous_const
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hLt)
  have hLeft : sInf s - ε / 2 ∈ s := hBall (by
    rw [Metric.mem_ball, Real.dist_eq,
      show sInf s - ε / 2 - sInf s = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  linarith [csInf_le hBdd hLeft]

private theorem exists_lt_mem_of_not_bddBelow {s : Set ℝ} (h : ¬ BddBelow s) (x : ℝ) :
    ∃ a ∈ s, a < x := by
  by_contra! hNo
  exact h ⟨x, hNo⟩

private theorem exists_gt_mem_of_not_bddAbove {s : Set ℝ} (h : ¬ BddAbove s) (x : ℝ) :
    ∃ a ∈ s, x < a := by
  by_contra! hNo
  exact h ⟨x, hNo⟩

private theorem cutoff_contradiction {μ : Measure ℝ} {R : ℝ → ℝ} (a : ℝ)
    (hR : Integrable R μ) (hXR : Integrable (fun x => x * R x) μ)
    (hZero : ∫ x, R x ∂μ = 0) (hZeroFirst : ∫ x, x * R x ∂μ = 0)
    (hAENe : ¬ R =ᵐ[μ] 0) (ha : R a = 0) (hSign : ∀ x, 0 ≤ (x - a) * R x) :
    False := by
  let G (x : ℝ) := (x - a) * R x
  have hg : G = (fun x => x * R x) - (fun x => a * R x) := by
    funext x
    simp only [G, Pi.sub_apply, sub_mul]
  have hInt : Integrable G μ := by rw [hg]; exact hXR.sub (hR.const_mul a)
  have hI : (∫ x, G x ∂μ) = 0 := by
    rw [hg]
    calc
      _ = (∫ x, x * R x ∂μ) - (∫ x, a * R x ∂μ) := integral_sub hXR (hR.const_mul a)
      _ = 0 := by rw [integral_const_mul, hZero, hZeroFirst, mul_zero, sub_zero]
  have hAE := (integral_eq_zero_iff_of_nonneg hSign hInt).mp hI
  apply hAENe
  filter_upwards [hAE] with x hx
  change R x = 0
  change (x - a) * R x = 0 at hx
  rcases mul_eq_zero.mp hx with he | he
  · exact (sub_eq_zero.mp he).symm ▸ ha
  · exact he

private theorem negativeSet_bounded {μ : Measure ℝ} {R : ℝ → ℝ} (hRcont : Continuous R)
    (hR : Integrable R μ) (hXR : Integrable (fun x => x * R x) μ)
    (hZero : ∫ x, R x ∂μ = 0) (hZeroFirst : ∫ x, x * R x ∂μ = 0)
    (hAENe : ¬ R =ᵐ[μ] 0)
    (hNe : (negativeSet R).Nonempty) (hOrd : (negativeSet R).OrdConnected)
    (hNonnegSome : ∃ x, 0 ≤ R x) :
    BddBelow (negativeSet R) ∧ BddAbove (negativeSet R) := by
  let s := negativeSet R
  obtain ⟨p, hp⟩ := hNonnegSome
  have hp' : p ∉ s := not_lt_of_ge hp
  constructor
  · by_contra hUnbounded
    have hUp : BddAbove s := ⟨p, fun x hx => by
      by_contra! hxp
      obtain ⟨a, ha, hap⟩ := exists_lt_mem_of_not_bddBelow hUnbounded p
      exact hp' (hOrd.out ha hx ⟨hap.le, hxp.le⟩)⟩
    let b := sSup s
    have hb : R b = 0 := nonpositive_at_csSup hRcont hNe hUp
    apply cutoff_contradiction b hR hXR hZero hZeroFirst hAENe hb
    intro x
    rcases le_or_gt x b with hxb | hbx
    · rcases lt_or_eq_of_le hxb with hx | rfl
      · obtain ⟨a, ha, hax⟩ := exists_lt_mem_of_not_bddBelow hUnbounded x
        obtain ⟨c, hc, hxc⟩ := exists_lt_of_lt_csSup hNe hx
        have hn : R x < 0 := hOrd.out ha hc ⟨hax.le, hxc.le⟩
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) hn.le
      · simp
    · have hn : 0 ≤ R x := le_of_not_gt (fun hx => hbx.not_ge (le_csSup hUp hx))
      exact mul_nonneg (sub_nonneg.mpr hbx.le) hn
  · by_contra hUnbounded
    have hLow : BddBelow s := ⟨p, fun x hx => by
      by_contra! hxp
      obtain ⟨b, hb, hpb⟩ := exists_gt_mem_of_not_bddAbove hUnbounded p
      exact hp' (hOrd.out hx hb ⟨hxp.le, hpb.le⟩)⟩
    let a := sInf s
    have ha : R a = 0 := nonpositive_at_csInf hRcont hNe hLow
    have hSign (x : ℝ) : (x - a) * R x ≤ 0 := by
      rcases le_or_gt x a with hxa | hax
      · rcases lt_or_eq_of_le hxa with hx | rfl
        · have hn : 0 ≤ R x := le_of_not_gt (fun hh => hx.not_ge (csInf_le hLow hh))
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) hn
        · simp
      · obtain ⟨b, hb, hxb⟩ := exists_gt_mem_of_not_bddAbove hUnbounded x
        obtain ⟨c, hc, hcx⟩ := exists_lt_of_csInf_lt hNe hax
        have hn : R x < 0 := hOrd.out hc hb ⟨hcx.le, hxb.le⟩
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax.le) hn.le
    have hAENe' : ¬ (-R) =ᵐ[μ] 0 := fun he => hAENe (he.mono fun x hx => by
      simpa only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] using hx)
    refine cutoff_contradiction a hR.neg ?_ ?_ ?_ hAENe' (by simpa using ha) ?_
    · apply hXR.neg.congr
      exact .of_forall fun x => by simp
    · change ∫ x, -R x ∂μ = 0
      rw [integral_neg, hZero, neg_zero]
    · simp_rw [Pi.neg_apply, mul_neg, integral_neg, hZeroFirst, neg_zero]
    · simpa only [Pi.neg_apply, mul_neg, neg_nonneg] using hSign

/-- The sign-change moment implication used to prove positive derivative of
the arctic curve's height. The strict maximum property holds for a strictly
convex function in a strictly monotone coordinate. -/
theorem secondMoment_pos_of_convex_residual {μ : Measure ℝ} {R : ℝ → ℝ}
    (hRcont : Continuous R)
    (hMax : ∀ a b c : ℝ, a < b → b < c → R b < max (R a) (R c))
    (hR : Integrable R μ) (hXR : Integrable (fun x => x * R x) μ)
    (hX2R : Integrable (fun x => x ^ 2 * R x) μ)
    (hZero : ∫ x, R x ∂μ = 0) (hZeroFirst : ∫ x, x * R x ∂μ = 0)
    (hAENe : ¬ R =ᵐ[μ] 0) : 0 < ∫ x, x ^ 2 * R x ∂μ := by
  let s := {x | R x < 0}
  have hNe : s.Nonempty := by
    by_contra hEmpty
    have hNonnegative : 0 ≤ R := fun x => le_of_not_gt (fun hx => hEmpty ⟨x, hx⟩)
    exact hAENe ((integral_eq_zero_iff_of_nonneg hNonnegative hR).1 hZero)
  have hNonnegSome : ∃ x, 0 ≤ R x := by
    by_contra! hAll
    have hN : 0 ≤ -R := fun x => neg_nonneg.mpr (hAll x).le
    have hInt : (∫ x, (-R) x ∂μ) = 0 := by
      simp only [Pi.neg_apply, integral_neg, hZero, neg_zero]
    exact hAENe (((integral_eq_zero_iff_of_nonneg hN hR.neg).1 hInt).mono fun x hx => by
      simpa only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] using hx)
  have hOrd : s.OrdConnected := by
    constructor
    intro a ha c hc b hb
    rcases lt_or_eq_of_le hb.1 with hab | rfl
    · rcases lt_or_eq_of_le hb.2 with hbc | rfl
      · exact (hMax _ _ _ hab hbc).trans (max_lt (show R a < 0 from ha) (show R c < 0 from hc))
      · exact hc
    · exact ha
  obtain ⟨hLow, hUp⟩ := negativeSet_bounded hRcont hR hXR hZero hZeroFirst hAENe hNe hOrd hNonnegSome
  let a := sInf s
  let b := sSup s
  have ha : R a = 0 := nonpositive_at_csInf hRcont hNe hLow
  have hb : R b = 0 := nonpositive_at_csSup hRcont hNe hUp
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hNe
    exact (csInf_le hLow ht).trans (le_csSup hUp ht)
  let G (x : ℝ) := (x - a) * (x - b) * R x
  have hSign : 0 ≤ G := by
    intro x
    by_cases hxA : x ≤ a
    · apply mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxA)
        (sub_nonpos.mpr (hxA.trans hab)))
      exact le_of_not_gt (fun hx => by
        have he : x = a := le_antisymm hxA (csInf_le hLow hx)
        exact (ne_of_lt hx) (he.symm ▸ ha))
    · by_cases hxB : b ≤ x
      · apply mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_trans hab hxB))
          (sub_nonneg.mpr hxB))
        exact le_of_not_gt (fun hx => by
          have he : x = b := le_antisymm (le_csSup hUp hx) hxB
          exact (ne_of_lt hx) (he.symm ▸ hb))
      · have hxA' : a < x := lt_of_not_ge hxA
        have hxB' : x < b := lt_of_not_ge hxB
        obtain ⟨p, hp, hpx⟩ := exists_lt_of_csInf_lt hNe hxA'
        obtain ⟨q, hq, hxq⟩ := exists_lt_of_lt_csSup hNe hxB'
        have hxR : R x < 0 := hOrd.out hp hq ⟨hpx.le, hxq.le⟩
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxA'.le) (sub_nonpos.mpr hxB'.le)) hxR.le
  have hInt : Integrable G μ := by
    have hg : G = (fun x => x ^ 2 * R x) - (fun x => (a + b) * (x * R x)) +
        (fun x => (a * b) * R x) := by
      funext x
      simp only [G, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hg]
    exact (hX2R.sub (hXR.const_mul _)).add (hR.const_mul _)
  have hGNe : ¬ G =ᵐ[μ] 0 := fun he => hAENe (he.mono fun x hx => by
    change (x - a) * (x - b) * R x = 0 at hx
    change R x = 0
    rcases mul_eq_zero.mp hx with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h'
      · exact (sub_eq_zero.mp h').symm ▸ ha
      · exact (sub_eq_zero.mp h').symm ▸ hb
    · exact h')
  have hPos := integral_pos_of_nonnegative_and_not_ae_zero hSign hInt hGNe
  have hEq : (∫ x, G x ∂μ) = ∫ x, x ^ 2 * R x ∂μ := by
    calc
      _ = ∫ x, (x ^ 2 * R x - (a + b) * (x * R x)) + (a * b) * R x ∂μ :=
        integral_congr_ae (.of_forall fun x => by unfold G; ring)
      _ = (∫ x, x ^ 2 * R x ∂μ) - (∫ x, (a + b) * (x * R x) ∂μ) +
          (∫ x, (a * b) * R x ∂μ) := by
        exact (integral_add (hX2R.sub (hXR.const_mul (a + b))) (hR.const_mul (a * b))).trans
          (congrArg (· + (∫ x, (a * b) * R x ∂μ)) (integral_sub hX2R (hXR.const_mul (a + b))))
      _ = _ := by rw [integral_const_mul, integral_const_mul, hZeroFirst, hZero, mul_zero,
          mul_zero, add_zero, sub_zero]
  rwa [hEq] at hPos

end

end SixVertexJams.Spectral

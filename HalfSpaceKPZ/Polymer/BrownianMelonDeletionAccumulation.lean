module

public import HalfSpaceKPZ.Polymer.BrownianMelonDeletionCompact
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Cumulative deletion estimates from interlacing and truncated moments -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Native terminal coordinates after deleting the first `j` Brownian
drivers from a melon whose largest original rank is `k`. -/
@[expose] def brownianMelonSuffixTerminalValue (k j : ℕ) (T : ℝ≥0) (r : ℕ)
    (w : ℕ → C(ℝ≥0,ℝ)) : ℝ :=
  lineEnsembleTropicalMelon (fun i ↦ brownianMelonDriverLines w (j+i)) 0 (k-j) 0 r (T:ℝ)

theorem measurable_brownianMelonSuffixTerminalValue (k j : ℕ) (T : ℝ≥0) (r : ℕ) :
    Measurable (brownianMelonSuffixTerminalValue k j T r) := by
  have m : Measurable (fun (w : ℕ → C(ℝ≥0,ℝ)) i ↦ brownianMelonDriverLines w (j+i)) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (j+i)).comp measurable_brownianMelonDriverLines
  exact (((continuous_eval_const (T:ℝ)).comp (continuous_apply r)).comp
    (continuous_lineEnsembleTropicalMelon 0 0 (k-j))).measurable.comp m

private theorem measurable_compactVisible (d : ℕ) (T : ℝ≥0) :
    Measurable (brownianMelonDriverCompactVisible d T) := by
  have h : brownianMelonDriverCompactVisible d T =
      tropicalBrownianCompactVisible d T ∘ fun (w : ℕ → C(ℝ≥0,ℝ)) ↦
        brownianRankedDriver (fun i ↦ w i.val) :=
    funext (brownianMelonDriverCompactVisible_eq_rankedDriver d T)
  rw [h]
  exact (continuous_tropicalBrownianCompactVisible d T).measurable.comp
    (measurable_brownianRankedDriver.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.val))

/-- Deleting the first Brownian driver shrinks the diameter of the native
terminal row almost surely. -/
theorem ae_brownianMelonDriver_deletion_diameter_le (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ w ∂brownianMelonDriverLaw,
      brownianMelonSuffixTerminalValue (d+1) 1 T 0 w -
        brownianMelonSuffixTerminalValue (d+1) 1 T d w ≤
        brownianMelonDriverTerminalDiameter d T w := by
  let P := C(Fin (d+2) × Iic T,ℝ)
  let Q := Fin (d+1) → ℝ
  let V := brownianMelonDriverCompactVisible (d+1) T
  let G (w : ℕ → C(ℝ≥0,ℝ)) (i : Fin (d+1)) := brownianMelonSuffixTerminalValue (d+1) 1 T i.rev.val w
  let X : P → Fin (d+2) → ℝ := tropicalBrownianVisibleTerminalRow
  let E : Set (P × Q) := {z | z.2 (Fin.last d)-z.2 0 ≤ X z.1 (Fin.last (d+1))-X z.1 0}
  have mV : Measurable V := measurable_compactVisible (d+1) T
  have mG : Measurable G :=
    Measurable.of_eval fun i ↦ measurable_brownianMelonSuffixTerminalValue (d+1) 1 T i.rev.val
  have mX : Measurable X := measurable_tropicalBrownianVisibleTerminalRow (d+1) T
  have mE : MeasurableSet E := by
    apply measurableSet_le
    · exact ((measurable_pi_apply (Fin.last d)).comp measurable_snd).sub
        ((measurable_pi_apply (0 : Fin (d+1))).comp measurable_snd)
    · exact ((measurable_pi_apply (Fin.last (d+1))).comp (mX.comp measurable_fst)).sub
        ((measurable_pi_apply (0 : Fin (d+2))).comp (mX.comp measurable_fst))
  have hStrict : ∀ᵐ f ∂brownianMelonDriverLaw.map V, StrictMono (X f) := by
    have h := ae_strictMono_brownianDysonOrderedEntranceLaw (n := d+2) hT
    have he := map_brownianMelonDriverLaw_terminal_eq_dyson (d+1) hT
    change brownianMelonDriverLaw.map (X ∘ V) = _ at he
    rw [← Measure.map_map mX mV] at he
    rw [← he] at h
    exact (ae_map_iff mX.aemeasurable (measurableSet_tropicalStrictRows (d+2))).mp h
  have hLaw := map_brownianMelonDriverLaw_visible_suffixTerminal_eq_compProd d hT
  have hMap : (fun w ↦ (V w,G w)) = (fun w ↦
      (brownianMelonDriverCompactVisible (d+1) T w, fun j : Fin (d+1) ↦ lineEnsembleTropicalMelon
        (fun i ↦ brownianMelonDriverLines w (i+1)) 0 d 0 j.rev.val (T:ℝ))) := by
    funext w
    congr 1
    funext j
    simp only [G,brownianMelonSuffixTerminalValue,Nat.add_comm 1, Nat.add_sub_cancel]
  have hAE : ∀ᵐ z ∂brownianMelonDriverLaw.map (fun w ↦ (V w,G w)), z ∈ E := by
    rw [hMap,hLaw]
    apply Measure.ae_compProd_of_ae_ae mE
    filter_upwards [hStrict] with f hf
    rw [Kernel.comap_apply]
    filter_upwards [ae_gelfandTsetlinRowKernel_mem_interlacing hf] with y hy
    have hTop := (hy (Fin.last d) (mem_univ _)).2
    have hBottom := (hy 0 (mem_univ _)).1
    change y (Fin.last d)-y 0 ≤ X f (Fin.last (d+1))-X f 0
    rw [Fin.succ_last] at hTop
    have hZero : (0 : Fin (d+1)).castSucc = 0 := rfl
    rw [hZero] at hBottom
    linarith only [hTop,hBottom]
  filter_upwards [(ae_map_iff (mV.prodMk mG).aemeasurable mE).mp hAE] with w hw
  change G w (Fin.last d)-G w 0 ≤ brownianMelonDriverTerminalDiameter d T w at hw
  simpa only [G,Fin.rev_last,Fin.val_zero,Fin.rev_zero,Fin.val_last] using hw

private theorem suffixTerminal_diameter_eq (n j : ℕ) (hj : j ≤ n) (T : ℝ≥0)
    (w : ℕ → C(ℝ≥0,ℝ)) :
    brownianMelonSuffixTerminalValue (n+1) j T 0 w -
      brownianMelonSuffixTerminalValue (n+1) j T ((n+1)-j) w =
        brownianMelonDriverTerminalDiameter (n-j) T (fun i ↦ w (j+i)) := by
  have h : (n+1)-j = (n-j)+1 := by omega
  simp only [brownianMelonSuffixTerminalValue,brownianMelonDriverTerminalDiameter,
    tropicalBrownianVisibleTerminalRow,brownianMelonDriverCompactVisible,ContinuousMap.coe_mk,
    Fin.rev_last,Fin.val_zero,Fin.rev_zero,Fin.val_last,h]
  rfl

private theorem suffixTerminal_gap_eq (n j r : ℕ) (hj : j ≤ n) (hr : r ≤ n-j)
    (T : ℝ≥0) (w : ℕ → C(ℝ≥0,ℝ)) :
    brownianMelonSuffixTerminalValue (n+1) j T r w -
      brownianMelonSuffixTerminalValue (n+1) (j+1) T r w =
        brownianMelonDriverDeletionGap (n-j) T (brownianMelonDeletionRank (n-j) r)
          (fun i ↦ w (j+i)) := by
  let i := brownianMelonDeletionRank (n-j) r
  have h₀ : n+1-j = n-j+1 := by omega
  have h₁ : n+1-(j+1) = n-j := by omega
  have hI : i.rev.val = r := by simp [i,brownianMelonDeletionRank,min_eq_right hr]
  change _ = brownianMelonDriverDeletionGap (n-j) T i (fun i ↦ w (j+i))
  simp only [brownianMelonSuffixTerminalValue,brownianMelonDriverDeletionGap,
    tropicalBrownianVisibleTerminalRow,brownianMelonDriverCompactVisible,ContinuousMap.coe_mk,
    Fin.rev_succ,Fin.val_castSucc,hI,h₀,h₁,Nat.add_assoc,Nat.add_comm 1]
  rfl

private theorem measurePreserving_brownianMelonDriver_shift (j : ℕ) :
    MeasurePreserving (fun (w : ℕ → C(ℝ≥0,ℝ)) i ↦ w (j+i))
      brownianMelonDriverLaw brownianMelonDriverLaw :=
  ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (j+i), map_brownianMelonDriverLaw_shiftRank j⟩

/-- On the original row's diameter cap, the first moment of the total
height lost by deleting `q` drivers is at most a constant times `q`.
The successive deletions need no independence. -/
theorem lintegral_brownianMelonSuffixTerminalValue_sub_le
    (n q r : ℕ) (hq : 2*(q+r)+2 ≤ n) {T : ℝ≥0} (hT : 0 < T) {L : ℝ} (hL : 0 < L) :
    (∫⁻ w in {w | brownianMelonDriverTerminalDiameter n T w ≤ L*((n:ℝ)+2)},
      ENNReal.ofReal |brownianMelonSuffixTerminalValue (n+1) 0 T r w-
        brownianMelonSuffixTerminalValue (n+1) q T r w| ∂brownianMelonDriverLaw) ≤
      (q:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)^r*(4*L)) := by
  let Ω := ℕ → C(ℝ≥0,ℝ)
  let μ := brownianMelonDriverLaw
  let N : ℝ := (n:ℝ)+2
  let F (j : ℕ) (w : Ω) := brownianMelonSuffixTerminalValue (n+1) j T r w
  let G (j : ℕ) (w : Ω) := F j w-F (j+1) w
  let D (j : ℕ) (w : Ω) := brownianMelonSuffixTerminalValue (n+1) j T 0 w-
    brownianMelonSuffixTerminalValue (n+1) j T (n+1-j) w
  let A := {w | D 0 w ≤ L*N}
  let ν := μ.restrict A
  have hA : A = {w | brownianMelonDriverTerminalDiameter n T w ≤ L*N} := by
    ext w
    have he : D 0 w = brownianMelonDriverTerminalDiameter n T w := by
      simpa only [D,Nat.sub_zero,Nat.zero_add] using suffixTerminal_diameter_eq n 0 (Nat.zero_le _) T w
    exact iff_of_eq (congrArg (· ≤ L*N) he)
  have mF (j : ℕ) : Measurable (F j) := measurable_brownianMelonSuffixTerminalValue ..
  have mG (j : ℕ) : Measurable (G j) := (mF j).sub (mF (j+1))
  have hShift (j : ℕ) := measurePreserving_brownianMelonDriver_shift j
  have hDstep (j : ℕ) (hj : j < q) : ∀ᵐ w ∂μ, D (j+1) w ≤ D j w := by
    have he : n+1-(j+1) = n-j := by omega
    have h := (hShift j).quasiMeasurePreserving.tendsto_ae.eventually
      (ae_brownianMelonDriver_deletion_diameter_le (n-j) hT)
    filter_upwards [h] with w hw
    have hR : D j w = brownianMelonDriverTerminalDiameter (n-j) T (fun i ↦ w (j+i)) :=
      suffixTerminal_diameter_eq n j (by omega) T w
    rw [hR]
    change brownianMelonSuffixTerminalValue ((n-j)+1) 1 T 0 (fun i ↦ w (j+i)) -
      brownianMelonSuffixTerminalValue ((n-j)+1) 1 T (n-j) (fun i ↦ w (j+i)) ≤ _ at hw
    have hW : (fun i ↦ brownianMelonDriverLines (fun i ↦ w (j+i)) (1+i)) =
        (fun i ↦ brownianMelonDriverLines w (j+(1+i))) := rfl
    simp only [brownianMelonSuffixTerminalValue,Nat.add_sub_cancel] at hw
    rw [hW] at hw
    simpa only [D,brownianMelonSuffixTerminalValue,he,Nat.add_assoc] using hw
  have hDmono (j : ℕ) (hj : j ≤ q) : ∀ᵐ w ∂μ, D j w ≤ D 0 w := by
    induction j with
    | zero => exact ae_of_all _ fun _ ↦ le_rfl
    | succ j ih =>
      filter_upwards [hDstep j (by omega),ih (by omega)] with w h₁ h₂ using h₁.trans h₂
  have hGnonneg (j : ℕ) (hj : j < q) : ∀ᵐ w ∂μ, 0 ≤ G j w := by
    have h := (hShift j).quasiMeasurePreserving.tendsto_ae.eventually
      (ae_brownianMelonDriver_deletionGap_nonneg (n-j) hT (brownianMelonDeletionRank (n-j) r))
    filter_upwards [h] with w hw
    change 0 ≤ brownianMelonDriverDeletionGap (n-j) T (brownianMelonDeletionRank (n-j) r)
      (fun i ↦ w (j+i)) at hw
    rw [← suffixTerminal_gap_eq n j r (by omega) (by omega)] at hw
    exact hw
  have hTail (j : ℕ) (hj : j < q) (a : ℝ) (ha : 0 ≤ a) :
      ν {w | a < G j w} ≤ ENNReal.ofReal ((2:ℝ)^r * exp (-(a/(4*L)))) := by
    let k := n-j
    let i := brownianMelonDeletionRank k r
    let B := {w | brownianMelonDriverTerminalDiameter k T w ≤ L*N ∧
      a < brownianMelonDriverDeletionGap k T i w}
    have hmB : MeasurableSet B := by
      have hB : B = {w | brownianMelonSuffixTerminalValue (k+1) 0 T 0 w-
          brownianMelonSuffixTerminalValue (k+1) 0 T (k+1) w ≤ L*N ∧
          a < brownianMelonSuffixTerminalValue (k+1) 0 T r w-
            brownianMelonSuffixTerminalValue (k+1) 1 T r w} := by
        ext w
        have hk := suffixTerminal_gap_eq k 0 r (Nat.zero_le _) (by dsimp [k]; omega) T w
        simp only [Nat.sub_zero,Nat.zero_add] at hk
        have he := suffixTerminal_diameter_eq k 0 (Nat.zero_le _) T w
        simp only [Nat.sub_zero,Nat.zero_add] at he
        change (brownianMelonDriverTerminalDiameter k T w ≤ L*N ∧
          a < brownianMelonDriverDeletionGap k T i w) ↔ _
        rw [← hk,← he]
        rfl
      rw [hB]
      exact (measurableSet_le ((measurable_brownianMelonSuffixTerminalValue ..).sub
          (measurable_brownianMelonSuffixTerminalValue ..)) measurable_const).inter
        (measurableSet_lt measurable_const ((measurable_brownianMelonSuffixTerminalValue ..).sub
          (measurable_brownianMelonSuffixTerminalValue ..)))
    have hFirst : ν {w | a < G j w} ≤ μ B := by
      rw [show ν {w | a < G j w} = μ ({w | a < G j w} ∩ A) from
        Measure.restrict_apply (measurableSet_lt measurable_const (mG j))]
      rw [← (hShift j).measure_preimage hmB.nullMeasurableSet]
      apply measure_mono_ae
      filter_upwards [hDmono j (by omega)] with w hw hb
      have hR : D j w = brownianMelonDriverTerminalDiameter k T (fun i ↦ w (j+i)) :=
        suffixTerminal_diameter_eq n j (by omega) T w
      have hGap : G j w = brownianMelonDriverDeletionGap k T i (fun i ↦ w (j+i)) :=
        suffixTerminal_gap_eq n j r (by omega) (by omega) T w
      exact ⟨hR ▸ hw.trans hb.2,hGap ▸ hb.1⟩
    have hi : i.val = k-r := by
      change k+1-(min k r+1) = _
      rw [min_eq_right (by dsimp [k]; omega : r ≤ k)]
      omega
    have hr : k-i.val = r := by dsimp [k] at hi ⊢; omega
    have hl : N/2 ≤ (i.val:ℝ) := by
      have h : n+2 ≤ i.val*2 := by dsimp [k] at hi; omega
      exact (div_le_iff₀ (by norm_num)).mpr (by dsimp [N]; exact_mod_cast h)
    refine hFirst.trans ((measure_brownianMelonDriver_deletionGap_le k hT i ha).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [hr]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have hn : 0 < N := by dsimp [N]; positivity
    have he : a/(4*L) ≤ (i.val:ℝ)*a/(2*(L*N)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        a/(4*L)*(2*(L*N)) = (N/2)*a := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hl ha
    exact neg_le_neg he
  let c : ℝ := -(4*L)⁻¹
  have hc : c < 0 := neg_lt_zero.mpr (inv_pos.mpr (by positivity))
  have hI (j : ℕ) (hj : j < q) : (∫⁻ w, ENNReal.ofReal (G j w) ∂ν) ≤
      ENNReal.ofReal ((2:ℝ)^r*(4*L)) := by
    rw [lintegral_eq_lintegral_meas_lt ν
      (ae_restrict_of_ae (hGnonneg j hj)) (mG j).aemeasurable]
    calc
      _ ≤ ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal ((2:ℝ)^r*exp (c*a)) := by
        apply lintegral_mono_ae
        apply (ae_restrict_iff' measurableSet_Ioi).mpr
        refine ae_of_all _ fun a ha ↦ (hTail j hj a ha.le).trans_eq ?_
        rw [show c*a = -(a/(4*L)) by unfold c; rw [div_eq_mul_inv]; ring]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hc 0).const_mul _)
          (ae_of_all _ fun _ ↦ by positivity),integral_const_mul,integral_exp_mul_Ioi hc]
        unfold c
        simp
  have hNonneg : ∀ᵐ w ∂ν, ∀ j ∈ Finset.range q, 0 ≤ G j w := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j < q
    · exact (ae_restrict_of_ae (hGnonneg j hj)).mono fun _ hw _ ↦ hw
    · exact ae_of_all _ fun _ hm ↦ False.elim (hj (Finset.mem_range.mp hm))
  have hTelescope (w : Ω) (p : ℕ) : F 0 w-F p w = ∑ j ∈ Finset.range p, G j w := by
    induction p with
    | zero => simp
    | succ p ih => rw [Finset.sum_range_succ,← ih]; simp only [G]; ring
  have hRead : (∫⁻ w, ENNReal.ofReal |F 0 w-F q w| ∂ν) =
      ∑ j ∈ Finset.range q, ∫⁻ w, ENNReal.ofReal (G j w) ∂ν := by
    rw [← lintegral_finsetSum]
    · apply lintegral_congr_ae
      filter_upwards [hNonneg] with w hw
      rw [hTelescope,abs_of_nonneg (Finset.sum_nonneg hw),ENNReal.ofReal_sum_of_nonneg hw]
    · exact fun j _ ↦ (mG j).ennreal_ofReal
  change (∫⁻ w in {w | brownianMelonDriverTerminalDiameter n T w ≤ L*N},
    ENNReal.ofReal |F 0 w-F q w| ∂μ) ≤ _
  rw [← hA]
  change (∫⁻ w, ENNReal.ofReal |F 0 w-F q w| ∂ν) ≤ _
  rw [hRead]
  calc
    _ ≤ ∑ j ∈ Finset.range q, ENNReal.ofReal ((2:ℝ)^r*(4*L)) :=
      Finset.sum_le_sum fun j hj ↦ hI j (Finset.mem_range.mp hj)
    _ = _ := by simp [nsmul_eq_mul]

end HalfSpaceKPZ.Polymer

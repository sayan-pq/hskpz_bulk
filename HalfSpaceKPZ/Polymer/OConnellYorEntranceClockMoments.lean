module

public import HalfSpaceKPZ.Polymer.OConnellYorAnnealedEntrance

/-! # Annealed O'Connell–Yor entrance clock moments and band probabilities -/

noncomputable section

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem integrableOn_oyLineEntranceClockDensity (k l : ℕ) (s t : ℝ) :
    IntegrableOn (oyLineEntranceClockDensity k l s t) (Ioo s t) := by
  have h : Continuous (oyLineEntranceClockDensity k l s t) := by
    unfold oyLineEntranceClockDensity
    fun_prop
  exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- The reference entrance clock density has total probability one. -/
theorem integral_oyLineEntranceClockDensity (k l : ℕ) {s t : ℝ} (hst : s < t) :
    (∫ u in Ioo s t, oyLineEntranceClockDensity k l s t u) = 1 := by
  let f : ℕ → C(ℝ,ℝ) := fun _ ↦ 0
  have hCut := oyPartition_lineCut 0 f 0 k l s t
  rw [oyPartition_zero_temperature f 0 _ hst.le] at hCut
  unfold oyLineEntranceClockDensity
  rw [integral_div,← div_self (show (t-s)^(k+1+l)/((k+1+l).factorial:ℝ) ≠ 0 by
    positivity [sub_pos.mpr hst])]
  congr 1
  rw [hCut]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [oyPartition_zero_temperature f _ l hu.1.le,oyPartition_zero_temperature f _ k hu.2.le]

/-- All nonnegative integer moments of the affine reference entrance clock. -/
theorem integral_oyLineEntranceClockDensity_moment (k l j : ℕ) {s t : ℝ} (hst : s < t) :
    (∫ u in Ioo s t, ((u-s)/(t-s))^j * oyLineEntranceClockDensity k l s t u) =
      (((l+j).factorial:ℝ)/(l.factorial:ℝ)) *
      (((k+1+l).factorial:ℝ)/((k+1+l+j).factorial:ℝ)) := by
  let C := (((l+j).factorial:ℝ)/(l.factorial:ℝ)) *
    (((k+1+l).factorial:ℝ)/((k+1+l+j).factorial:ℝ))
  calc
    _ = ∫ u in Ioo s t, C * oyLineEntranceClockDensity k (l+j) s t u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      unfold C oyLineEntranceClockDensity
      rw [show k+1+(l+j)=k+1+l+j by omega,div_pow,pow_add (u-s),pow_add (t-s)]
      have hd : t-s ≠ 0 := (sub_pos.mpr hst).ne'
      have hk : (k.factorial:ℝ) ≠ 0 := by positivity
      have hl : (l.factorial:ℝ) ≠ 0 := by positivity
      have hlj : ((l+j).factorial:ℝ) ≠ 0 := by positivity
      have hkl : ((k+1+l).factorial:ℝ) ≠ 0 := by positivity
      have hklj : ((k+1+l+j).factorial:ℝ) ≠ 0 := by positivity
      field_simp [hd,hk,hl,hlj,hkl,hklj]
      ring
    _ = C := by rw [integral_const_mul,integral_oyLineEntranceClockDensity k (l+j) hst,mul_one]

private theorem integral_oyLineEntranceClockDensity_first (k l : ℕ) {s t : ℝ} (hst : s < t) :
    (∫ u in Ioo s t, ((u-s)/(t-s)) * oyLineEntranceClockDensity k l s t u) =
      ((l:ℝ)+1)/((k:ℝ)+(l:ℝ)+2) := by
  have h := integral_oyLineEntranceClockDensity_moment k l 1 hst
  simp only [pow_one] at h
  rw [h,Nat.factorial_succ l,Nat.factorial_succ (k+1+l)]
  push_cast
  have hl : (l.factorial:ℝ) ≠ 0 := by positivity
  have hkl : ((k+1+l).factorial:ℝ) ≠ 0 := by positivity
  field_simp [hl,hkl]
  ring

private theorem integral_oyLineEntranceClockDensity_second (k l : ℕ) {s t : ℝ} (hst : s < t) :
    (∫ u in Ioo s t, ((u-s)/(t-s))^2 * oyLineEntranceClockDensity k l s t u) =
      (((l:ℝ)+1)*((l:ℝ)+2))/(((k:ℝ)+(l:ℝ)+2)*((k:ℝ)+(l:ℝ)+3)) := by
  rw [integral_oyLineEntranceClockDensity_moment k l 2 hst,
    show l+2=l+1+1 by omega,show k+1+l+2=k+1+l+1+1 by omega,
    Nat.factorial_succ (l+1),Nat.factorial_succ l,
    Nat.factorial_succ (k+1+l+1),Nat.factorial_succ (k+1+l)]
  push_cast
  have hl : (l.factorial:ℝ) ≠ 0 := by positivity
  have hkl : ((k+1+l).factorial:ℝ) ≠ 0 := by positivity
  field_simp [hl,hkl]
  ring

/-- The reference entrance clock variance in affine time coordinates. -/
theorem integral_oyLineEntranceClockDensity_variance (k l : ℕ) {s t : ℝ} (hst : s < t) :
    (∫ u in Ioo s t, (((u-s)/(t-s))-((l:ℝ)+1)/((k:ℝ)+(l:ℝ)+2))^2 *
        oyLineEntranceClockDensity k l s t u) =
      (((l:ℝ)+1)*((k:ℝ)+1))/(((k:ℝ)+(l:ℝ)+2)^2*((k:ℝ)+(l:ℝ)+3)) := by
  let μ := ((l:ℝ)+1)/((k:ℝ)+(l:ℝ)+2)
  let a (u : ℝ) := (u-s)/(t-s)
  let w := oyLineEntranceClockDensity k l s t
  let ν : Measure ℝ := volume.restrict (Ioo s t)
  have hw : Continuous w := by unfold w oyLineEntranceClockDensity; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have hI (p : ℕ) : Integrable (fun u ↦ a u ^ p * w u) ν :=
    (((ha.pow p).mul hw).continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := t))).mono_set
      Ioo_subset_Icc_self
  have h0 : Integrable w ν := integrableOn_oyLineEntranceClockDensity k l s t
  have h1 : Integrable (fun u ↦ a u * w u) ν := by simpa only [pow_one] using hI 1
  change (∫ u,(a u-μ)^2*w u ∂ν) = _
  calc
    _ = ∫ u,(a u^2*w u - (2*μ)*(a u*w u)) + μ^2*w u ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun u ↦ by ring
    _ = (∫ u,a u^2*w u ∂ν) - 2*μ*(∫ u,a u*w u ∂ν) + μ^2*(∫ u,w u ∂ν) := by
      have hSub : Integrable (fun u ↦ a u^2*w u - 2*μ*(a u*w u)) ν :=
        (hI 2).sub (h1.const_mul (2*μ))
      rw [integral_add hSub (h0.const_mul (μ^2)),
        integral_sub (hI 2) (h1.const_mul _),integral_const_mul,integral_const_mul]
    _ = _ := by
      rw [integral_oyLineEntranceClockDensity_second k l hst,
        integral_oyLineEntranceClockDensity_first k l hst,integral_oyLineEntranceClockDensity k l hst]
      unfold μ
      have h₂ : (k:ℝ)+(l:ℝ)+2 ≠ 0 := by positivity
      have h₃ : (k:ℝ)+(l:ℝ)+3 ≠ 0 := by positivity
      field_simp [h₂,h₃]
      ring

/-- The reference clock probability outside a band about its exact mean. -/
theorem integral_oyLineEntranceClockDensity_outsideBand_le (k l : ℕ) {s t ε : ℝ}
    (hst : s < t) (hε : 0 < ε) :
    (∫ u in Ioo s t ∩ {u | ε ≤ |(u-s)/(t-s)-((l:ℝ)+1)/((k:ℝ)+(l:ℝ)+2)|},
      oyLineEntranceClockDensity k l s t u) ≤
      (((l:ℝ)+1)*((k:ℝ)+1))/(((k:ℝ)+(l:ℝ)+2)^2*((k:ℝ)+(l:ℝ)+3)) / ε^2 := by
  let μ := ((l:ℝ)+1)/((k:ℝ)+(l:ℝ)+2)
  let a (u : ℝ) := (u-s)/(t-s) - μ
  let w := oyLineEntranceClockDensity k l s t
  let E := Ioo s t ∩ {u | ε ≤ |a u|}
  have ha : Continuous a := by unfold a; fun_prop
  have hw : Continuous w := by unfold w oyLineEntranceClockDensity; fun_prop
  have mE : MeasurableSet E :=
    measurableSet_Ioo.inter (measurableSet_le measurable_const ha.abs.measurable)
  have hI : IntegrableOn (fun u ↦ a u^2*w u) (Ioo s t) :=
    (((ha.pow 2).mul hw).continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := t))).mono_set
      Ioo_subset_Icc_self
  have hNonneg (u : ℝ) (hu : u ∈ Ioo s t) : 0 ≤ w u := by
    unfold w oyLineEntranceClockDensity
    positivity [sub_pos.mpr hu.1,sub_pos.mpr hu.2,sub_pos.mpr hst]
  have hMono : (∫ u in E, ε^2*w u) ≤ ∫ u in E, a u^2*w u := by
    refine setIntegral_mono_on (((integrableOn_oyLineEntranceClockDensity k l s t).mono_set
      inter_subset_left).const_mul _) (hI.mono_set inter_subset_left) mE ?_
    intro u hu
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_pos hε]; exact hu.2)) (hNonneg u hu.1)
  have hBound : (∫ u in E, a u^2*w u) ≤ ∫ u in Ioo s t, a u^2*w u :=
    setIntegral_mono_set hI
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ mul_nonneg (sq_nonneg _) (hNonneg u hu))
      (ae_of_all _ inter_subset_left)
  have h := hMono.trans hBound
  rw [integral_const_mul,integral_oyLineEntranceClockDensity_variance k l hst,mul_comm] at h
  exact (le_div_iff₀ (pow_pos hε 2)).mpr h

/-- The exact annealed clock variance gives a quenched entrance retention
bound for bands about the reference clock mean. -/
theorem measure_oyLineEntranceMass_band_le (β : ℝ) (base k l : ℕ) {s t ε δ ρ : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) :
    whiteNoiseLaw {ω | oyLineEntranceMass β (oyBrownianLines (oyWhiteNoiseSample ω)) base k l s t
        {u | |(u-s)/(t-s)-((l:ℝ)+1)/((k:ℝ)+(l:ℝ)+2)| < ε} ≤ 1-δ} ≤
      inversePowerMoment whiteNoiseLaw 1 (oyWickPartitionL2 β base (k+1+l) s t) * ENNReal.ofReal ρ +
      ENNReal.ofReal ((((l:ℝ)+1)*((k:ℝ)+1))/(((k:ℝ)+(l:ℝ)+2)^2*((k:ℝ)+(l:ℝ)+3)) / ε^2) /
        ENNReal.ofReal (δ*ρ) := by
  let a (u : ℝ) := (u-s)/(t-s)-((l:ℝ)+1)/((k:ℝ)+(l:ℝ)+2)
  let U := {u | |a u| < ε}
  have ha : Continuous a := by unfold a; fun_prop
  have hU : MeasurableSet U := measurableSet_lt ha.abs.measurable measurable_const
  have hC : Uᶜ = {u | ε ≤ |a u|} := by
    ext u
    change (¬ |a u| < ε) ↔ ε ≤ |a u|
    exact not_lt
  refine (measure_oyLineEntranceMass_le_one_sub_le β base k l hs hst U hU hδ hρ).trans ?_
  rw [hC]
  exact add_le_add le_rfl (ENNReal.div_le_div_right
    (ENNReal.ofReal_le_ofReal (integral_oyLineEntranceClockDensity_outsideBand_le k l hst hε)) _)

end HalfSpaceKPZ.Polymer

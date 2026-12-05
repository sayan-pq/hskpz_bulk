module

public import HalfSpaceKPZ.Polymer.OConnellYorLineCut
public import HalfSpaceKPZ.Polymer.OConnellYorEndpointOrder

/-! # Finite-temperature endpoint brackets from rank entrance mass -/

noncomputable section

public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The normalized O’Connell–Yor mass for entering the lower block at
times in the specified measurable set inside the path interval. -/
@[expose] def oyLineEntranceMass (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (s t : ℝ)
    (U : Set ℝ) : ℝ :=
  (∫ u in Ioo s t ∩ U, oyPartition β f (base+k+1) l s u * oyPartition β f base k u t) /
    oyPartition β f base (k+1+l) s t

/-- The complementary entrance time sets partition the full path mass. -/
theorem oyLineEntranceMass_add_compl (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t : ℝ} (hst : s < t) (U : Set ℝ) (hU : MeasurableSet U) :
    oyLineEntranceMass β f base k l s t U + oyLineEntranceMass β f base k l s t Uᶜ = 1 := by
  let W (u : ℝ) := oyPartition β f (base+k+1) l s u * oyPartition β f base k u t
  have hW : Continuous W :=
    ((continuous_oyPartition (base+k+1) l).comp (f := fun u : ℝ ↦ (β,f,(s,u))) (by fun_prop)).mul
      ((continuous_oyPartition base k).comp (f := fun u : ℝ ↦ (β,f,(u,t))) (by fun_prop))
  have hI : IntegrableOn W (Ioo s t) :=
    (hW.continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := t))).mono_set Ioo_subset_Icc_self
  have hD : Disjoint (Ioo s t ∩ U) (Ioo s t ∩ Uᶜ) := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ ↦ h₂.2 h₁.2
  unfold oyLineEntranceMass
  change (∫ u in Ioo s t ∩ U,W u)/_ + (∫ u in Ioo s t ∩ Uᶜ,W u)/_ = 1
  rw [← add_div,← setIntegral_union hD (measurableSet_Ioo.inter hU.compl)
    (hI.mono_set inter_subset_left) (hI.mono_set inter_subset_left),
    ← inter_union_distrib_left,union_compl_self,inter_univ,← oyPartition_lineCut]
  exact div_self (oyPartition_pos β f base _ hst).ne'

/-- Enlarging the set of admissible entrance times increases its path mass. -/
theorem oyLineEntranceMass_mono (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    (s t : ℝ) {U V : Set ℝ} (hUV : U ⊆ V) :
    oyLineEntranceMass β f base k l s t U ≤ oyLineEntranceMass β f base k l s t V := by
  let W (u : ℝ) := oyPartition β f (base+k+1) l s u * oyPartition β f base k u t
  have hW : Continuous W :=
    ((continuous_oyPartition (base+k+1) l).comp (f := fun u : ℝ ↦ (β,f,(s,u))) (by fun_prop)).mul
      ((continuous_oyPartition base k).comp (f := fun u : ℝ ↦ (β,f,(u,t))) (by fun_prop))
  have hI : IntegrableOn W (Ioo s t ∩ V) :=
    (hW.continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := t))).mono_set
      (inter_subset_left.trans Ioo_subset_Icc_self)
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_set hI (ae_of_all _ fun _ ↦ mul_nonneg (oyPartition_nonneg ..) (oyPartition_nonneg ..))
      (ae_of_all _ fun _ hu ↦ ⟨hu.1,hUV hu.2⟩)) (oyPartition_nonneg ..)

/-- With the same input lines and start, endpoint partition ratios are
bracketed by fixed-line ratios with explicit corrections by entrance mass. -/
theorem oyPartition_lineEntrance_ratio_bounds (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s r₁ r₂ y z : ℝ} (hs : s < r₁) (hr : r₁ ≤ r₂) (hy : r₂ < y) (hz : y ≤ z) :
    let C := oyPartition β f base (k+1+l) s z / oyPartition β f base (k+1+l) s y
    (oyPartition β f base k r₁ z / oyPartition β f base k r₁ y) *
        oyLineEntranceMass β f base k l s y (Ici r₁) ≤ C ∧
      C * oyLineEntranceMass β f base k l s z (Iic r₂) ≤
        oyPartition β f base k r₂ z / oyPartition β f base k r₂ y := by
  intro C
  let A (u : ℝ) := oyPartition β f (base+k+1) l s u
  let B (u v : ℝ) := oyPartition β f base k u v
  let W (v u : ℝ) := A u*B u v
  let G := oyPartition β f base (k+1+l) s
  let Q (r : ℝ) := B r z/B r y
  have hY : 0 < G y := oyPartition_pos β f base _ (hs.trans_le hr |>.trans hy)
  have hZ : 0 < G z := oyPartition_pos β f base _ ((hs.trans_le hr |>.trans hy).trans_le hz)
  have hG (v : ℝ) : G v = ∫ u in Ioo s v, W v u := oyPartition_lineCut β f base k l s v
  have hA (u : ℝ) : 0 ≤ A u := oyPartition_nonneg β f _ _ s u
  have hW (v u : ℝ) : 0 ≤ W v u := mul_nonneg (hA u) (oyPartition_nonneg β f base k u v)
  have cW (v : ℝ) : Continuous (W v) :=
    ((continuous_oyPartition (base+k+1) l).comp (f := fun u : ℝ ↦ (β,f,(s,u))) (by fun_prop)).mul
      ((continuous_oyPartition base k).comp (f := fun u : ℝ ↦ (β,f,(u,v))) (by fun_prop))
  have hI (v : ℝ) : IntegrableOn (W v) (Ioo s z) :=
    ((cW v).continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := z))).mono_set Ioo_subset_Icc_self
  have hC {p q : ℝ} (hpq : p ≤ q) (hq : q < y) : Q p ≤ Q q := by
    exact (div_le_div_iff₀ (oyPartition_pos β f base k (hpq.trans_lt hq))
      (oyPartition_pos β f base k hq)).mpr (by
        rw [mul_comm (B q z)]
        exact oyPartition_endpoint_det_nonneg β f base k hpq hq.le hz)
  let L := Ioo s y ∩ Ici r₁
  let U := Ioo s z ∩ Iic r₂
  have hSubY : Ioo s y ⊆ Ioo s z := fun u h ↦ ⟨h.1,h.2.trans_le hz⟩
  have hL : L ⊆ Ioo s z := inter_subset_left.trans hSubY
  have hU : U ⊆ Ioo s y := fun u h ↦ ⟨h.1.1,h.2.trans_lt hy⟩
  have hLower : Q r₁*(∫ u in L, W y u) ≤ G z := by
    rw [hG,← integral_const_mul]
    refine (setIntegral_mono_on ((hI y).mono_set hL |>.const_mul _)
      ((hI z).mono_set hL) (measurableSet_Ioo.inter measurableSet_Ici) ?_).trans
      (setIntegral_mono_set (hI z) (ae_of_all _ (hW z)) (ae_of_all _ hL))
    intro u hu
    have hPos := oyPartition_pos β f base k hu.1.2
    have h := (le_div_iff₀ hPos).mp (hC hu.2 hu.1.2)
    simpa only [W,mul_left_comm] using mul_le_mul_of_nonneg_left h (hA u)
  have hUpper : (∫ u in U, W z u) ≤ Q r₂*G y := by
    rw [hG,← integral_const_mul]
    have hIy := (hI y).mono_set hSubY
    have hQ : 0 ≤ Q r₂ := div_nonneg (oyPartition_nonneg β f base k _ _)
      (oyPartition_nonneg β f base k _ _)
    refine (setIntegral_mono_on ((hI z).mono_set inter_subset_left)
      ((hIy.mono_set hU).const_mul _) (measurableSet_Ioo.inter measurableSet_Iic) ?_).trans
      (setIntegral_mono_set (hIy.const_mul _) (ae_of_all _ fun u ↦ mul_nonneg hQ (hW y u)) (ae_of_all _ hU))
    intro u hu
    have hPos := oyPartition_pos β f base k (hu.2.trans_lt hy)
    have h := (div_le_iff₀ hPos).mp (hC hu.2 hy)
    simpa only [W,mul_left_comm] using mul_le_mul_of_nonneg_left h (hA u)
  constructor
  · change Q r₁*((∫ u in L,W y u)/G y) ≤ G z/G y
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hY).mpr hLower
  · change (G z/G y)*((∫ u in U,W z u)/G z) ≤ Q r₂
    have he (v : ℝ) : (G z/G y)*(v/G z) = v/G y := by field_simp
    rw [he]
    exact (div_le_iff₀ hY).mpr hUpper

/-- If the two selected entrance sets retain mass at least `q`, the
fixed-line free-energy brackets have error exactly `-log q / β`. -/
theorem oyPartition_lineEntrance_freeEnergy_bounds {β : ℝ} (hβ : 0 < β)
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s r₁ r₂ y z q : ℝ}
    (hs : s < r₁) (hr : r₁ ≤ r₂) (hy : r₂ < y) (hz : y ≤ z) (hq : 0 < q)
    (hLeft : q ≤ oyLineEntranceMass β f base k l s y (Ici r₁))
    (hRight : q ≤ oyLineEntranceMass β f base k l s z (Iic r₂)) :
    let D := (log (oyPartition β f base (k+1+l) s z)-log (oyPartition β f base (k+1+l) s y))/β
    (log (oyPartition β f base k r₁ z)-log (oyPartition β f base k r₁ y))/β + log q/β ≤ D ∧
      D ≤ (log (oyPartition β f base k r₂ z)-log (oyPartition β f base k r₂ y))/β - log q/β := by
  let Z := oyPartition β f base k
  let G := oyPartition β f base (k+1+l) s
  let C := G z/G y
  let Q (r : ℝ) := Z r z/Z r y
  have hSY : s < y := (hs.trans_le hr).trans hy
  have hGY : 0 < G y := oyPartition_pos β f base _ hSY
  have hGZ : 0 < G z := oyPartition_pos β f base _ (hSY.trans_le hz)
  have hC : 0 < C := div_pos hGZ hGY
  have hZ {r : ℝ} (h : r < y) : 0 < Z r y ∧ 0 < Z r z :=
    ⟨oyPartition_pos β f base k h,oyPartition_pos β f base k (h.trans_le hz)⟩
  have h₁ := hZ (hr.trans_lt hy)
  have h₂ := hZ hy
  have hQ₁ : 0 < Q r₁ := div_pos h₁.2 h₁.1
  obtain ⟨hLow,hHigh⟩ := oyPartition_lineEntrance_ratio_bounds β f base k l hs hr hy hz
  have hLow' : Q r₁*q ≤ C := (mul_le_mul_of_nonneg_left hLeft hQ₁.le).trans hLow
  have hHigh' : C*q ≤ Q r₂ := (mul_le_mul_of_nonneg_left hRight hC.le).trans hHigh
  have hLo := log_le_log (mul_pos hQ₁ hq) hLow'
  have hHi := log_le_log (mul_pos hC hq) hHigh'
  rw [log_mul hQ₁.ne' hq.ne'] at hLo
  rw [log_mul hC.ne' hq.ne'] at hHi
  unfold C Q at hLo hHi
  rw [log_div h₁.2.ne' h₁.1.ne',log_div hGZ.ne' hGY.ne'] at hLo
  rw [log_div hGZ.ne' hGY.ne',log_div h₂.2.ne' h₂.1.ne'] at hHi
  have L := (div_le_div_iff_of_pos_right hβ).mpr hLo
  have U := (div_le_div_iff_of_pos_right hβ).mpr hHi
  rw [add_div] at L U
  exact ⟨L,le_sub_iff_add_le.mpr U⟩

end HalfSpaceKPZ.Polymer

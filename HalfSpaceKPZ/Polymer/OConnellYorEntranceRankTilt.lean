module

public import HalfSpaceKPZ.Polymer.OConnellYorEntranceBounds
public import HalfSpaceKPZ.Polymer.OConnellYorGeometricPitman
public import HalfSpaceKPZ.Polymer.LineEnsembleRankTilt

/-! # Exact positive-temperature Laplace tests for a ranked entrance clock -/

noncomputable section
public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- A common slope on all active lines shifts the partition by one
exponential endpoint factor. -/
theorem oyPartition_affineSlope (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (θ : ℝ)
    (base n : ℕ) {s t : ℝ} (hst : s < t) :
    oyPartition β (lineEnsembleAffineRescale f 0 1 1 θ (fun _ ↦ 0)) base n s t =
      exp (β*θ*(t-s))*oyPartition β f base n s t := by
  unfold oyPartition
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (isOpen_oyJumpSimplex _ _ _).measurableSet
  intro u hu
  have h := lineEnsemblePathWeight_affineRescale f 0 1 1 θ (fun _ ↦ 0) base n (oyPathTimes s t u)
  have hU := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  simp only [one_mul,zero_add,hU.2.1,hU.2.2] at h
  dsimp only
  rw [h,show β*(lineEnsemblePathWeight f base n (oyPathTimes s t u)+θ*(t-s)) =
    β*θ*(t-s)+β*lineEnsemblePathWeight f base n (oyPathTimes s t u) by ring,exp_add]

/-- A linear slope shift on the top block is exactly the Laplace tilt by
its occupied duration after the entrance clock. -/
theorem oyPartition_upperRankTilt_eq_integral (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (θ : ℝ)
    {s t : ℝ} :
    oyPartition β (lineEnsembleUpperRankTilt f (base+k) θ) base (k+1+l) s t =
      ∫ u in Ioo s t, exp (β*θ*(t-u))*
        (oyPartition β f (base+k+1) l s u*oyPartition β f base k u t) := by
  let g := lineEnsembleUpperRankTilt f (base+k) θ
  rw [oyPartition_lineCut]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hL : oyPartition β g (base+k+1) l s u = oyPartition β f (base+k+1) l s u := by
    apply oyPartition_eq_of_eqOn_exponents β β _ _ _ _ _ _
    intro i hi _ v
    have h : ¬ i ≤ base+k := by omega
    simp [g,lineEnsembleUpperRankTilt,h]
  have hT : oyPartition β g base k u t = exp (β*θ*(t-u))*oyPartition β f base k u t := by
    rw [←oyPartition_affineSlope β f θ base k hu.2]
    apply oyPartition_eq_of_eqOn_exponents β β _ _ _ _ _ _
    intro i _ hi v
    simp [g,lineEnsembleUpperRankTilt,hi]
  change oyPartition β g (base+k+1) l s u*oyPartition β g base k u t = _
  rw [hL,hT,mul_left_comm]

private theorem oyLineEntranceMass_le_tiltedRatio (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t : ℝ} (hst : s < t) (θ c : ℝ) {U : Set ℝ} (hU : MeasurableSet U)
    (hθ : ∀ u ∈ U, c ≤ β*θ*(t-u)) :
    oyLineEntranceMass β f base k l s t U ≤ exp (-c)*
      (oyPartition β (lineEnsembleUpperRankTilt f (base+k) θ) base (k+1+l) s t /
        oyPartition β f base (k+1+l) s t) := by
  let W (u : ℝ) := oyPartition β f (base+k+1) l s u*oyPartition β f base k u t
  let G (u : ℝ) := exp (β*θ*(t-u))*W u
  have hW : ∀ u,0 ≤ W u := fun _ ↦ mul_nonneg (oyPartition_nonneg ..) (oyPartition_nonneg ..)
  have hG : ∀ u,0 ≤ G u := fun u ↦ mul_nonneg (exp_pos _).le (hW u)
  have cW : Continuous W :=
    ((continuous_oyPartition (base+k+1) l).comp (f := fun u : ℝ ↦ (β,f,(s,u))) (by fun_prop)).mul
      ((continuous_oyPartition base k).comp (f := fun u : ℝ ↦ (β,f,(u,t))) (by fun_prop))
  have cG : Continuous G := (continuous_exp.comp (by fun_prop)).mul cW
  have hWInt : IntegrableOn W (Ioo s t) :=
    (cW.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hGInt : IntegrableOn G (Ioo s t) :=
    (cG.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hI := setIntegral_mono_on ((hWInt.mono_set inter_subset_left).const_mul (exp c))
    (hGInt.mono_set (inter_subset_left : Ioo s t ∩ U ⊆ Ioo s t)) (measurableSet_Ioo.inter hU)
    (fun u hu ↦ mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hθ u hu.2)) (hW u))
  have hJ := setIntegral_mono_set hGInt (ae_of_all _ hG)
    (ae_of_all _ (inter_subset_left : Ioo s t ∩ U ⊆ Ioo s t))
  have hK := hI.trans hJ
  rw [integral_const_mul] at hK
  have hExp : (∫ u in Ioo s t ∩ U,W u) ≤ (∫ u in Ioo s t,G u)/exp c :=
    (le_div_iff₀ (exp_pos c)).mpr (by rw [mul_comm]; exact hK)
  rw [div_eq_mul_inv,←exp_neg,mul_comm (∫ u in Ioo s t,G u)] at hExp
  rw [oyPartition_upperRankTilt_eq_integral]
  unfold oyLineEntranceMass
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right hExp (oyPartition_pos β f base _ hst).le

/-- Penalizing time on the top block bounds the mass entering after the cut. -/
theorem oyLineEntranceMass_Ici_le_penaltyRatio {β d : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s t : ℝ} (hst : s < t) (r : ℝ) :
    oyLineEntranceMass β f base k l s t (Ici r) ≤ exp (β*d*(t-r))*
      (oyPartition β (lineEnsembleUpperRankTilt f (base+k) (-d)) base (k+1+l) s t /
        oyPartition β f base (k+1+l) s t) := by
  have h := oyLineEntranceMass_le_tiltedRatio β f base k l hst (-d) (β*(-d)*(t-r)) measurableSet_Ici
    (fun u hu ↦ mul_le_mul_of_nonpos_left (sub_le_sub_left hu t) (mul_nonpos_of_nonneg_of_nonpos hβ (neg_nonpos.mpr hd)))
  rwa [show -(β*(-d)*(t-r)) = β*d*(t-r) by ring] at h

/-- Rewarding time on the top block bounds the mass entering before the cut. -/
theorem oyLineEntranceMass_Iic_le_rewardRatio {β d : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s t : ℝ} (hst : s < t) (r : ℝ) :
    oyLineEntranceMass β f base k l s t (Iic r) ≤ exp (-(β*d*(t-r)))*
      (oyPartition β (lineEnsembleUpperRankTilt f (base+k) d) base (k+1+l) s t /
        oyPartition β f base (k+1+l) s t) :=
  oyLineEntranceMass_le_tiltedRatio β f base k l hst d (β*d*(t-r)) measurableSet_Iic
    (fun _ hu ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left hu t) (mul_nonneg hβ hd))

/-- A sufficient bound for the late entrance tail, expressed as a lower
bound on the free-energy loss under a penalty. -/
theorem oyLineEntranceMass_Ici_le_exp_of_penaltyDrop {β d : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s t : ℝ} (hst : s < t) (r M : ℝ)
    (h : β*d*(t-r)+M ≤ log (oyPartition β f base (k+1+l) s t) -
      log (oyPartition β (lineEnsembleUpperRankTilt f (base+k) (-d)) base (k+1+l) s t)) :
    oyLineEntranceMass β f base k l s t (Ici r) ≤ exp (-M) := by
  let Z := oyPartition β f base (k+1+l) s t
  let V := oyPartition β (lineEnsembleUpperRankTilt f (base+k) (-d)) base (k+1+l) s t
  have hZ : 0 < Z := oyPartition_pos β f base _ hst
  have hV : 0 < V := oyPartition_pos β _ base _ hst
  have hTail := oyLineEntranceMass_Ici_le_penaltyRatio hβ hd f base k l hst r
  change _ ≤ exp (β*d*(t-r))*(V/Z) at hTail
  rw [← exp_log (div_pos hV hZ),log_div hV.ne' hZ.ne',← exp_add] at hTail
  change β*d*(t-r)+M ≤ log Z-log V at h
  exact hTail.trans (exp_le_exp.mpr (by linarith only [h]))

/-- A sufficient bound for the early entrance tail, expressed as an upper
bound on the free-energy gain under a reward. -/
theorem oyLineEntranceMass_Iic_le_exp_of_rewardGain {β d : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s t : ℝ} (hst : s < t) (r M : ℝ)
    (h : log (oyPartition β (lineEnsembleUpperRankTilt f (base+k) d) base (k+1+l) s t) -
      log (oyPartition β f base (k+1+l) s t) ≤ β*d*(t-r)-M) :
    oyLineEntranceMass β f base k l s t (Iic r) ≤ exp (-M) := by
  let Z := oyPartition β f base (k+1+l) s t
  let V := oyPartition β (lineEnsembleUpperRankTilt f (base+k) d) base (k+1+l) s t
  have hZ : 0 < Z := oyPartition_pos β f base _ hst
  have hV : 0 < V := oyPartition_pos β _ base _ hst
  have hTail := oyLineEntranceMass_Iic_le_rewardRatio hβ hd f base k l hst r
  change _ ≤ exp (-(β*d*(t-r)))*(V/Z) at hTail
  rw [← exp_log (div_pos hV hZ),log_div hV.ne' hZ.ne',← exp_add] at hTail
  change log V-log Z ≤ β*d*(t-r)-M at h
  exact hTail.trans (exp_le_exp.mpr (by linarith only [h]))

/-- Bad-sided tails control the precise favorable half-ray masses used by
fixed-pin endpoint brackets. -/
theorem oyLineEntranceMass_pair_lower_of_tailUpper (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s y z : ℝ} (hy : s < y) (hyz : y ≤ z) (r₁ r₂ q : ℝ)
    (hL : oyLineEntranceMass β f base k l s y (Iic r₁) ≤ 1-q)
    (hU : oyLineEntranceMass β f base k l s z (Ici r₂) ≤ 1-q) :
    q ≤ oyLineEntranceMass β f base k l s y (Ici r₁) ∧
      q ≤ oyLineEntranceMass β f base k l s z (Iic r₂) := by
  have h₁ := oyLineEntranceMass_add_compl β f base k l hy (Ici r₁) measurableSet_Ici
  have h₂ := oyLineEntranceMass_add_compl β f base k l (hy.trans_le hyz) (Iic r₂) measurableSet_Iic
  have h₁' := oyLineEntranceMass_mono β f base k l s y (show (Ici r₁)ᶜ ⊆ Iic r₁ from by
    simp only [compl_Ici]; exact Iio_subset_Iic_self)
  have h₂' := oyLineEntranceMass_mono β f base k l s z (show (Iic r₂)ᶜ ⊆ Ici r₂ from by
    simp only [compl_Iic]; exact Ioi_subset_Ici_self)
  exact ⟨by linarith only [hL,h₁,h₁'],by linarith only [hU,h₂,h₂']⟩

end HalfSpaceKPZ.Polymer

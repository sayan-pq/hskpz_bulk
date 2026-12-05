module

public import HalfSpaceKPZ.Polymer.OConnellYorEntranceTemperatureLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # An explicit near-maximizer volume for the strict jump simplex -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped ENNReal Pointwise

namespace HalfSpaceKPZ.Polymer

/-- A homothetic copy of the strict jump simplex around a maximizing
clock has an explicit volume and loses at most twice the line modulus per
occupied line. This lower bound is uniform in the number of jump clocks. -/
theorem oyPartition_lower_of_window_modulus {k base : ℕ} (f : ℕ → C(ℝ,ℝ))
    {s t β θ A : ℝ} (hst : s < t) (hβ : 0 ≤ β) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hMod : ∀ i ∈ Icc base (base+k), ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      |u-v| ≤ θ*(t-s) → |f i u-f i v| ≤ A) :
    θ^k*((t-s)^k/(k.factorial:ℝ))*
      exp (β*(lineEnsembleLastPassage f base k s t-2*A*(k+1))) ≤ oyPartition β f base k s t := by
  obtain ⟨p,hp,hMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst.le
  let v (j : Fin k) := p j.castSucc.succ
  let S := oyJumpSimplex k s t
  let E : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) :=
    (Homeomorph.smulOfNeZero θ hθ.ne').trans (Homeomorph.addLeft ((1-θ) • v))
  let B := E '' S
  have hE (u : Fin k → ℝ) (i : Fin k) : E u i = (1-θ)*v i+θ*u i := rfl
  have hvMono : Monotone v := hp.1.comp (Fin.strictMono_succ.monotone.comp Fin.strictMono_castSucc.monotone)
  have hpI (i : Fin (k+2)) : p i ∈ Icc s t :=
    ⟨hp.2.1 ▸ hp.1 (Fin.zero_le _),hp.2.2 ▸ hp.1 (Fin.le_last _)⟩
  have hS (u : Fin k → ℝ) (hu : u ∈ S) : E u ∈ S := by
    have hNonneg : 0 ≤ 1-θ := sub_nonneg.mpr hθ₁
    refine ⟨?_,?_⟩
    · intro i j hij
      rw [hE,hE]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hvMono hij.le) hNonneg)
        (mul_lt_mul_of_pos_left (hu.1 hij) hθ)
    · intro j
      have hv := hpI j.castSucc.succ
      have huJ := hu.2 j
      change s < E u j ∧ E u j < t
      rw [hE]
      constructor
      · linarith only [mul_le_mul_of_nonneg_left hv.1 hNonneg,mul_lt_mul_of_pos_left huJ.1 hθ]
      · linarith only [mul_le_mul_of_nonneg_left hv.2 hNonneg,mul_lt_mul_of_pos_left huJ.2 hθ]
  have hB : B ⊆ S := by rintro _ ⟨u,hu,rfl⟩; exact hS u hu
  have mB : MeasurableSet B := (E.isOpenMap _ (isOpen_oyJumpSimplex k s t)).measurableSet
  have hVolume : volume.real B = θ^k*((t-s)^k/(k.factorial:ℝ)) := by
    have hImage : B = (fun w : Fin k → ℝ ↦ (1-θ) • v + w) '' (θ • S) := by
      unfold B E
      change (fun u : Fin k → ℝ ↦ (1-θ) • v+θ • u) '' S = _
      rw [← image_image]
      rfl
    rw [Measure.real,hImage,image_add_left,measure_preimage_add,Measure.addHaar_smul,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin,abs_of_nonneg (pow_nonneg hθ.le _),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hθ.le _)]
    have hMass := volumeReal_oyJumpSimplex k hst.le
    exact congrArg (θ^k*·) hMass
  have hDist (u : Fin k → ℝ) (hu : u ∈ S) (j : Fin (k+2)) :
      |oyPathTimes s t (E u) j-p j| ≤ θ*(t-s) := by
    have hNonneg : 0 ≤ θ*(t-s) := mul_nonneg hθ.le (sub_nonneg.mpr hst.le)
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [oyPathTimes,Fin.cons_zero,hp.2.1,sub_self,abs_zero] using hNonneg
    · refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · have hLast : oyPathTimes s t (E u) (Fin.last (k+1)) = t := by
          rw [← Fin.succ_last]
          simp only [oyPathTimes,Fin.cons_succ,Fin.snoc_last]
        rw [Fin.succ_last,hp.2.2,hLast,sub_self,abs_zero]
        exact hNonneg
      · simp only [oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc]
        change |E u i-v i| ≤ _
        rw [hE,show (1-θ)*v i+θ*u i-v i = θ*(u i-v i) by ring,abs_mul,abs_of_pos hθ]
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hθ.le
        · linarith only [(hu.2 i).1,(hpI i.castSucc.succ).2]
        · linarith only [(hu.2 i).2,(hpI i.castSucc.succ).1]
  have hWeight (u : Fin k → ℝ) (hu : u ∈ B) :
      lineEnsembleLastPassage f base k s t-2*A*(k+1) ≤
        lineEnsemblePathWeight f base k (oyPathTimes s t u) := by
    obtain ⟨z,hz,rfl⟩ := hu
    let q := oyPathTimes s t (E z)
    have hq := oyPathTimes_mem_lineEnsembleJumpTimes hst (hS z hz)
    have hqI (i : Fin (k+2)) : q i ∈ Icc s t :=
      ⟨hq.2.1 ▸ hq.1 (Fin.zero_le _),hq.2.2 ▸ hq.1 (Fin.le_last _)⟩
    have hSum : (∑ _ : Fin (k+1), 2*A) = 2*A*(k+1) := by simp [nsmul_eq_mul,mul_comm]
    rw [hMax,← hSum]
    unfold lineEnsemblePathWeight
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hj : base+(k-j.val) ∈ Icc base (base+k) := ⟨by omega,by omega⟩
    have h₁ := (abs_le.mp (hMod _ hj _ (hqI j.succ) _ (hpI j.succ) (hDist z hz j.succ))).1
    have h₂ := (abs_le.mp (hMod _ hj _ (hqI j.castSucc) _ (hpI j.castSucc) (hDist z hz j.castSucc))).2
    change f (base+(k-j.val)) (p j.succ)-f (base+(k-j.val)) (p j.castSucc)-2*A ≤
      f (base+(k-j.val)) (q j.succ)-f (base+(k-j.val)) (q j.castSucc)
    linarith only [h₁,h₂]
  have hBfin : volume B ≠ ∞ := ne_top_of_le_ne_top
    (isCompact_univ_pi (fun _ : Fin k ↦ isCompact_Icc (a := s) (b := t))).measure_lt_top.ne
    (measure_mono (hB.trans fun u hu j _ ↦ Ioo_subset_Icc_self (hu.2 j)))
  have hInt := integrableOn_oyPartition β f base k s t
  let L := lineEnsembleLastPassage f base k s t-2*A*(k+1)
  calc
    _ = ∫ _ in B, exp (β*L) := by rw [setIntegral_const,smul_eq_mul,hVolume]
    _ ≤ ∫ u in B, exp (β*lineEnsemblePathWeight f base k (oyPathTimes s t u)) :=
      setIntegral_mono_on (integrableOn_const hBfin) (hInt.mono_set hB) mB
        (fun u hu ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hWeight u hu) hβ))
    _ ≤ _ := setIntegral_mono_set hInt (ae_of_all _ fun _ ↦ exp_nonneg _) (ae_of_all _ hB)

/-- A deterministic bound on the quenched mass of bad crossings with no
implicit near-maximizer volume constant. The factorial ratio and dilation
factor give the exact entropy bound at every depth. -/
theorem oyLineEntranceMass_compl_le_of_gap_and_window_modulus (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t β θ A d : ℝ} (hst : s < t) (hβ : 0 ≤ β) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hMod : ∀ i ∈ Icc base (base+(k+1+l)), ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      |u-v| ≤ θ*(t-s) → |f i u-f i v| ≤ A)
    (hGap : ∀ u ∈ Icc s t ∩ Uᶜ,
      lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u t ≤
        lineEnsembleLastPassage f base (k+1+l) s t-d) :
    oyLineEntranceMass β f base k l s t Uᶜ ≤
      ((k+1+l).factorial:ℝ)/((k.factorial:ℝ)*(l.factorial:ℝ)*θ^(k+1+l))*
        exp (-β*(d-2*A*(k+1+l+1))) := by
  let n := k+1+l
  let V := θ^n*((t-s)^n/(n.factorial:ℝ))
  let D := ((t-s)^l/(l.factorial:ℝ))*((t-s)^k/(k.factorial:ℝ))
  let M := lineEnsembleLastPassage f base n s t
  let W (u : ℝ) := oyPartition β f (base+k+1) l s u * oyPartition β f base k u t
  let K := Ioo s t ∩ Uᶜ
  have hV : 0 < V := by positivity [sub_pos.mpr hst]
  have hD : 0 ≤ D := by positivity [sub_pos.mpr hst]
  have hZ : 0 < oyPartition β f base n s t := oyPartition_pos _ _ _ _ hst
  have hZ' : V*exp (β*(M-2*A*(n+1))) ≤ oyPartition β f base n s t :=
    oyPartition_lower_of_window_modulus f hst hβ hθ hθ₁ hMod
  have hW (u : ℝ) (hu : u ∈ K) : W u ≤ D*exp (β*(M-d)) := by
    have hGap' := hGap u ⟨Ioo_subset_Icc_self hu.1,hu.2⟩
    have hL : (u-s)^l/(l.factorial:ℝ) ≤ (t-s)^l/(l.factorial:ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.1.le) (sub_le_sub_right hu.1.2.le s) _) (by positivity)
    have hR : (t-u)^k/(k.factorial:ℝ) ≤ (t-s)^k/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.2.le) (sub_le_sub_left hu.1.1.le t) _) (by positivity)
    have hA := (oyPartition_le_lastPassage hβ f (base+k+1) l hu.1.1).trans
      (mul_le_mul_of_nonneg_right hL (exp_nonneg _))
    have hB := (oyPartition_le_lastPassage hβ f base k hu.1.2).trans
      (mul_le_mul_of_nonneg_right hR (exp_nonneg _))
    refine (mul_le_mul hA hB (oyPartition_nonneg ..) (by positivity [sub_pos.mpr hst])).trans ?_
    rw [mul_mul_mul_comm,← exp_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hGap' hβ)) hD
  have cW : Continuous W :=
    ((continuous_oyPartition (base+k+1) l).comp (f := fun u : ℝ ↦ (β,f,(s,u))) (by fun_prop)).mul
      ((continuous_oyPartition base k).comp (f := fun u : ℝ ↦ (β,f,(u,t))) (by fun_prop))
  have hInt : IntegrableOn W K :=
    (cW.continuousOn.integrableOn_compact isCompact_Icc).mono_set (inter_subset_left.trans Ioo_subset_Icc_self)
  have mK : MeasurableSet K := measurableSet_Ioo.inter hU.compl
  have hConst : IntegrableOn (fun _ : ℝ ↦ D*exp (β*(M-d))) (Ioo s t) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hUp : (∫ u in K, W u) ≤ (t-s)*(D*exp (β*(M-d))) := calc
    _ ≤ ∫ _ in K, D*exp (β*(M-d)) := setIntegral_mono_on hInt (hConst.mono_set inter_subset_left) mK hW
    _ ≤ ∫ _ in Ioo s t, D*exp (β*(M-d)) :=
      setIntegral_mono_set hConst (ae_of_all _ fun _ ↦ mul_nonneg hD (exp_nonneg _))
        (ae_of_all _ inter_subset_left)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le hst.le]
  have hEntropy : (t-s)*D/V = (n.factorial:ℝ)/((k.factorial:ℝ)*(l.factorial:ℝ)*θ^n) := by
    have hLength : t-s ≠ 0 := (sub_pos.mpr hst).ne'
    have hPow : (t-s)^n = (t-s)*(t-s)^l*(t-s)^k := by
      unfold n
      rw [pow_add,pow_add,pow_one]
      ring
    unfold D V
    rw [hPow]
    field_simp [hLength,hθ.ne',show (k.factorial:ℝ) ≠ 0 by positivity,
      show (l.factorial:ℝ) ≠ 0 by positivity,show (n.factorial:ℝ) ≠ 0 by positivity]
  change (∫ u in K, W u)/oyPartition β f base n s t ≤ _
  calc
    _ ≤ ((t-s)*(D*exp (β*(M-d))))/oyPartition β f base n s t :=
      div_le_div_of_nonneg_right hUp hZ.le
    _ ≤ ((t-s)*(D*exp (β*(M-d))))/(V*exp (β*(M-2*A*(n+1)))) :=
      div_le_div_of_nonneg_left (by positivity [sub_pos.mpr hst]) (mul_pos hV (exp_pos _)) hZ'
    _ = _ := by
      rw [← mul_assoc,mul_div_mul_comm,hEntropy,← exp_sub]
      congr 2
      unfold n
      push_cast
      ring

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.OConnellYorEntranceBounds
public import HalfSpaceKPZ.Polymer.OConnellYorTemperatureLimit
public import HalfSpaceKPZ.Polymer.LineEnsembleCrossingMaximizer
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Stability of fixed-depth entrance mass at low temperature -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyPartition_le_exp_mul_of_close {β η a b s t : ℝ} (hβ : 0 ≤ β)
    (hab : a < b) (has : s ≤ a) (hbt : b ≤ t) (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (h : ∀ i ∈ Icc base (base+k), ∀ x ∈ Icc s t, |f i x-g i x| ≤ η) :
    oyPartition β f base k a b ≤ exp (β*(2*η*(k+1))) * oyPartition β g base k a b := by
  unfold oyPartition
  rw [← integral_const_mul]
  apply setIntegral_mono_on (integrableOn_oyPartition β f base k a b)
    ((integrableOn_oyPartition β g base k a b).const_mul _) (isOpen_oyJumpSimplex k a b).measurableSet
  intro u hu
  let v := oyPathTimes a b u
  have hv := oyPathTimes_mem_lineEnsembleJumpTimes hab hu
  have hvt (i : Fin (k+2)) : v i ∈ Icc s t :=
    ⟨has.trans (hv.2.1 ▸ hv.1 (Fin.zero_le i)),(hv.2.2 ▸ hv.1 (Fin.le_last i)).trans hbt⟩
  have hW : lineEnsemblePathWeight f base k v ≤
      lineEnsemblePathWeight g base k v + 2*η*(k+1) := by
    have hS : (∑ _ : Fin (k+1), 2*η) = 2*η*(k+1) := by simp [nsmul_eq_mul,mul_comm]
    rw [← hS]
    unfold lineEnsemblePathWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hj : base+(k-j.val) ∈ Icc base (base+k) := ⟨by omega,by omega⟩
    have h₁ := (abs_le.mp (h _ hj _ (hvt j.succ))).2
    have h₂ := (abs_le.mp (h _ hj _ (hvt j.castSucc))).1
    linarith
  change exp (β*lineEnsemblePathWeight f base k v) ≤
    exp (β*(2*η*(k+1))) * exp (β*lineEnsemblePathWeight g base k v)
  rw [← exp_add]
  apply exp_le_exp.mpr
  convert mul_le_mul_of_nonneg_left hW hβ using 1
  ring

private theorem eventually_oyLineWindow_close {ι : Type*} {p : Filter ι}
    {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F p (𝓝 f))
    (base top : ℕ) {s t η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in p, ∀ j ∈ Icc base top, ∀ u ∈ Icc s t, |F i j u-f j u| ≤ η := by
  have H (j : ℕ) : Tendsto (fun i ↦ F i j) p (𝓝 (f j)) := (continuous_apply j).continuousAt.tendsto.comp hF
  have HC (j : ℕ) : TendstoUniformlyOn (fun i x ↦ F i j x) (f j) p (Icc s t) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (H j) _ isCompact_Icc
  have h := (eventually_all_finset (Finset.Icc base top)).mpr (fun j _ ↦
    (Metric.tendstoUniformlyOn_iff.mp (HC j) η hη).mono fun i hi u hu ↦ by
      have he := hi u hu
      rw [dist_comm,Real.dist_eq] at he
      exact he.le)
  exact h.mono fun i hi j hj ↦ hi j (Finset.mem_Icc.mpr hj)

/-- Finite free energies converge to last passage when the line inputs
converge in the compact-open topology along the low-temperature limit. -/
theorem tendsto_oyPartition_zeroTemperature_of_tendsto_lines {ι : Type*} {p : Filter ι}
    {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F p (𝓝 f))
    {β : ι → ℝ} (hβ : Tendsto β p atTop) (base k : ℕ) {s t : ℝ} (hst : s < t) :
    Tendsto (fun i ↦ log (oyPartition (β i) (F i) base k s t)/β i) p
      (𝓝 (lineEnsembleLastPassage f base k s t)) := by
  let A (i : ι) := log (oyPartition (β i) (F i) base k s t)/β i
  let B (i : ι) := log (oyPartition (β i) f base k s t)/β i
  have hB : Tendsto B p (𝓝 (lineEnsembleLastPassage f base k s t)) :=
    (tendsto_oyPartition_zeroTemperature f base hst).comp hβ
  have hDiff : Tendsto (fun i ↦ A i-B i) p (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(4*((k:ℝ)+1))
    have hη : 0 < η := by unfold η; positivity
    have hE : 2*η*((k:ℝ)+1) = ε/2 := by unfold η; field_simp; ring
    filter_upwards [eventually_oyLineWindow_close hF base (base+k) (s := s) (t := t) hη,
      hβ.eventually (eventually_gt_atTop (0:ℝ))] with i hi hb
    let X := oyPartition (β i) (F i) base k s t
    let Y := oyPartition (β i) f base k s t
    have hX : 0 < X := oyPartition_pos (β i) (F i) base k hst
    have hY : 0 < Y := oyPartition_pos (β i) f base k hst
    have hu : X ≤ exp (β i*(2*η*((k:ℝ)+1)))*Y :=
      oyPartition_le_exp_mul_of_close hb.le hst le_rfl le_rfl (F i) f base k hi
    have hl : Y ≤ exp (β i*(2*η*((k:ℝ)+1)))*X :=
      oyPartition_le_exp_mul_of_close hb.le hst le_rfl le_rfl f (F i) base k (fun j hj u hu ↦ by
        rw [abs_sub_comm]
        exact hi j hj u hu)
    have hu := log_le_log hX hu
    have hl := log_le_log hY hl
    rw [log_mul (exp_ne_zero _) hY.ne',log_exp,hE] at hu
    rw [log_mul (exp_ne_zero _) hX.ne',log_exp,hE] at hl
    rw [Real.dist_eq,sub_zero]
    change |log X/β i-log Y/β i| < ε
    rw [← sub_div,abs_div,abs_of_pos hb]
    apply (div_lt_iff₀ hb).mpr
    exact (abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩).trans_lt
      (show β i*(ε/2) < ε*β i by nlinarith [mul_pos hb hε])
  simpa only [zero_add,sub_add_cancel] using hDiff.add hB

/-- If an open time set contains every maximizing crossing of the limiting
lines at the chosen cut, the complementary entrance mass is exponentially
small along compact-open convergence and inverse temperatures tending to infinity. -/
theorem eventually_oyLineEntranceMass_compl_le_exp {ι : Type*} {p : Filter ι}
    {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F p (𝓝 f))
    {β : ι → ℝ} (hβ : Tendsto β p atTop) (base k l : ℕ) {s t : ℝ} (hst : s < t)
    {U : Set ℝ} (hU : IsOpen U)
    (hCross : ∀ u ∈ Icc s t, lineEnsembleLastPassage f base (k+1+l) s t =
      lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u t → u ∈ U) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ i in p,
      oyLineEntranceMass (β i) (F i) base k l s t Uᶜ ≤ C*exp (-c*β i) := by
  let n := k+1+l
  let M := lineEnsembleLastPassage f base n s t
  let L (u : ℝ) := lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u t
  have hL : Continuous L :=
    ((continuous_lineEnsembleLastPassage (base+k+1) l).comp (f := fun u : ℝ ↦ (f,(s,u))) (by fun_prop)).add
      ((continuous_lineEnsembleLastPassage base k).comp (f := fun u : ℝ ↦ (f,(u,t))) (by fun_prop))
  have hGap : ∃ d > 0, ∀ u ∈ Icc s t ∩ Uᶜ, L u ≤ M-d := by
    by_cases hN : (Icc s t ∩ Uᶜ).Nonempty
    · obtain ⟨u,hu,hMax⟩ := (isCompact_Icc.inter_right hU.isClosed_compl).exists_isMaxOn hN hL.continuousOn
      have hLe : L u ≤ M := (lineEnsembleLastPassage_lineCut f base k l hst.le).2 u hu.1
      have hLt : L u < M := lt_of_le_of_ne hLe (fun he ↦ hu.2 (hCross u hu.1 he.symm))
      exact ⟨M-L u,sub_pos.mpr hLt,fun v hv ↦ (hMax hv).trans_eq (by ring)⟩
    · exact ⟨1,zero_lt_one,fun u hu ↦ False.elim (hN ⟨u,hu⟩)⟩
  obtain ⟨d,hd,hGap⟩ := hGap
  obtain ⟨V,hV,hLower⟩ := exists_lower_oyPartition (k := n) f base hst (show 0 < d/4 by positivity)
  let D := ((t-s)^l/(l.factorial:ℝ))*((t-s)^k/(k.factorial:ℝ))
  have hD : 0 < D := by unfold D; positivity [sub_pos.mpr hst]
  let η := d/(16*((n:ℝ)+1))
  have hη : 0 < η := by unfold η; positivity
  have hEta : 2*η*((n:ℝ)+1) = d/8 := by
    unfold η
    field_simp
    ring
  have hEta' : 2*η*((l:ℝ)+1)+2*η*((k:ℝ)+1) = d/8 := by
    rw [← hEta]
    unfold n
    push_cast
    ring
  refine ⟨d/2,by positivity,(t-s)*D/V,by positivity [sub_pos.mpr hst],?_⟩
  filter_upwards [eventually_oyLineWindow_close hF base (base+n) (s := s) (t := t) hη,
    hβ.eventually (eventually_ge_atTop (0:ℝ))] with i hi hb
  let b := β i
  let g := F i
  let Z := oyPartition b g base n s t
  let W (u : ℝ) := oyPartition b g (base+k+1) l s u * oyPartition b g base k u t
  have hZ : 0 < Z := oyPartition_pos _ _ _ _ hst
  have hZLower : V*exp (b*(M-3*d/8)) ≤ Z := by
    have hf := hLower b hb
    have hComp := oyPartition_le_exp_mul_of_close hb hst le_rfl le_rfl f g base n (fun j hj u hu ↦ by
      rw [abs_sub_comm]
      exact hi j hj u hu)
    rw [hEta] at hComp
    calc
      _ = (V*exp (b*(M-d/4)))/exp (b*(d/8)) := by rw [mul_div_assoc V,← exp_sub]; congr 2; ring
      _ ≤ Z := (div_le_iff₀ (exp_pos _)).mpr (by
        rw [mul_comm Z]
        exact hf.trans hComp)
  have hW (u : ℝ) (hu : u ∈ Ioo s t ∩ Uᶜ) :
      W u ≤ D*exp (b*(M-7*d/8)) := by
    have h₁ := oyPartition_le_exp_mul_of_close hb hu.1.1 le_rfl hu.1.2.le g f (base+k+1) l
      (fun j hj x hx ↦ hi j ⟨by have := hj.1; omega,by have := hj.2; unfold n; omega⟩ x hx)
    have h₂ := oyPartition_le_exp_mul_of_close hb hu.1.2 hu.1.1.le le_rfl g f base k
      (fun j hj x hx ↦ hi j ⟨hj.1,by have := hj.2; unfold n; omega⟩ x hx)
    have hGapU := hGap u ⟨Ioo_subset_Icc_self hu.1,hu.2⟩
    have hVolume₁ : (u-s)^l/(l.factorial:ℝ) ≤ (t-s)^l/(l.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.1.le) (by linarith [hu.1.2]) _) (by positivity)
    have hVolume₂ : (t-u)^k/(k.factorial:ℝ) ≤ (t-s)^k/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.2.le) (by linarith [hu.1.1]) _) (by positivity)
    have hA := (oyPartition_le_lastPassage hb f (base+k+1) l hu.1.1).trans
      (mul_le_mul_of_nonneg_right hVolume₁ (exp_nonneg _))
    have hB := (oyPartition_le_lastPassage hb f base k hu.1.2).trans
      (mul_le_mul_of_nonneg_right hVolume₂ (exp_nonneg _))
    refine (mul_le_mul h₁ h₂ (oyPartition_nonneg ..) (mul_nonneg (exp_nonneg _) (oyPartition_nonneg ..))).trans ?_
    rw [mul_mul_mul_comm,← exp_add,← mul_add,hEta']
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hA hB (oyPartition_nonneg ..)
      (mul_nonneg (by positivity [sub_pos.mpr hst]) (exp_nonneg _))) (exp_nonneg _)).trans ?_
    rw [mul_mul_mul_comm,← exp_add,← mul_add,← mul_left_comm,← exp_add,← mul_add]
    have hSum : d/8+L u ≤ M-7*d/8 := by linarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSum hb)) hD.le
  have cW : Continuous W :=
    ((continuous_oyPartition (base+k+1) l).comp (f := fun u : ℝ ↦ (b,g,(s,u))) (by fun_prop)).mul
      ((continuous_oyPartition base k).comp (f := fun u : ℝ ↦ (b,g,(u,t))) (by fun_prop))
  let K := Ioo s t ∩ Uᶜ
  have hInt : IntegrableOn W K :=
    (cW.continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := t))).mono_set
      (inter_subset_left.trans Ioo_subset_Icc_self)
  have mK : MeasurableSet K := measurableSet_Ioo.inter hU.measurableSet.compl
  have hConst : IntegrableOn (fun _ : ℝ ↦ D*exp (b*(M-7*d/8))) (Ioo s t) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_Icc (a := s) (b := t))).mono_set Ioo_subset_Icc_self
  have hUp : (∫ u in K, W u) ≤ (t-s)*(D*exp (b*(M-7*d/8))) := by
    calc
      _ ≤ ∫ _ in K, D*exp (b*(M-7*d/8)) := setIntegral_mono_on hInt (hConst.mono_set inter_subset_left) mK hW
      _ ≤ ∫ _ in Ioo s t, D*exp (b*(M-7*d/8)) :=
        setIntegral_mono_set hConst (ae_of_all _ fun _ ↦ mul_nonneg hD.le (exp_nonneg _))
          (ae_of_all _ inter_subset_left)
      _ = _ := by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le hst.le]
  change (∫ u in K, W u)/Z ≤ _
  calc
    _ ≤ ((t-s)*(D*exp (b*(M-7*d/8))))/Z := div_le_div_of_nonneg_right hUp hZ.le
    _ ≤ ((t-s)*(D*exp (b*(M-7*d/8))))/(V*exp (b*(M-3*d/8))) :=
      div_le_div_of_nonneg_left (by positivity [sub_pos.mpr hst]) (mul_pos hV (exp_pos _)) hZLower
    _ = _ := by
      rw [← mul_assoc,mul_div_mul_comm,← exp_sub]
      congr 2
      ring

/-- The quenched entrance mass of an open neighborhood of all maximizing
crossings tends to one for every fixed finite set of lines. -/
theorem tendsto_oyLineEntranceMass_one_of_maximizing_crossings {ι : Type*} {p : Filter ι}
    {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F p (𝓝 f))
    {β : ι → ℝ} (hβ : Tendsto β p atTop) (base k l : ℕ) {s t : ℝ} (hst : s < t)
    {U : Set ℝ} (hU : IsOpen U)
    (hCross : ∀ u ∈ Icc s t, lineEnsembleLastPassage f base (k+1+l) s t =
      lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u t → u ∈ U) :
    Tendsto (fun i ↦ oyLineEntranceMass (β i) (F i) base k l s t U) p (𝓝 1) := by
  obtain ⟨c,hc,C,_,hUpper⟩ := eventually_oyLineEntranceMass_compl_le_exp hF hβ base k l hst hU hCross
  have hExponent : Tendsto (fun i ↦ -c*β i) p atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr hβ
  have h : Tendsto (fun i ↦ C*exp (-c*β i)) p (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using tendsto_const_nhds.mul (tendsto_exp_atBot.comp hExponent)
  have hComp : Tendsto (fun i ↦ oyLineEntranceMass (β i) (F i) base k l s t Uᶜ) p (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i ↦ ?_) hUpper h
    exact div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (oyPartition_nonneg ..) (oyPartition_nonneg ..))
      (oyPartition_nonneg ..)
  have hSub := tendsto_const_nhds (x := (1:ℝ)) |>.sub hComp
  rw [sub_zero] at hSub
  refine hSub.congr (fun i ↦ ?_)
  have hMass := oyLineEntranceMass_add_compl (β i) (F i) base k l hst U hU.measurableSet
  linarith

/-- A neighborhood of the crossing time of the unique maximizing path
retains asymptotically all finite-temperature entrance mass. -/
theorem tendsto_oyLineEntranceMass_one_of_unique_maximizer {ι : Type*} {p : Filter ι}
    {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F p (𝓝 f))
    {β : ι → ℝ} (hβ : Tendsto β p atTop) (base k l : ℕ) {s t : ℝ} (hst : s < t)
    {q : Fin (k+1+l+2) → ℝ} {U : Set ℝ} (hU : IsOpen U) (hq : q ⟨l+1,by omega⟩ ∈ U)
    (hUnique : ∀ v ∈ lineEnsembleJumpTimes (k+1+l) s t,
      lineEnsembleLastPassage f base (k+1+l) s t = lineEnsemblePathWeight f base (k+1+l) v → v = q) :
    Tendsto (fun i ↦ oyLineEntranceMass (β i) (F i) base k l s t U) p (𝓝 1) := by
  apply tendsto_oyLineEntranceMass_one_of_maximizing_crossings hF hβ base k l hst hU
  intro u hu hCut
  obtain ⟨v,hv,hCross,hMax⟩ := exists_lineEnsembleLastPassage_maximizer_of_lineCut f base k l hu hCut
  rw [hUnique v hv hMax] at hCross
  rwa [← hCross]

/-- Two strict brackets on maximizing crossings give finite-temperature
endpoint free-energy brackets along any compact-open low-temperature approximation. -/
theorem eventually_oyPartition_lineEntrance_freeEnergy_bounds_of_crossings {ι : Type*} {p : Filter ι}
    {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F p (𝓝 f))
    {β : ι → ℝ} (hβ : Tendsto β p atTop) (base k l : ℕ) {s r₁ r₂ y z : ℝ}
    (hs : s < r₁) (hr : r₁ ≤ r₂) (hy : r₂ < y) (hz : y ≤ z)
    (hLeft : ∀ u ∈ Icc s y, lineEnsembleLastPassage f base (k+1+l) s y =
      lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u y → r₁ < u)
    (hRight : ∀ u ∈ Icc s z, lineEnsembleLastPassage f base (k+1+l) s z =
      lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u z → u < r₂) :
    ∀ᶠ i in p,
      let G k s t := log (oyPartition (β i) (F i) base k s t)
      let D := (G (k+1+l) s z-G (k+1+l) s y)/β i
      (G k r₁ z-G k r₁ y)/β i + log (1/2)/β i ≤ D ∧
        D ≤ (G k r₂ z-G k r₂ y)/β i - log (1/2)/β i := by
  have hSY : s < y := (hs.trans_le hr).trans hy
  have hSZ : s < z := hSY.trans_le hz
  have hL := tendsto_oyLineEntranceMass_one_of_maximizing_crossings hF hβ base k l hSY isOpen_Ioi hLeft
  have hR := tendsto_oyLineEntranceMass_one_of_maximizing_crossings hF hβ base k l hSZ isOpen_Iio hRight
  have hHalf : (1:ℝ)/2 < 1 := by norm_num
  filter_upwards [hβ.eventually (eventually_gt_atTop (0:ℝ)),
    hL.eventually_const_lt hHalf,hR.eventually_const_lt hHalf] with i hb hli hri
  exact oyPartition_lineEntrance_freeEnergy_bounds hb (F i) base k l hs hr hy hz (by norm_num : 0 < (1:ℝ)/2)
    (hli.le.trans (oyLineEntranceMass_mono (β i) (F i) base k l s y Ioi_subset_Ici_self))
    (hri.le.trans (oyLineEntranceMass_mono (β i) (F i) base k l s z Iio_subset_Iic_self))

end HalfSpaceKPZ.Polymer

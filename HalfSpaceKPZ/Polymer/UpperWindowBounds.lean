module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Deterministic bounds for a tilted window integral -/

public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def tiltedProfile (p a z : ℝ) (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  exp (p*V y)*(a*exp (-a*(y-z)))

/-- The normalized tail in the integrated version of the window profile. -/
@[expose] noncomputable def tiltedProfileTail (p a z : ℝ) (V : ℝ → ℝ) : ℝ :=
  ∫ y in Ioi z, tiltedProfile p a z V y

theorem integrableOn_tiltDensity (z b : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y ↦ a*exp (-a*(y-z))) (Ioi b) := by
  have he (y : ℝ) : a*exp (-a*(y-z)) = (a*exp (a*z))*exp (-a*y) := by
    rw [show -a*(y-z)=a*z+ -a*y by ring,exp_add,mul_assoc]
  simp_rw [he]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) b).const_mul _

theorem integral_tiltDensity_tail (z b : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi b, a*exp (-a*(y-z))) = exp (-a*(b-z)) := by
  have he (y : ℝ) : a*exp (-a*(y-z)) = (a*exp (a*z))*exp (-a*y) := by
    rw [show -a*(y-z)=a*z+ -a*y by ring,exp_add,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos ha),neg_div_neg_eq]
  rw [show -a*(b-z)=a*z+ -a*b by ring,exp_add]
  field_simp [ha.ne']

theorem integral_tiltDensity_window (z : ℝ) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    (∫ y in Ioc z (z+r), a*exp (-a*(y-z))) = 1-exp (-a*r) := by
  have h := setIntegral_union (μ := (volume : Measure ℝ))
    (s := Ioc z (z+r)) (t := Ioi (z+r))
    (show Disjoint (Ioc z (z+r)) (Ioi (z+r)) from disjoint_left.mpr fun _ hy hz ↦ not_lt_of_ge hy.2 hz)
    measurableSet_Ioi ((integrableOn_tiltDensity z z ha).mono_set Ioc_subset_Ioi_self)
    (integrableOn_tiltDensity z (z+r) ha)
  rw [Ioc_union_Ioi_eq_Ioi (le_add_of_nonneg_right hr),integral_tiltDensity_tail z z ha,
    integral_tiltDensity_tail z (z+r) ha,sub_self,mul_zero,exp_zero,add_sub_cancel_left] at h
  linarith

/-- The part above the right endpoint has the exact shifted-tail
normalization. -/
theorem tiltedProfileTail_split (p a z : ℝ) {r : ℝ} (hr : 0 ≤ r) (V : ℝ → ℝ)
    (hi : IntegrableOn (tiltedProfile p a z V) (Ioi z)) :
    tiltedProfileTail p a z V = (∫ y in Ioc z (z+r), tiltedProfile p a z V y) +
      exp (-a*r)*tiltedProfileTail p a (z+r) V := by
  unfold tiltedProfileTail
  nth_rw 1 [← Ioc_union_Ioi_eq_Ioi (le_add_of_nonneg_right hr) (a := z) (b := z+r)]
  rw [setIntegral_union (show Disjoint (Ioc z (z+r)) (Ioi (z+r)) from
      disjoint_left.mpr fun _ hy hz ↦ not_lt_of_ge hy.2 hz) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (le_add_of_nonneg_right hr))),
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    unfold tiltedProfile
    rw [show -a*(y-z) = -a*r + -a*(y-(z+r)) by ring,exp_add]
    ring

/-- The lower bound on the short-window integral and the upper bound when
the shifted tail carries at most half of the mass. -/
theorem tiltedProfileTail_window_bounds {p a z r : ℝ} (hp : 0 < p) (ha : 0 < a) (hr : 0 < r)
    (V : ℝ → ℝ) (hV : ContinuousOn V (Icc z (z+r)))
    (hi : IntegrableOn (tiltedProfile p a z V) (Ioi z)) :
    let m := sInf (V '' Icc z (z+r))
    let M := sSup (V '' Icc z (z+r))
    let U := log (tiltedProfileTail p a z V)/p
    m ≤ U-log (1-exp (-a*r))/p ∧
      (exp (-a*r)*tiltedProfileTail p a (z+r) V ≤ tiltedProfileTail p a z V/2 →
        U-log (2*(1-exp (-a*r)))/p ≤ M) := by
  intro m M U
  let J := ∫ y in Ioc z (z+r), tiltedProfile p a z V y
  let c := 1-exp (-a*r)
  have hc : 0 < c := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos ha hr]))
  have hiJ := hi.mono_set (s := Ioc z (z+r)) Ioc_subset_Ioi_self
  have hiD := (integrableOn_tiltDensity z z ha).mono_set (s := Ioc z (z+r)) Ioc_subset_Ioi_self
  have hlo : exp (p*m)*c ≤ J := by
    dsimp only [c,J]
    rw [← integral_tiltDensity_window z hr.le ha,← integral_const_mul]
    apply setIntegral_mono_on (hiD.const_mul _) hiJ measurableSet_Ioc
    intro y hy
    have hm : m ≤ V y := csInf_le (isCompact_Icc.bddBelow_image hV) (mem_image_of_mem V ⟨hy.1.le,hy.2⟩)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hp.le)) (by positivity)
  have hhi : J ≤ exp (p*M)*c := by
    dsimp only [c,J]
    rw [← integral_tiltDensity_window z hr.le ha,← integral_const_mul]
    apply setIntegral_mono_on hiJ (hiD.const_mul _) measurableSet_Ioc
    intro y hy
    have hm : V y ≤ M := le_csSup (isCompact_Icc.bddAbove_image hV) (mem_image_of_mem V ⟨hy.1.le,hy.2⟩)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hp.le)) (by positivity)
  have hJ : J ≤ tiltedProfileTail p a z V := setIntegral_mono_set hi
    (Filter.Eventually.of_forall fun _ ↦ by unfold tiltedProfile; positivity)
    (Filter.Eventually.of_forall fun _ hy ↦ Ioc_subset_Ioi_self hy)
  have hD : 0 < tiltedProfileTail p a z V := (mul_pos (exp_pos _) hc).trans_le (hlo.trans hJ)
  constructor
  · have h := log_le_log (mul_pos (exp_pos _) hc) (hlo.trans hJ)
    rw [log_mul (exp_ne_zero _) hc.ne',log_exp] at h
    change m ≤ log (tiltedProfileTail p a z V)/p - log c/p
    rw [← sub_div,le_div_iff₀ hp]
    linarith
  · intro hHalf
    have h := tiltedProfileTail_split p a z hr.le V hi
    change tiltedProfileTail p a z V = J+_ at h
    have hbound : tiltedProfileTail p a z V ≤ exp (p*M)*(2*c) := by
      nlinarith [hhi,hHalf]
    have hlog := log_le_log hD hbound
    rw [log_mul (exp_ne_zero _) (mul_pos two_pos hc).ne',log_exp] at hlog
    change log (tiltedProfileTail p a z V)/p-log (2*c)/p ≤ M
    rw [← sub_div,div_le_iff₀ hp]
    linarith

/-- The rescaled spatial profile in (3.2), written in terms of its positive
partition function, with height and spatial scales `p` and `p²`. -/
@[expose] noncomputable def upperWindowProfile (p x shift : ℝ) (Z : ℝ → ℝ) (y : ℝ) : ℝ :=
  (log (Z (p^2*(x+y)))+shift)/p+x^2/2+x*y

theorem tiltedProfile_eq_partition {p x z shift y : ℝ} (hp : 0 < p) (Z : ℝ → ℝ)
    (hPos : 0 < Z (p^2*(x+y))) :
    tiltedProfile p (x*p) z (upperWindowProfile p x shift Z) y =
      ((x*p)*exp (shift+p*(x^2/2+x*z)))*Z (p^2*(x+y)) := by
  unfold tiltedProfile upperWindowProfile
  calc
    _ = (x*p)*exp (p*((log (Z (p^2*(x+y)))+shift)/p+x^2/2+x*y)+ -(x*p)*(y-z)) := by
      rw [exp_add]
      ring
    _ = (x*p)*exp ((shift+p*(x^2/2+x*z))+log (Z (p^2*(x+y)))) := by
      congr 2
      field_simp [hp.ne']
      ring
    _ = _ := by rw [exp_add,exp_log hPos]; ring

/-- The exact relation between the tilted tail and the integrated partition
function in (3.9). In the manuscript `p=t^(1/3)` and `shift=t/24`. -/
theorem tiltedProfileTail_eq_partitionTail {p x : ℝ} (hp : 0 < p) (z shift : ℝ) (Z : ℝ → ℝ)
    (hZ : ∀ y ∈ Ioi (p^2*(x+z)), 0 < Z y) :
    tiltedProfileTail p (x*p) z (upperWindowProfile p x shift Z) =
      (x/p)*exp (shift+p*(x^2/2+x*z))*(∫ y in Ioi (p^2*(x+z)), Z y) := by
  have hsubst : (∫ y in Ioi z, Z (p^2*(x+y))) = (p^2)⁻¹*(∫ y in Ioi (p^2*(x+z)), Z y) := by
    have he : MeasurableEmbedding (fun u : ℝ ↦ u+x) := (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding
    have hpre : (fun u : ℝ ↦ u+x) ⁻¹' Ioi (x+z) = Ioi z := by
      ext u
      simp only [mem_preimage,mem_Ioi]
      constructor <;> intro h <;> linarith
    have hTrans := (measurePreserving_add_right (volume : Measure ℝ) x).setIntegral_preimage_emb he
      (fun u ↦ Z (p^2*u)) (Ioi (x+z))
    rw [hpre] at hTrans
    simp_rw [add_comm x _]
    rw [hTrans,integral_comp_mul_left_Ioi Z _ (sq_pos_of_pos hp),smul_eq_mul,add_comm z x]
  unfold tiltedProfileTail
  have hEq : (∫ y in Ioi z, tiltedProfile p (x*p) z (upperWindowProfile p x shift Z) y) =
      ∫ y in Ioi z, ((x*p)*exp (shift+p*(x^2/2+x*z)))*Z (p^2*(x+y)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hPos := hZ (p^2*(x+y)) (mul_lt_mul_of_pos_left (by linarith [show z < y from hy]) (sq_pos_of_pos hp))
    exact tiltedProfile_eq_partition hp Z hPos
  rw [hEq,integral_const_mul,hsubst]
  field_simp [hp.ne']

end HalfSpaceKPZ.Polymer

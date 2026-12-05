module

public import HalfSpaceKPZ.Polymer.ACQLeftSecondSineResidue
public import HalfSpaceKPZ.Polymer.LogGammaMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

/-! # Growth of an individual higher sine residue -/

public section

open Complex Filter Finset MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private noncomputable def positiveResolvent (p : ℝ) (z : ℂ) : ℂ := ((p:ℂ)-z)⁻¹

private theorem iteratedDeriv_positiveResolvent_zero (p : ℝ) (n : ℕ) :
    iteratedDeriv n (positiveResolvent p) 0 = (n.factorial:ℂ)*((p:ℂ)⁻¹)^(n+1) := by
  have h := iteratedDerivWithin_one_div (𝕜 := ℂ) n (s := Set.univ) isOpen_univ (Set.mem_univ (p:ℂ))
  simp only [iteratedDerivWithin_univ,one_div] at h
  have hS : (-1:ℤ)-(n:ℤ) = -((n+1:ℕ):ℤ) := by push_cast; ring
  rw [hS,zpow_neg,zpow_natCast,← inv_pow] at h
  change iteratedDeriv n (fun z : ℂ ↦ (fun x : ℂ ↦ x⁻¹) ((p:ℂ)-z)) 0 = _
  rw [iteratedDeriv_comp_const_sub]
  simp only [sub_zero,smul_eq_mul,h]
  have hOne : (-1:ℂ)^n*((-1:ℂ)^n) = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc,← mul_assoc,hOne,one_mul]

private def NonnegTaylorAtZero (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ n : ℕ, ∃ x : ℝ, 0 ≤ x ∧ iteratedDeriv n f 0 = (x:ℂ)

private theorem nonnegTaylor_positiveResolvent (p : ℝ) (hp : 0 < p) :
    NonnegTaylorAtZero (positiveResolvent p) := by
  refine ⟨(analyticAt_const.sub analyticAt_id).inv (by
    change (p:ℂ)-0 ≠ 0
    simpa only [sub_zero] using Complex.ofReal_ne_zero.mpr hp.ne'),fun n ↦ ?_⟩
  refine ⟨(n.factorial:ℝ)*(p⁻¹)^(n+1),by positivity,?_⟩
  simp only [iteratedDeriv_positiveResolvent_zero,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_natCast]

private theorem nonnegTaylor_mul {f g : ℂ → ℂ} (hf : NonnegTaylorAtZero f) (hg : NonnegTaylorAtZero g) :
    NonnegTaylorAtZero (fun z ↦ f z*g z) := by
  refine ⟨hf.1.mul hg.1,fun n ↦ ?_⟩
  choose b hb bEq using hf.2
  choose c hc cEq using hg.2
  rw [iteratedDeriv_fun_mul hf.1.contDiffAt hg.1.contDiffAt]
  refine ⟨∑ i ∈ range (n+1), (n.choose i:ℝ)*b i*c (n-i),
    sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb i)) (hc (n-i)),?_⟩
  simp only [bEq,cEq,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]

private theorem nonnegTaylor_pow {f : ℂ → ℂ} (hf : NonnegTaylorAtZero f) (n : ℕ) :
    NonnegTaylorAtZero (fun z ↦ f z^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    refine ⟨analyticAt_const,fun m ↦ ?_⟩
    cases m with
    | zero => exact ⟨1,zero_le_one,by simp⟩
    | succ m => exact ⟨0,le_rfl,by simp [iteratedDeriv_succ']⟩
  | succ n ih => simpa only [pow_succ] using nonnegTaylor_mul ih hf

private theorem iteratedDeriv_re_mul_resolvent_one_ge {f : ℂ → ℂ} (hf : NonnegTaylorAtZero f) (n : ℕ) :
    (n.factorial:ℝ)*(f 0).re ≤
      (iteratedDeriv n (fun z ↦ positiveResolvent 1 z*f z) 0).re := by
  have hp := nonnegTaylor_positiveResolvent 1 zero_lt_one
  rw [iteratedDeriv_fun_mul hp.1.contDiffAt hf.1.contDiffAt,Complex.re_sum]
  have hTerm (i : ℕ) :
      0 ≤ ((n.choose i:ℂ)*iteratedDeriv i (positiveResolvent 1) 0*iteratedDeriv (n-i) f 0).re := by
    obtain ⟨a,ha,hea⟩ := hp.2 i
    obtain ⟨b,hb,heb⟩ := hf.2 (n-i)
    simp only [hea,heb,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) hb
  have hN := single_le_sum (fun i _ ↦ hTerm i) (show n ∈ range (n+1) from mem_range.mpr (Nat.lt_succ_self _))
  simpa only [iteratedDeriv_positiveResolvent_zero,Complex.ofReal_one,inv_one,one_pow,mul_one,
    Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using hN

/-- At every positive rank an individual second sine correction has a
lower bound from one positive Taylor term. -/
theorem norm_integral_initialLeftSecondSineResidue_ge (d : ℕ) {γ r : ℝ}
    (hγ : 2 ≤ γ) (hr : 0 < r) :
    let F := logGammaMellinFactor (fun _ : Fin (d+1) ↦ 0) (fun _ ↦ γ) r
    let v (y : ℝ) := ((-(1/4:ℝ)):ℂ)+(y:ℂ)*I
    2*Real.pi*r^2/((γ*(γ-1))^(d+1)) ≤ ‖∫ y : ℝ, F (v y+2)/F (v y)‖ := by
  intro F v
  rw [integral_initialLeftSecondSineResidue_eq d hγ hr]
  let P (z : ℂ) := positiveResolvent 1 z*positiveResolvent γ z*positiveResolvent (γ-1) z
  let Q (z : ℂ) := positiveResolvent γ z*positiveResolvent (γ-1) z*P z^d
  let R (z : ℂ) := positiveResolvent 1 z*Q z
  let C : ℂ := (r:ℂ)^2*(-1:ℂ)^(d+1)
  have hP := nonnegTaylor_mul
    (nonnegTaylor_mul (nonnegTaylor_positiveResolvent 1 zero_lt_one)
      (nonnegTaylor_positiveResolvent γ (by linarith)))
    (nonnegTaylor_positiveResolvent (γ-1) (by linarith))
  have hQ : NonnegTaylorAtZero Q := nonnegTaylor_mul (nonnegTaylor_mul
    (nonnegTaylor_positiveResolvent γ (by linarith))
    (nonnegTaylor_positiveResolvent (γ-1) (by linarith))) (nonnegTaylor_pow hP d)
  have hFn : initialSecondSineResidueNumerator d γ r = fun z ↦ C*R z := by
    funext z
    simp only [initialSecondSineResidueNumerator,C,R,Q,P,positiveResolvent]
    rw [show z-1 = -(1-z) by ring,show z-(γ:ℂ) = -((γ:ℂ)-z) by ring,
      show z-((γ-1:ℝ):ℂ) = -(((γ-1:ℝ):ℂ)-z) by ring]
    simp only [inv_neg,mul_neg,neg_mul,neg_neg,Complex.ofReal_one]
    rw [neg_pow]
    simp only [pow_succ,mul_pow]
    ring
  have hQ₀ : Q 0 = ((((γ*(γ-1))⁻¹)^(d+1):ℝ):ℂ) := by
    simp only [Q,P,positiveResolvent,sub_zero,Complex.ofReal_one,inv_one,one_mul,
      Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_mul,mul_inv,pow_succ]
    ring
  have hLower := le_trans (iteratedDeriv_re_mul_resolvent_one_ge hQ d)
    (Complex.re_le_norm (iteratedDeriv d R 0))
  rw [hQ₀,Complex.ofReal_re] at hLower
  rw [hFn,iteratedDeriv_const_mul_field]
  simp only [norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,mul_one,C,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos Real.pi_pos,
    Complex.norm_natCast,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hFact : (0:ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hCoef : (((γ*(γ-1))⁻¹)^(d+1)) ≤ ‖iteratedDeriv d R 0‖/(d.factorial:ℝ) :=
    (le_div_iff₀ hFact).mpr (by simpa only [mul_comm] using hLower)
  calc
    _ = (2*Real.pi*r^2)*((γ*(γ-1))⁻¹)^(d+1) := by rw [inv_pow,div_eq_mul_inv]
    _ ≤ (2*Real.pi*r^2)*(‖iteratedDeriv d R 0‖/(d.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hCoef (by positivity)
    _ = _ := by ring

/-- Even after integration along the negative contour, a single
second-sine term grows at the scaling of the square lattice model. -/
theorem tendsto_norm_initialLeftSecondSineResidue_atTop (t s : ℝ) :
    Tendsto (fun N : ℕ ↦
      let κ := (t/2)^(1/3:ℝ)
      let n := ⌊t*(N:ℝ)/2⌋.toNat
      let r := Real.exp (t/24-κ*s)*(N:ℝ)^(n+1)
      let F := logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*latticeTheta N) r
      let v (y : ℝ) := ((-(1/4:ℝ)):ℂ)+(y:ℂ)*I
      ‖∫ y : ℝ, F (v y+2)/F (v y)‖) atTop atTop := by
  let κ := (t/2)^(1/3:ℝ)
  let E := Real.exp (t/24-κ*s)
  let n (N : ℕ) := ⌊t*(N:ℝ)/2⌋.toNat
  let r (N : ℕ) := E*(N:ℝ)^(n N+1)
  let γ (N : ℕ) := 2*latticeTheta N
  let v (y : ℝ) := ((-(1/4:ℝ)):ℂ)+(y:ℂ)*I
  have hE : 0 < E := Real.exp_pos _
  have hC : 0 < (2*Real.pi*E^2) := by positivity
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 6)).const_mul_atTop hC)
  filter_upwards [eventually_ge_atTop (6:ℕ)] with N hN
  let u : ℝ := N
  have hu₆ : (6:ℝ) ≤ u := by
    change (6:ℝ) ≤ (N:ℝ)
    exact_mod_cast hN
  have hu : 0 < u := by linarith
  have hS₁ : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
  have hSq : Real.sqrt u*Real.sqrt u = u := Real.mul_self_sqrt hu.le
  have hΓ : 2 ≤ γ N := by unfold γ latticeTheta; linarith
  have hΓ₁ : γ N ≤ 3*Real.sqrt u := by unfold γ latticeTheta; change 2*(Real.sqrt u+1/2) ≤ _; linarith
  have hΓ₂ : γ N-1 = 2*Real.sqrt u := by unfold γ latticeTheta; ring
  have hProd : γ N*(γ N-1) ≤ 6*u := by
    rw [hΓ₂]
    calc
      _ ≤ (3*Real.sqrt u)*(2*Real.sqrt u) := mul_le_mul_of_nonneg_right hΓ₁ (by positivity)
      _ = _ := by nlinarith only [hSq]
  have hPos : 0 < γ N*(γ N-1) := mul_pos (by linarith) (by linarith)
  have hBase : u/6 ≤ u^2/(γ N*(γ N-1)) := by
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 6) hPos]
    nlinarith only [mul_le_mul_of_nonneg_left hProd hu.le]
  have hPower : u/6 ≤ (u^2/(γ N*(γ N-1)))^(n N+1) := by
    have hOne : 1 ≤ u^2/(γ N*(γ N-1)) := (by linarith : 1 ≤ u/6).trans hBase
    exact hBase.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ hOne (Nat.succ_le_succ (Nat.zero_le _))))
  have hR : 0 < r N := mul_pos hE (pow_pos hu _)
  have hNorm := norm_integral_initialLeftSecondSineResidue_ge (n N) hΓ hR
  have hP : (r N)^2 = E^2*(u^2)^(n N+1) := by
    change (E*u^(n N+1))^2 = _
    rw [mul_pow,← pow_mul,Nat.mul_comm (n N+1) 2,pow_mul]
  change (2*Real.pi*E^2)*(u/6) ≤
    ‖∫ y : ℝ, logGammaMellinFactor (fun _ : Fin (n N+1) ↦ 0) (fun _ ↦ γ N) (r N) (v y+2)/
      logGammaMellinFactor (fun _ : Fin (n N+1) ↦ 0) (fun _ ↦ γ N) (r N) (v y)‖
  refine (mul_le_mul_of_nonneg_left hPower hC.le).trans ?_
  calc
    _ = 2*Real.pi*(r N)^2/(γ N*(γ N-1))^(n N+1) := by rw [hP,div_pow]; ring
    _ ≤ _ := hNorm

end HalfSpaceKPZ.Polymer

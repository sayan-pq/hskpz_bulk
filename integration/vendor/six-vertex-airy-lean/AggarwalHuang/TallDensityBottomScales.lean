import AggarwalHuang.DysonBottomLemma425
import AggarwalHuang.TallDensityQuantileGaps
import AggarwalHuang.GibbsChordLinearSeparation

/-!
# Density and the improved bottom increment scale
-/

namespace AggarwalHuang

open Set SixVertexJams.LineEnsemble

noncomputable section

def tallDensityBottomConstant (R : ℝ) : ℝ :=
  (1000000*(6*R+Real.sqrt (3*R)+16))*(4+Real.sqrt (8*R))

theorem tallDensityBottomConstant_pos {R : ℝ} (hR : 1 ≤ R) : 0 < tallDensityBottomConstant R := by
  have h : 0 < R := zero_lt_one.trans_le hR
  unfold tallDensityBottomConstant
  positivity

/-- The dyadic Dyson bound at any time up to twice the elapsed scaled
time. The log argument stays positive throughout the tall rectangle. -/
theorem tallDensityBottomError_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {R β s d : ℝ} (hR : 1 ≤ R) (hβ : 0 ≤ β) (hd : 0 < d) (hd₁ : d ≤ 8)
    (hds : d ≤ s) (hsd : s ≤ 2*d) (hNoise : (Real.log (n:ℝ))^3 ≤ Real.sqrt (k:ℝ)) :
    let ρ := (n:ℝ)/(k:ℝ)
    let q := (k:ℝ)^(1/3:ℝ)
    let r := ρ^(1/4:ℝ)
    let a := 1/(R*r^2*q)
    let M := 4*R*ρ^(2*β/3:ℝ)
    dysonLinearBottomError n a (M*q^2) (s*q) (4*Real.log (n:ℝ)) ≤
      tallDensityBottomConstant R*q^2*
        (Real.sqrt ρ*d*(Real.log (20/d))^2+ρ^(β/3+1/4:ℝ)*Real.sqrt d) := by
  intro ρ q r a M
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hρ : 1 ≤ ρ := (le_div_iff₀ hk₀).mpr (by rw [one_mul]; exact_mod_cast hkn)
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hq : 1 ≤ q := Real.one_le_rpow hk₁ (by norm_num)
  have hr : 1 ≤ r := Real.one_le_rpow hρ (by norm_num)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < s := hd.trans_le hds
  have hq₃ : q^3 = (k:ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast hk₀.le]
    norm_num
  have hr₄ : r^4 = ρ := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hρ₀.le]
    norm_num
  have hr₂ : r^2 = Real.sqrt ρ := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hρ₀.le,Real.sqrt_eq_rpow]
    norm_num
  have hM : 1 ≤ M := by
    have hm₁ : 1 ≤ 4*R := by linarith only [hR]
    exact one_le_mul_of_one_le_of_one_le hm₁ (Real.one_le_rpow hρ (by positivity))
  have hH₀ : 2 ≤ 20/d := (le_div_iff₀ hd).mpr (by linarith only [hd₁])
  have hH : 1+1/s ≤ 20/d := by
    have hS : 1/s ≤ 1/d := one_div_le_one_div_of_le hd hds
    refine (add_le_add_right hS 1).trans ?_
    apply (le_div_iff₀ hd).mpr
    rw [add_mul,one_mul,div_mul_cancel₀ _ hd.ne']
    linarith only [hd₁]
  have hDim : (n:ℝ) = r^4*q^3 := by
    rw [hr₄,hq₃]
    exact (div_mul_cancel₀ _ hk₀.ne').symm
  have hBase := dysonScaledLinearBottomError_le n hR hM hs hH₀ hH hq hr (hk.trans hkn) hDim
  set U := Real.sqrt ρ*d*(Real.log (20/d))^2
  set V := ρ^(β/3+1/4:ℝ)*Real.sqrt d
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have h1 : s*r^2*(Real.log (20/d))^2 ≤ 2*U := by
    rw [hr₂]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsd (Real.sqrt_nonneg ρ)) (sq_nonneg _)).trans_eq ?_
    dsimp only [U]
    ring
  have h2 : Real.sqrt (M*s)*r ≤ Real.sqrt (8*R)*V := by
    have hMs : M*s ≤ M*(2*d) := mul_le_mul_of_nonneg_left hsd ((zero_le_one.trans hM))
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMs) (zero_le_one.trans hr)).trans_eq ?_
    have hD : M*(2*d) = (8*R)*(ρ^(β/3:ℝ))^2*d := by
      change 4*R*ρ^(2*β/3:ℝ)*(2*d) = _
      rw [← Real.rpow_mul_natCast hρ₀.le,show (β/3)*(↑(2:ℕ):ℝ)=2*β/3 by push_cast; ring]
      ring
    rw [hD,Real.sqrt_mul (by positivity : 0 ≤ (8*R)*(ρ^(β/3:ℝ))^2),
      Real.sqrt_mul (by positivity : 0 ≤ (8*R)),Real.sqrt_sq (Real.rpow_nonneg hρ₀.le _)]
    have hRV : ρ^(β/3:ℝ)*r = ρ^(β/3+1/4:ℝ) := (Real.rpow_add hρ₀ ..).symm
    dsimp only [V]
    rw [← hRV]
    ring
  have h3 : Real.sqrt (s/q^3)*(Real.log (n:ℝ))^3 ≤ 2*V := by
    rw [hq₃]
    have hS := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsd hk₀.le)
    have hLog : 0 ≤ (Real.log (n:ℝ))^3 := by
      have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from (by omega : 1 ≤ k).trans hkn)
      exact pow_nonneg (Real.log_nonneg hN) _
    refine (mul_le_mul hS hNoise hLog (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_div (by positivity),div_mul_cancel₀ _ (Real.sqrt_pos_of_pos hk₀).ne']
    have hA : Real.sqrt (2*d) ≤ 2*Real.sqrt d := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg d)
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have hP : 1 ≤ ρ^(β/3+1/4:ℝ) := Real.one_le_rpow hρ (by positivity)
    have h' := mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg d)
    dsimp only [V]
    nlinarith only [hA,h']
  have hAll : s*r^2*(Real.log (20/d))^2+Real.sqrt (M*s)*r+
      Real.sqrt (s/q^3)*(Real.log (n:ℝ))^3 ≤ (4+Real.sqrt (8*R))*(U+V) := by
    calc
      _ ≤ 2*U+Real.sqrt (8*R)*V+2*V := add_le_add (add_le_add h1 h2) h3
      _ ≤ _ := by
        nlinarith only [mul_nonneg (Real.sqrt_nonneg (8*R)) hU,hU,hV]
  change _ ≤ tallDensityBottomConstant R*q^2*(U+V)
  refine hBase.trans ((mul_le_mul_of_nonneg_left hAll (by positivity)).trans_eq ?_)
  unfold tallDensityBottomConstant
  ring

/-- The finite rank padding in the density event can be absorbed in
the permitted initial linear-separation error. -/
theorem tallDensityAt_linearEndpointGap {k N m : ℕ} (hk : 0 < k) (hkm : k ≤ m+1)
    (hmN : m+1 ≤ N) {L t β R : ℝ} (hR : 1 ≤ R) (hβ : 0 ≤ β)
    {X : Ensemble} (hX : X ∈ tallDensityAt k N (m+1) L t β R) (hO : StrictlyOrdered X)
    (hPad : (⌈R*Real.log (N:ℝ)*Real.sqrt ((m+1:ℕ):ℝ)⌉₊:ℝ) ≤
      R*Real.sqrt (((m+1:ℕ):ℝ)/(k:ℝ))*(k:ℝ)) :
    let ρ := ((m+1:ℕ):ℝ)/(k:ℝ)
    let q := onScaleTime k
    let r := ρ^(1/4:ℝ)
    let a := 1/(R*r^2*q)
    let M := 4*R*ρ^(2*β/3:ℝ)
    X ∈ linearEndpointGap m (t*q) a (M*q^2) := by
  intro ρ q r a M j
  let J := ⌈R*Real.log (N:ℝ)*Real.sqrt ((m+1:ℕ):ℝ)⌉₊
  let D := R*Real.sqrt ρ
  let e := R*ρ^(2*β/3:ℝ)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hq : 0 < q := onScaleTime_pos hk
  have hρ : 1 ≤ ρ := (le_div_iff₀ hK).mpr (by rw [one_mul]; exact_mod_cast hkm)
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hD : 0 < D := mul_pos hR₀ (Real.sqrt_pos_of_pos hρ₀)
  have he : 1 ≤ e := one_le_mul_of_one_le_of_one_le hR (Real.one_le_rpow hρ (by positivity))
  have hPad' : (J:ℝ)/(D*(k:ℝ)) ≤ 1 :=
    (div_le_iff₀ (mul_pos hD hK)).mpr (by rw [one_mul]; exact hPad)
  have hj : j.rev.val ≤ m := by have h := j.rev.isLt; omega
  have hG := tallDensityAt_scaled_gap hk hkm hmN hR hX hO hj (Nat.lt_succ_self m)
  have hRev : (m:ℝ)-(j.rev.val:ℝ) = (j.val:ℝ) := by
    have hh : j.rev.val+j.val=m := by simp [Fin.val_rev]; omega
    have hSum : (j.rev.val:ℝ)+(j.val:ℝ)=m := by exact_mod_cast hh
    linarith only [hSum]
  change ((m:ℝ)-(j.rev.val:ℝ)-2*(J:ℝ))/(D*(k:ℝ))-2*e ≤
    X j.rev.val (t*q)/q^2-X m (t*q)/q^2 at hG
  rw [hRev,sub_div,mul_div_assoc,← sub_div] at hG
  have hx := (le_div_iff₀ (sq_pos_of_pos hq)).mp hG
  have hq₃ : q^3 = (k:ℝ) := by
    dsimp only [q,onScaleTime]
    rw [← Real.rpow_mul_natCast hK.le]
    norm_num
  have hr₂ : r^2 = Real.sqrt ρ := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hρ₀.le,Real.sqrt_eq_rpow]
    norm_num
  have hA : ((j.val:ℝ)/(D*(k:ℝ)))*q^2 = a*(j.val:ℝ) := by
    rw [← hq₃]
    dsimp only [D,a]
    rw [hr₂]
    field_simp
  have hAux : 2*((J:ℝ)/(D*(k:ℝ))) ≤ 2*e := by linarith only [hPad',he]
  change a*(j.val:ℝ)-M*q^2 ≤ X j.rev.val (t*q)-X m (t*q)
  rw [sub_mul,sub_mul,hA] at hx
  rw [show M = 4*e by dsimp only [M,e]; ring]
  nlinarith only [hx,mul_le_mul_of_nonneg_right hAux (sq_nonneg q)]

end
end AggarwalHuang

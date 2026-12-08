import AggarwalHuang.TallDensityMeshProbability
import AggarwalHuang.TallDensityMeshModulus

/-!
# The improved Hölder estimate between mesh points
-/

namespace AggarwalHuang

open Filter Set SixVertexJams.LineEnsemble
open scoped Topology

noncomputable section

def tallDensityHolderConstant (R : ℝ) : ℝ := max 100 (tallDensityBottomConstant R+4)

theorem eventually_tallDensity_mesh_rounding (P : ℕ)
    {R β : ℝ} (hR : 1 ≤ R) (hβ : 0 ≤ β) :
    ∀ᶠ k : ℕ in atTop, holderMeshSize k ≤ 1/2 ∧
      ∀ n : ℕ, k ≤ n → n ≤ P*k →
        let ρ := (n:ℝ)/(k:ℝ)
        (tallDensityBottomConstant R+4)*(Real.sqrt ρ*160+ρ^(β/3+1/4:ℝ))*
          Real.sqrt (2*holderMeshSize k) ≤ 1/(k:ℝ) := by
  let e := β/3+1/4
  let C := (tallDensityBottomConstant R+4)*(Real.sqrt (P:ℝ)*160+(P:ℝ)^e)*Real.sqrt 2
  have hAt := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hAt.eventually_ge_atTop C,eventually_ge_atTop (2:ℕ)] with k hkC hk
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk₂ : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₁ : 1 ≤ (k:ℝ) := by linarith only [hk₂]
  have hε : holderMeshSize k ≤ 1/2 := by
    change (k:ℝ)^(-(100:ℝ)) ≤ _
    refine (Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num : (-(100:ℝ)) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one]
    simpa only [one_div] using inv_anti₀ (by norm_num : 0 < (2:ℝ)) hk₂
  refine ⟨hε,?_⟩
  intro n hkn hn
  dsimp only
  let ρ := (n:ℝ)/(k:ℝ)
  have hρ : ρ ≤ (P:ℝ) := (div_le_iff₀ hk₀).mpr (by exact_mod_cast hn)
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hPow : ρ^e ≤ (P:ℝ)^e := Real.rpow_le_rpow hρ₀ hρ (by dsimp only [e]; positivity)
  have hA := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hρ) (by norm_num : 0 ≤ (160:ℝ))
  have hC₀ := tallDensityBottomConstant_pos hR
  have hSqrt : Real.sqrt (2*holderMeshSize k) = Real.sqrt 2*(k:ℝ)^(-(50:ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),holderMeshSize,
      Real.sqrt_eq_rpow ((k:ℝ)^(-(100:ℝ))),
      ← Real.rpow_mul hk₀.le,show (-(100:ℝ))*(1/2) = -50 by norm_num]
  have hPow' : (k:ℝ)*(k:ℝ)^(-(50:ℝ)) = (k:ℝ)^(-(49:ℝ)) := by
    nth_rw 1 [← Real.rpow_one (k:ℝ)]
    rw [← Real.rpow_add hk₀]
    norm_num
  change (tallDensityBottomConstant R+4)*(Real.sqrt ρ*160+ρ^e)*
    Real.sqrt (2*holderMeshSize k) ≤ _
  calc
    _ ≤ (tallDensityBottomConstant R+4)*(Real.sqrt (P:ℝ)*160+(P:ℝ)^e)*
        Real.sqrt (2*holderMeshSize k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hA hPow) (by positivity))
        (Real.sqrt_nonneg _)
    _ = C*(k:ℝ)^(-(50:ℝ)) := by rw [hSqrt]; dsimp only [C]; ring
    _ ≤ (k:ℝ)^(-(49:ℝ)) :=
      (mul_le_mul_of_nonneg_right (show C ≤ (k:ℝ) from hkC) (Real.rpow_nonneg hk₀.le _)).trans_eq hPow'
    _ ≤ _ := by
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num)

private theorem tallDensityLogModulus_le_larger {R x : ℝ} (hR : 100 ≤ R) (hx : 0 ≤ x) (hx' : x ≤ 8) :
    tallDensityLogModulus x ≤ x*(Real.log (R/x))^2 := by
  rcases hx.eq_or_lt with h₀ | hx
  · simp [← h₀,tallDensityLogModulus]
  have h0 : 0 < 100/x := div_pos (by norm_num) hx
  have h1 : 1 ≤ 100/x := (le_div_iff₀ hx).mpr (by norm_num; linarith only [hx'])
  have h := Real.log_le_log h0 (div_le_div_of_nonneg_right hR hx.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h1) h _) hx.le

private theorem sqrt_add_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The rounded mesh estimate and the coarse path Hölder bound imply
the continuous-window second Hölder estimate. -/
theorem tallSecondHolder_of_density_mesh_and_coarse
    {k n N : ℕ} (hk : 0 < k) (hnN : n ≤ N)
    {L A β R S : ℝ} (hL : 1 ≤ L) (hS : 4 ≤ S) (hR : 1 ≤ R) (hA : A ∈ Icc (0:ℝ) 4)
    (hε : holderMeshSize k ≤ 1/2)
    (hRound : ∀ j : ℕ, k ≤ j → j ≤ N →
      let ρ := (j:ℝ)/(k:ℝ)
      (tallDensityBottomConstant R+4)*(Real.sqrt ρ*160+ρ^(β/3+1/4:ℝ))*
        Real.sqrt (2*holderMeshSize k) ≤ 1/(k:ℝ))
    (hCoarseErr : 2*(k:ℝ)^5*(holderMeshSize k*onScaleTime k)^(1/3:ℝ) ≤ onScaleTime k^2/(k:ℝ))
    {X : Ensemble} (hMesh : X ∈ tallDensityMeshEvent k n L A β R S)
    (hCoarse : X ∈ tallCoarseHolderEvent k N A)
    {i : ℕ} (hi : i < n) (hI : L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ)+1)
    {s t : ℝ} (hs : s ∈ Icc (-A) A) (ht : t ∈ Icc (-A) A) :
    |X i (t*onScaleTime k)-X i (s*onScaleTime k)| ≤
      onScaleTime k^2*tallSecondHolderBound k i (β/2+3/8) (tallDensityHolderConstant R) 1 (t-s) := by
  let T := onScaleTime k
  let ε := holderMeshSize k
  let x := s*T
  let y := t*T
  let d := |t-s|
  let ρ := ((i+1:ℕ):ℝ)/(k:ℝ)
  let r := ρ^(β/3+1/4:ℝ)
  let C := tallDensityBottomConstant R+4
  let D := tallDensityHolderConstant R
  have hT : 0 < T := onScaleTime_pos hk
  have hε₀ : 0 < ε := holderMeshSize_pos hk
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hρ _
  have hC : 0 ≤ C := by dsimp only [C]; linarith only [tallDensityBottomConstant_pos hR]
  have hD : 100 ≤ D := le_max_left _ _
  have hCD : C ≤ D := le_max_right _ _
  have hkI : k ≤ i+1 := by
    have hS₀ : 0 ≤ S := by linarith only [hS]
    have hχ : 0 ≤ tallRectangleChi := by unfold tallRectangleChi; positivity
    have hP := Real.one_le_rpow hL (show 0 ≤ 3*S*tallRectangleChi/2 by positivity)
    have h := (mul_le_mul_of_nonneg_right hP hK.le).trans hI
    rw [one_mul] at h
    exact_mod_cast h
  have hx : x ∈ onScaleInterval k A :=
    ⟨mul_le_mul_of_nonneg_right hs.1 hT.le,mul_le_mul_of_nonneg_right hs.2 hT.le⟩
  have hy : y ∈ onScaleInterval k A :=
    ⟨mul_le_mul_of_nonneg_right ht.1 hT.le,mul_le_mul_of_nonneg_right ht.2 hT.le⟩
  obtain ⟨p,hp,hpx⟩ := exists_meshPoint_near hε₀ hk (interval_abs_le hx)
  obtain ⟨q,hq,hqy⟩ := exists_meshPoint_near hε₀ hk (interval_abs_le hy)
  let u := meshPoint ε k p
  let v := meshPoint ε k q
  let l := (p:ℝ)*ε
  let m := (q:ℝ)*ε
  let d' := |m-l|
  have hu : u = l*T := (mul_assoc ..).symm
  have hv : v = m*T := (mul_assoc ..).symm
  have hSround : |s-l| ≤ ε := by
    change |s*T-u| ≤ ε*T at hpx
    rw [hu,← sub_mul,abs_mul,abs_of_pos hT] at hpx
    exact le_of_mul_le_mul_right hpx hT
  have hTround : |t-m| ≤ ε := by
    change |t*T-v| ≤ ε*T at hqy
    rw [hv,← sub_mul,abs_mul,abs_of_pos hT] at hqy
    exact le_of_mul_le_mul_right hqy hT
  have hLd : d' ≤ d+2*ε := by
    dsimp only [d',d]
    rw [show m-l = (m-t)+(t-s)+(s-l) by ring]
    have h := (abs_add_le ((m-t)+(t-s)) (s-l)).trans
      (add_le_add_left (abs_add_le (m-t) (t-s)) _)
    rw [abs_sub_comm m t] at h
    linarith only [h,hSround,hTround]
  have hL₁ : l ∈ Icc (-A) A := tallDensityMeshPoint_scaled_mem hk hp
  have hM₁ : m ∈ Icc (-A) A := tallDensityMeshPoint_scaled_mem hk hq
  have hd : d ≤ 8 := abs_le.mpr ⟨by linarith only [ht.1,hs.2,hA.2],by linarith only [ht.2,hs.1,hA.2]⟩
  have hd' : d' ≤ 8 := abs_le.mpr ⟨by linarith only [hM₁.1,hL₁.2,hA.2],by linarith only [hM₁.2,hL₁.1,hA.2]⟩
  have hSmall : d+2*ε < 10 := by linarith only [hd,hε]
  have hG := tallDensityLogModulus_rounding (abs_nonneg (t-s)) (by positivity : 0 ≤ 2*ε)
    (abs_nonneg (m-l)) hLd hSmall
  have hSmall₁ : 2*ε < 10 := by linarith only [hε]
  have hLog := (tallDensity_log20_le_modulus (abs_nonneg (m-l)) hd').trans
    (hG.trans (add_le_add_right (tallDensityLogModulus_le_sqrt (by positivity) hSmall₁) _))
  have hSqrt : Real.sqrt d' ≤ Real.sqrt d+Real.sqrt (2*ε) :=
    (Real.sqrt_le_sqrt hLd).trans (sqrt_add_upper (abs_nonneg _) (by positivity))
  have hPoly : tallDensityBottomAllowance k (i+1) β d' ≤
      (Real.sqrt ρ*tallDensityLogModulus d+r*Real.sqrt d)+
        (Real.sqrt ρ*160+r)*Real.sqrt (2*ε) := by
    let g := tallDensityLogModulus d
    change Real.sqrt ρ*d'*(Real.log (20/d'))^2+r*Real.sqrt d' ≤ _
    have hLog' := mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg ρ)
    have hSqrt' := mul_le_mul_of_nonneg_left hSqrt hr
    nlinarith only [hLog',hSqrt']
  have hForward := hMesh i hi hI p hp q hq
  have hBackward := hMesh i hi hI q hq p hp
  change -C*T^2*tallDensityBottomAllowance k (i+1) β d' ≤ X i v-X i u at hForward
  change -C*T^2*tallDensityBottomAllowance k (i+1) β |l-m| ≤ X i u-X i v at hBackward
  rw [abs_sub_comm l m] at hBackward
  have hPair : |X i v-X i u| ≤ C*T^2*tallDensityBottomAllowance k (i+1) β d' :=
    abs_le.mpr ⟨by linarith only [hForward],by linarith only [hBackward]⟩
  have hCo (z w : ℝ) (hz : z ∈ onScaleInterval k A) (hw : w ∈ onScaleInterval k A)
      (hzw : |z-w| ≤ ε*T) : |X i z-X i w| ≤ (k:ℝ)^5*(ε*T)^(1/3:ℝ) :=
    (tallCoarseHolderEvent_abs hCoarse (hi.trans_le hnN) hw hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzw (by norm_num)) (by positivity))
  have hX := hCo x u hx (holderMeshPoint_mem hk hp) hpx
  have hY := hCo y v hy (holderMeshPoint_mem hk hq) hqy
  have hTri : |X i y-X i x| ≤ |X i y-X i v|+|X i v-X i u|+|X i x-X i u| := by
    rw [show X i y-X i x = (X i y-X i v)+(X i v-X i u)-(X i x-X i u) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hRest := hRound (i+1) hkI ((Nat.succ_le_of_lt hi).trans hnN)
  change C*(Real.sqrt ρ*160+r)*Real.sqrt (2*ε) ≤ 1/(k:ℝ) at hRest
  have hG' := tallDensityLogModulus_le_larger hD (abs_nonneg (t-s)) hd
  have hFine : C*(Real.sqrt ρ*tallDensityLogModulus d+r*Real.sqrt d) ≤
      D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d) := by
    refine (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hG' (Real.sqrt_nonneg ρ)) _) hC).trans ?_
    rw [← mul_assoc (Real.sqrt ρ)]
    exact mul_le_mul_of_nonneg_right hCD (by positivity)
  have hMain : |X i y-X i x| ≤
      T^2*(D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d)+2/(k:ℝ)) := by
    have hPoly' := mul_le_mul_of_nonneg_left hPoly (mul_nonneg hC (sq_nonneg T))
    have hF' := mul_le_mul_of_nonneg_left hFine (sq_nonneg T)
    have hR' := mul_le_mul_of_nonneg_left hRest (sq_nonneg T)
    change 2*(k:ℝ)^5*(ε*T)^(1/3:ℝ) ≤ T^2/(k:ℝ) at hCoarseErr
    rw [show T^2*(D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d)+2/(k:ℝ)) =
      T^2*(D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d))+
        T^2*(1/(k:ℝ))+T^2/(k:ℝ) by ring]
    nlinarith only [hX,hY,hPair,hTri,hPoly',hF',hR',hCoarseErr]
  have hP := (div_le_div_of_nonneg_right (show (2:ℝ) ≤ D by linarith only [hD]) hK.le)
  refine hMain.trans ?_
  unfold tallSecondHolderBound
  rw [show (2*(β/2+3/8)/3:ℝ)=β/3+1/4 by ring,Real.rpow_neg_one]
  have hCast : ((i:ℝ)+1)/(k:ℝ) = ρ := by simp only [ρ,Nat.cast_add,Nat.cast_one]
  simp only [hCast]
  change T^2*(D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d)+2/(k:ℝ)) ≤
    T^2*(D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d+(k:ℝ)⁻¹))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
  rw [show D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d+(k:ℝ)⁻¹) =
    D*(Real.sqrt ρ*d*(Real.log (D/d))^2+r*Real.sqrt d)+D/(k:ℝ) by ring]
  exact add_le_add_right hP _

end
end AggarwalHuang

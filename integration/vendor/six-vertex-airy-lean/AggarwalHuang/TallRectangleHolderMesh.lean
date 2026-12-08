import AggarwalHuang.TallRectangleHolderPointwise
import AggarwalHuang.TallRectangleCoarseHolder
import AggarwalHuang.TallRectangleHolderIteration

/-!
# From the two-point estimate to the first Hölder event

A polynomial-sized mesh gives the sharp increment bound. The coarse
one-third Hölder estimate controls the interpolation error below the
padding allowed by Definition 12.7.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

def holderMeshSize (k : ℕ) : ℝ := (k:ℝ)^(-(100:ℝ))

theorem holderMeshSize_pos {k : ℕ} (hk : 0 < k) : 0 < holderMeshSize k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) _

private def physicalHolderAllowance (k i : ℕ) (L d : ℝ) : ℝ :=
  (L^tallRectangleChi/2)*onScaleTime (max (i+1) k)*d+
    (63/16)*Real.sqrt ((max (i+1) k:ℕ)*d)+(k:ℝ)^(-(2:ℝ))

/-- All pairs from the mesh satisfy the pointwise bound. -/
def tallMeshHolderEvent (k N : ℕ) (L A : ℝ) : Set Ensemble :=
  {X | ∀ i < N, ∀ p ∈ meshIndices (holderMeshSize k) A, ∀ q ∈ meshIndices (holderMeshSize k) A,
    |X i (meshPoint (holderMeshSize k) k q)-X i (meshPoint (holderMeshSize k) k p)| ≤
      physicalHolderAllowance k i L |meshPoint (holderMeshSize k) k q-meshPoint (holderMeshSize k) k p|}

theorem holderMeshPoint_mem {k : ℕ} (hk : 0 < k) {A : ℝ} {p : ℤ}
    (hp : p ∈ meshIndices (holderMeshSize k) A) :
    meshPoint (holderMeshSize k) k p ∈ onScaleInterval k A := by
  have he := (mem_parabolicMesh (holderMeshSize_pos hk) hk _).mp ⟨p,hp,rfl⟩
  change -A*onScaleTime k ≤ _ ∧ _ ≤ A*onScaleTime k
  have h := abs_le.mp he.1
  exact ⟨by linarith only [h.1],h.2⟩

theorem holderMesh_card_le {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : A ∈ Icc (0:ℝ) 4) :
    ((meshIndices (holderMeshSize k) A).card:ℝ) ≤ 9*(k:ℝ)^100 := by
  let ε := holderMeshSize k
  have hε := holderMeshSize_pos hk
  have hF : 0 ≤ ⌊A/ε⌋ := Int.floor_nonneg.mpr (div_nonneg hA.1 hε.le)
  have hcard := Int.card_Icc_of_le (a := -⌊A/ε⌋) (b := ⌊A/ε⌋) (by omega)
  have hcast := congrArg (fun z : ℤ => (z:ℝ)) hcard
  push_cast at hcast
  have hCount : ((meshIndices ε A).card:ℝ) ≤ 2*(A/ε)+1 := by
    change ((Finset.Icc (-⌊A/ε⌋) ⌊A/ε⌋).card:ℝ) ≤ _
    linarith only [hcast,Int.floor_le (A/ε)]
  have hInv : ε⁻¹ = (k:ℝ)^100 := by
    dsimp only [ε,holderMeshSize]
    rw [Real.rpow_neg (Nat.cast_nonneg _),inv_inv,
      show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hk₁ : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hP : 1 ≤ (k:ℝ)^100 := one_le_pow₀ hk₁
  have hB : 2*(A/ε)+1 ≤ 9*(k:ℝ)^100 := by
    rw [div_eq_mul_inv,hInv]
    nlinarith only [mul_le_mul_of_nonneg_right hA.2 (pow_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) 100),hP]
  exact hCount.trans hB

private theorem measure_tallMeshHolder_failure {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {k P : ℕ} (hk : 0 < k) (hP : 0 < P)
    {B L A : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hLarge : 192*B^3 ≤ L^(tallRectangleChi/2:ℝ))
    (hA : A ∈ Icc (0:ℝ) 4) :
    μ ((boundaryTallRectangleEvent (P*k) k 4 B L ∩ completeTallRectangleEvent (P*k) k 4 (192*B^3) L) \
        tallMeshHolderEvent k (P*k) L A) ≤
      ENNReal.ofReal (648*(P:ℝ)*(k:ℝ)^201*Real.exp (-(k:ℝ))) := by
  let N := P*k
  let E := boundaryTallRectangleEvent N k 4 B L ∩ completeTallRectangleEvent N k 4 (192*B^3) L
  let D := meshIndices (holderMeshSize k) A
  let I := Fin N × {j : ℤ // j ∈ D} × {j : ℤ // j ∈ D}
  let F (j : I) : Set Ensemble :=
    let s := meshPoint (holderMeshSize k) k j.2.1.val
    let t := meshPoint (holderMeshSize k) k j.2.2.val
    E ∩ {X | physicalHolderAllowance k j.1.val L |t-s| < |X j.1.val t-X j.1.val s|}
  have hEach (j : I) : μ (F j) ≤ ENNReal.ofReal (8*Real.exp (-(k:ℝ))) := by
    let i := j.1.val
    let n := max (i+1) k
    let s := meshPoint (holderMeshSize k) k j.2.1.val
    let t := meshPoint (holderMeshSize k) k j.2.2.val
    let Q := physicalHolderAllowance k i L |t-s|
    let e := (k:ℝ)^(-(2:ℝ))
    have he : 0 < e := Real.rpow_pos_of_pos (by exact_mod_cast hk) _
    have hs₀ := holderMeshPoint_mem hk j.2.1.prop
    have ht₀ := holderMeshPoint_mem hk j.2.2.prop
    have htMono : onScaleInterval k A ⊆ onScaleInterval k 4 := by
      intro z hz
      have hh := mul_le_mul_of_nonneg_right hA.2 (onScaleTime_pos hk).le
      exact ⟨by linarith only [hz.1,hh],hz.2.trans hh⟩
    have hs : s ∈ onScaleInterval k 4 := htMono hs₀
    have ht : t ∈ onScaleInterval k 4 := htMono ht₀
    let F₁ := E ∩ {X | X i t-X i s ≤ -Q}
    let F₂ := E ∩ {X | X i s-X i t ≤ -Q}
    have h₁ : μ F₁ ≤ ENNReal.ofReal (4*Real.exp (-(n:ℝ))) := by
      have h := tallRectangle_downwardIncrement_of_completed hG hk
        (Nat.le_mul_of_pos_left _ hP) j.1.isLt hB hL hLarge hs ht he
      refine (measure_mono ?_).trans h
      rintro X ⟨hX,hq⟩
      refine ⟨hX,?_⟩
      change X i t-X i s ≤ -Q at hq
      simp only [Q,physicalHolderAllowance] at hq
      change X i t-X i s ≤ -(L^tallRectangleChi/2)*onScaleTime n*|t-s|-
        (63/16)*Real.sqrt ((n:ℝ)*|t-s|)-e
      linarith only [hq]
    have h₂ : μ F₂ ≤ ENNReal.ofReal (4*Real.exp (-(n:ℝ))) := by
      have h := tallRectangle_downwardIncrement_of_completed hG hk
        (Nat.le_mul_of_pos_left _ hP) j.1.isLt hB hL hLarge ht hs he
      refine (measure_mono ?_).trans h
      rintro X ⟨hX,hq⟩
      refine ⟨hX,?_⟩
      change X i s-X i t ≤ -Q at hq
      simp only [Q,physicalHolderAllowance] at hq
      change X i s-X i t ≤ -(L^tallRectangleChi/2)*onScaleTime n*|s-t|-
        (63/16)*Real.sqrt ((n:ℝ)*|s-t|)-e
      rw [abs_sub_comm s t]
      linarith only [hq]
    have hSub : F j ⊆ F₁ ∪ F₂ := by
      rintro X ⟨hX,hBad⟩
      change Q < |X i t-X i s| at hBad
      rcases lt_abs.mp hBad with h | h
      · exact Or.inr ⟨hX,by change X i s-X i t ≤ -Q; linarith only [h]⟩
      · exact Or.inl ⟨hX,by change X i t-X i s ≤ -Q; linarith only [h]⟩
    refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hkn : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_max_right (i+1) k)
    have hE := Real.exp_le_exp.mpr (neg_le_neg hkn)
    linarith only [hE]
  have hSub : E \ tallMeshHolderEvent k N L A ⊆ ⋃ j : I, F j := by
    rintro X ⟨hX,hBad⟩
    change ¬ ∀ i < N, ∀ p ∈ D, ∀ q ∈ D,
      |X i (meshPoint (holderMeshSize k) k q)-X i (meshPoint (holderMeshSize k) k p)| ≤ _ at hBad
    push_neg at hBad
    obtain ⟨i,hi,p,hp,q,hq,hBad⟩ := hBad
    exact mem_iUnion.mpr ⟨(⟨i,hi⟩,⟨p,hp⟩,⟨q,hq⟩),hX,hBad⟩
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ F).trans
    ((Finset.sum_le_sum fun j _ => hEach j).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hD := holderMesh_card_le hk hA
  have hCard : (Fintype.card I:ℝ) ≤ 81*(P:ℝ)*(k:ℝ)^201 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,N]
    have h := mul_le_mul hD hD (Nat.cast_nonneg _) (by positivity : 0 ≤ 9*(k:ℝ)^100)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [show (201:ℕ)=100+100+1 by decide,pow_add,pow_add,pow_one]
    ring
  exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

theorem eventually_holderMesh_rounding {P : ℕ} (hP : 0 < P) {L : ℝ} (hL₀ : 0 ≤ L) :
    ∀ᶠ k : ℕ in atTop, ∀ i < P*k,
      let H := holderMeshSize k*onScaleTime k
      let n := max (i+1) k
      (L^tallRectangleChi/2)*onScaleTime n*(2*H)+(63/16)*Real.sqrt (2*(n:ℝ)*H)+
        (k:ℝ)^(-(2:ℝ))+2*(k:ℝ)^5*H^(1/3:ℝ) ≤ onScaleTime k^2/(k:ℝ) := by
  let C := L^tallRectangleChi*(P:ℝ)+4*Real.sqrt (2*(P:ℝ))+3
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hCast.eventually_ge_atTop C,eventually_gt_atTop (0:ℕ)] with k hkC hk
  intro i hi
  dsimp only
  let H := holderMeshSize k*onScaleTime k
  let n := max (i+1) k
  let K : ℝ := k
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast hk
  have hK₁ : 1 ≤ K := by dsimp only [K]; exact_mod_cast hk
  have hPow (x : ℝ) : K*K^x = K^(1+x) := by rw [Real.rpow_add hK,Real.rpow_one]
  have hH : 0 ≤ H := mul_nonneg (holderMeshSize_pos hk).le (onScaleTime_pos hk).le
  have hH' : H ≤ K^(-(99:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (onScaleTime_le_natCast k) (holderMeshSize_pos hk).le).trans_eq ?_
    change K^(-(100:ℝ))*K = _
    rw [mul_comm,hPow,show (1:ℝ)+(-100) = -99 by norm_num]
  have hn : n ≤ P*k := max_le (Nat.succ_le_of_lt hi) (Nat.le_mul_of_pos_left _ hP)
  have hnR : (n:ℝ) ≤ (P:ℝ)*K := by dsimp only [K]; exact_mod_cast hn
  have hU : onScaleTime n ≤ (P:ℝ)*K := (onScaleTime_le_natCast n).trans hnR
  have hMono (r : ℝ) (hr : r ≤ -2) : K^r ≤ K^(-(2:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hK₁ hr
  have hDrift : (L^tallRectangleChi/2)*onScaleTime n*(2*H) ≤ L^tallRectangleChi*(P:ℝ)*K^(-(2:ℝ)) := by
    have hL : 0 ≤ L^tallRectangleChi := Real.rpow_nonneg hL₀ _
    calc
      _ = L^tallRectangleChi*(onScaleTime n*H) := by ring
      _ ≤ L^tallRectangleChi*((P:ℝ)*K*K^(-(99:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hU hH' hH (by positivity)) hL
      _ = L^tallRectangleChi*(P:ℝ)*K^(-(98:ℝ)) := by
        rw [mul_assoc (P:ℝ) K,show K*K^(-(99:ℝ)) = K^(-(98:ℝ)) by
          rw [hPow,show (1:ℝ)+(-99) = -98 by norm_num]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hMono _ (by norm_num)) (by positivity)
  have hSqrt : Real.sqrt (2*(n:ℝ)*H) ≤ Real.sqrt (2*(P:ℝ))*K^(-(2:ℝ)) := calc
    _ ≤ Real.sqrt (2*((P:ℝ)*K)*K^(-(99:ℝ))) :=
      Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hnR (by norm_num))
        hH' hH (by positivity))
    _ = Real.sqrt (2*(P:ℝ))*K^(-(49:ℝ)) := by
      rw [show 2*((P:ℝ)*K)*K^(-(99:ℝ)) = (2*(P:ℝ))*(K*K^(-(99:ℝ))) by ring,
        show K*K^(-(99:ℝ)) = K^(-(98:ℝ)) by
          rw [hPow,show (1:ℝ)+(-99) = -98 by norm_num],
        Real.sqrt_mul (by positivity : 0 ≤ 2*(P:ℝ)),Real.sqrt_eq_rpow (K^(-(98:ℝ))),
        ← Real.rpow_mul hK.le,show (-(98:ℝ))*(1/2) = -49 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hMono _ (by norm_num)) (Real.sqrt_nonneg _)
  have hCoarse : 2*K^5*H^(1/3:ℝ) ≤ 2*K^(-(2:ℝ)) := calc
    _ ≤ 2*K^5*(K^(-(99:ℝ)))^(1/3:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH hH' (by norm_num)) (by positivity)
    _ = 2*K^(-(28:ℝ)) := by
      rw [← Real.rpow_mul hK.le,show (-(99:ℝ))*(1/3) = -33 by norm_num,
        mul_assoc,← Real.rpow_natCast,← Real.rpow_add hK]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (hMono _ (by norm_num)) (by norm_num)
  have hExtra : (63/16)*Real.sqrt (2*(n:ℝ)*H) ≤
      4*(Real.sqrt (2*(P:ℝ))*K^(-(2:ℝ))) :=
    mul_le_mul (by norm_num : (63/16:ℝ) ≤ 4) hSqrt (by positivity) (by positivity)
  have hScale : K^(-(1:ℝ)) ≤ onScaleTime k^2/K := by
    rw [Real.rpow_neg_one,← one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (one_le_onScaleTime hk)) hK.le
  calc
    _ ≤ C*K^(-(2:ℝ)) := by dsimp only [C]; nlinarith only [hDrift,hExtra,hCoarse]
    _ ≤ K^(-(1:ℝ)) := by
      refine (mul_le_mul_of_nonneg_right (show C ≤ K from hkC) (Real.rpow_nonneg hK.le _)).trans_eq ?_
      rw [hPow,show (1:ℝ)+(-2) = -1 by norm_num]
    _ ≤ _ := hScale

private theorem tallFirstHolderPhysical_eq {k : ℕ} (hk : 0 < k) (i : ℕ) (L u : ℝ) :
    onScaleTime k^2*tallFirstHolderBound k i L 1 u =
      L^tallRectangleChi*onScaleTime (max (i+1) k)*|u*onScaleTime k|+
        4*Real.sqrt ((max (i+1) k:ℕ)*|u*onScaleTime k|)+onScaleTime k^2/(k:ℝ) := by
  let T := onScaleTime k
  let n := max (i+1) k
  let r := (n:ℝ)/(k:ℝ)
  have hT : 0 < T := onScaleTime_pos hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hR : r^(1/3:ℝ) = onScaleTime n/T := by
    dsimp only [r,T,onScaleTime]
    exact Real.div_rpow (Nat.cast_nonneg _) hk'.le _
  have hScale : Real.sqrt T*Real.sqrt (k:ℝ) = T^2 := by
    have hC : T^3 = (k:ℝ) := by
      dsimp only [T,onScaleTime]
      rw [← Real.rpow_natCast,← Real.rpow_mul hk'.le]
      norm_num
    rw [← Real.sqrt_mul hT.le,← hC,show T*T^3=(T^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have hBrown : T^2*Real.sqrt r*Real.sqrt |u| = Real.sqrt ((n:ℝ)*|u*T|) := by
    rw [abs_mul,abs_of_pos hT,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (abs_nonneg _),
      show r = (n:ℝ)/(k:ℝ) from rfl,Real.sqrt_div (Nat.cast_nonneg _),← hScale]
    field_simp [(Real.sqrt_pos_of_pos hk').ne']
  simp only [tallFirstHolderBound,abs_mul,abs_of_pos (onScaleTime_pos hk),Real.rpow_neg_one]
  change T^2*(L^tallRectangleChi*r^(1/3:ℝ)*|u|+4*Real.sqrt r*Real.sqrt |u|+(k:ℝ)⁻¹) =
    L^tallRectangleChi*onScaleTime n*(|u| *T)+4*Real.sqrt ((n:ℝ)*(|u| *T))+T^2/(k:ℝ)
  have hBrown' : T^2*Real.sqrt r*Real.sqrt |u| = Real.sqrt ((n:ℝ)*(|u| *T)) := by
    simpa only [abs_mul,abs_of_pos hT] using hBrown
  rw [hR,← hBrown',div_eq_mul_inv]
  field_simp [hT.ne']

private theorem tallFirstHolder_of_mesh_and_coarse
    {k N : ℕ} (hk : 0 < k) {A L : ℝ} (hL : 0 ≤ L)
    (hRounding : ∀ i < N,
      let H := holderMeshSize k*onScaleTime k
      let n := max (i+1) k
      (L^tallRectangleChi/2)*onScaleTime n*(2*H)+(63/16)*Real.sqrt (2*(n:ℝ)*H)+
        (k:ℝ)^(-(2:ℝ))+2*(k:ℝ)^5*H^(1/3:ℝ) ≤ onScaleTime k^2/(k:ℝ))
    {X : Ensemble} (hMesh : X ∈ tallMeshHolderEvent k N L A) (hCoarse : X ∈ tallCoarseHolderEvent k N A) :
    X ∈ tallFirstHolderEvent k N L 1 A := by
  intro i hi s hs t ht
  let T := onScaleTime k
  let H := holderMeshSize k*T
  let n := max (i+1) k
  let x := s*T
  let y := t*T
  let d := |y-x|
  let a := (L^tallRectangleChi/2)*onScaleTime n
  let b : ℝ := 63/16
  have hT : 0 < T := onScaleTime_pos hk
  have hH : 0 ≤ H := mul_nonneg (holderMeshSize_pos hk).le hT.le
  have ha : 0 ≤ a := mul_nonneg (div_nonneg (Real.rpow_nonneg hL _) (by norm_num))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hx : x ∈ onScaleInterval k A :=
    ⟨mul_le_mul_of_nonneg_right hs.1 hT.le,mul_le_mul_of_nonneg_right hs.2 hT.le⟩
  have hy : y ∈ onScaleInterval k A :=
    ⟨mul_le_mul_of_nonneg_right ht.1 hT.le,mul_le_mul_of_nonneg_right ht.2 hT.le⟩
  obtain ⟨p,hp,hpx⟩ := exists_meshPoint_near (holderMeshSize_pos hk) hk (interval_abs_le hx)
  obtain ⟨q,hq,hqy⟩ := exists_meshPoint_near (holderMeshSize_pos hk) hk (interval_abs_le hy)
  let u := meshPoint (holderMeshSize k) k p
  let v := meshPoint (holderMeshSize k) k q
  have hLength : |v-u| ≤ d+2*H := by
    rw [show v-u = (v-y)+(y-x)+(x-u) by ring]
    have h := (abs_add_le ((v-y)+(y-x)) (x-u)).trans
      (add_le_add_left (abs_add_le (v-y) (y-x)) _)
    rw [abs_sub_comm v y] at h
    change |x-u| ≤ H at hpx
    change |y-v| ≤ H at hqy
    linarith only [h,hpx,hqy]
  have hCo (z w : ℝ) (hz : z ∈ onScaleInterval k A) (hw : w ∈ onScaleInterval k A)
      (hzw : |z-w| ≤ H) : |X i z-X i w| ≤ (k:ℝ)^5*H^(1/3:ℝ) :=
    (tallCoarseHolderEvent_abs hCoarse hi hw hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzw (by norm_num)) (by positivity))
  have hX := hCo x u hx (holderMeshPoint_mem hk hp) hpx
  have hY := hCo y v hy (holderMeshPoint_mem hk hq) hqy
  have hD₁ := mul_le_mul_of_nonneg_left hLength ha
  have hD₂ : Real.sqrt ((n:ℝ)*|v-u|) ≤ Real.sqrt ((n:ℝ)*d)+Real.sqrt (2*(n:ℝ)*H) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLength (Nat.cast_nonneg _))).trans ?_
    rw [show (n:ℝ)*(d+2*H) = (n:ℝ)*d+2*(n:ℝ)*H by ring]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hd : 0 ≤ (n:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hN : 0 ≤ 2*(n:ℝ)*H := by positivity
    nlinarith only [Real.sq_sqrt hd,Real.sq_sqrt hN,
      mul_nonneg (Real.sqrt_nonneg ((n:ℝ)*d)) (Real.sqrt_nonneg (2*(n:ℝ)*H))]
  have hPair := hMesh i hi p hp q hq
  change |X i v-X i u| ≤ a*|v-u|+b*Real.sqrt ((n:ℝ)*|v-u|)+(k:ℝ)^(-(2:ℝ)) at hPair
  have hTri : |X i y-X i x| ≤ |X i y-X i v|+|X i v-X i u|+|X i x-X i u| := by
    rw [show X i y-X i x = (X i y-X i v)+(X i v-X i u)-(X i x-X i u) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hR := hRounding i hi
  change a*(2*H)+b*Real.sqrt (2*(n:ℝ)*H)+(k:ℝ)^(-(2:ℝ))+
    2*(k:ℝ)^5*H^(1/3:ℝ) ≤ T^2/(k:ℝ) at hR
  have hB : |X i y-X i x| ≤ a*d+b*Real.sqrt ((n:ℝ)*d)+T^2/(k:ℝ) := by
    dsimp only [b] at *
    linarith only [hX,hY,hD₁,hD₂,hPair,hTri,hR]
  have he : (t-s)*T = y-x := by dsimp only [x,y]; ring
  rw [tallFirstHolderPhysical_eq hk i L (t-s),he]
  change |X i y-X i x| ≤ L^tallRectangleChi*onScaleTime n*d+
    4*Real.sqrt ((n:ℝ)*d)+T^2/(k:ℝ)
  have hA' : 0 ≤ a*d := mul_nonneg ha (abs_nonneg _)
  have hS : 0 ≤ Real.sqrt ((n:ℝ)*d) := Real.sqrt_nonneg _
  rw [show L^tallRectangleChi*onScaleTime n = 2*a by dsimp only [a]; ring]
  dsimp only [b] at hB
  nlinarith only [hA',hS,hB]

theorem eventually_log_squared_le_half_rank :
    ∀ᶠ k : ℕ in atTop, (Real.log (k:ℝ))^2 ≤ (k:ℝ)/2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with k hk
  change ‖(Real.log (k:ℝ))^(2:ℝ)‖ ≤ (1/2)*‖(k:ℝ)^(1:ℝ)‖ at hk
  rw [Real.rpow_two,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hk
  linarith only [hk]

private theorem eventually_mesh_exponential_rate (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, 648*(P:ℝ)*(k:ℝ)^201*Real.exp (-(k:ℝ)) ≤
      Real.exp (-(Real.log (k:ℝ))^2) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 201 (1/2) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (648*(P:ℝ))
  simp only [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one,eventually_log_squared_le_half_rank] with k hk hLog
  change (648*(P:ℝ))*((k:ℝ)^(201:ℝ)*Real.exp (-(1/2)*(k:ℝ))) ≤ 1 at hk
  rw [show (201:ℝ) = ((201:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hk
  calc
    _ = ((648*(P:ℝ))*((k:ℝ)^201*Real.exp (-(1/2)*(k:ℝ)))) * Real.exp (-(1/2)*(k:ℝ)) := by
      rw [show Real.exp (-(k:ℝ)) =
        Real.exp (-(1/2)*(k:ℝ))*Real.exp (-(1/2)*(k:ℝ)) by
          rw [← Real.exp_add]
          congr 1
          ring]
      ring
    _ ≤ Real.exp (-(1/2)*(k:ℝ)) := (mul_le_mul_of_nonneg_right hk (Real.exp_nonneg _)).trans_eq (one_mul _)
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hLog])

/-- Lemma 14.1 at the initial aspect and time window of the six-step
Hölder induction. The fixed-aspect estimates pay for the full mesh. -/
theorem hasTallFirstHolderEstimate_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    HasTallFirstHolderEstimate μ := by
  intro B hB
  let F (q k : ℕ) := completeTallRectangleEvent ((tallExactAspectRoot q)^3*k) k 4 (192*B^3) (tallExactAspect q)
  let G (q k : ℕ) := tallFirstHolderEvent k ((tallExactAspectRoot q)^3*k) (tallExactAspect q) 1 (tallHolderTime 0)
  apply tallHolderRate_of_relative (F := F) (G := G)
  · obtain ⟨C,hC,c,hc,h⟩ := eventually_tallRectangle_fullLocation_of_Airy hG hA hAG
    exact ⟨2,one_lt_two,C,hC,c,hc,fun q hq _ =>
      (h ((tallExactAspectRoot q)^3) (pow_pos (tallExactAspectRoot_pos hq) _) B hB).mono
        fun k hk => hk (tallExactAspect q)⟩
  · let a := tallHolderTime 0
    have hA₀ := tallHolderTime_bounds (r := 0) (by decide)
    have hA' : a ∈ Ioo (0:ℝ) 4 := ⟨(by norm_num : (0:ℝ)<2).trans_le hA₀.1,hA₀.2⟩
    have hA'' : a ∈ Icc (0:ℝ) 4 := ⟨hA'.1.le,hA'.2.le⟩
    obtain ⟨C,hC,hCo⟩ := eventually_tallCoarseHolder_on_completed hG hA'
    let θ := tallRectangleChi/2
    have hθ : 0 < θ := div_pos tallRectangleChi_pos zero_lt_two
    let C₁ := max 2 ((192*B^3)^θ⁻¹)
    refine ⟨C₁,one_lt_two.trans_le (le_max_left ..),C+1,by positivity,1,zero_lt_one,?_⟩
    intro q hq hqC
    let P := (tallExactAspectRoot q)^3
    let L := tallExactAspect q
    have hP : 0 < P := pow_pos (tallExactAspectRoot_pos hq) _
    have hL : 1 ≤ L := tallExactAspect_one_le hq
    have hB₀ : 0 ≤ 192*B^3 := by positivity
    have hLarge : 192*B^3 ≤ L^(tallRectangleChi/2:ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hB₀ _) ((le_max_right _ _).trans hqC) hθ.le
      rwa [← Real.rpow_mul hB₀,inv_mul_cancel₀ hθ.ne',Real.rpow_one] at h
    filter_upwards [hCo P B hB,eventually_mesh_exponential_rate P,eventually_holderMesh_rounding hP (zero_le_one.trans hL),
      eventually_gt_atTop (0:ℕ),eventually_log_squared_le_half_rank] with k hCo hMR hRound hk hLog
    let E := boundaryTallRectangleEvent (P*k) k 4 B L ∩ F q k
    let J := tallMeshHolderEvent k (P*k) L a
    let K := tallCoarseHolderEvent k (P*k) a
    have hMh : μ (E \ J) ≤ ENNReal.ofReal (Real.exp (-(Real.log (k:ℝ))^2)) :=
      (measure_tallMeshHolder_failure hG hk hP hB hL hLarge hA'').trans (ENNReal.ofReal_le_ofReal hMR)
    have hCh : μ (E \ K) ≤ ENNReal.ofReal (C*Real.exp (-(Real.log (k:ℝ))^2)) := by
      refine (hCo L).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hLog,Nat.cast_nonneg (α := ℝ) k])) hC.le))
    have hSub : E \ G q k ⊆ (E \ K) ∪ (E \ J) := by
      rintro X ⟨hE,hBad⟩
      by_cases hK : X ∈ K
      · exact Or.inr ⟨hE,fun hJ => hBad (tallFirstHolder_of_mesh_and_coarse hk
          (zero_le_one.trans hL) hRound hJ hK)⟩
      · exact Or.inl ⟨hE,hK⟩
    refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hCh hMh).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _),add_mul,one_mul,neg_one_mul]

/-- The six Hölder improvements now need only the two density transfers. -/
theorem hasTallImprovedHolderEstimate_of_density_steps_and_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hHD : HasTallHolderToDensity μ) (hDH : HasTallDensityToHolder μ) : HasTallImprovedHolderEstimate μ :=
  hasTallImprovedHolderEstimate_of_density_steps (hasTallFirstHolderEstimate_of_Airy hG hA hAG) hHD hDH

end
end AggarwalHuang

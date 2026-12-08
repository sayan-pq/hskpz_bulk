import AggarwalHuang.TallDensityBottomPointwise
import AggarwalHuang.TallDensityMeshBudgets
import AggarwalHuang.TallRectangleHolderMesh

/-!
# The improved Hölder estimate on a finite time mesh
-/

namespace AggarwalHuang

open Filter Set MeasureTheory SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

def tallDensityMeshEvent (k n : ℕ) (L A β R S : ℝ) : Set Ensemble :=
  {X | ∀ i < n, L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ)+1 →
    ∀ p ∈ meshIndices (holderMeshSize k) A, ∀ q ∈ meshIndices (holderMeshSize k) A,
      -(tallDensityBottomConstant R+4)*onScaleTime k^2*
          tallDensityBottomAllowance k (i+1) β |(q:ℝ)*holderMeshSize k-(p:ℝ)*holderMeshSize k| ≤
        X i (meshPoint (holderMeshSize k) k q)-X i (meshPoint (holderMeshSize k) k p)}

private theorem tallDensityMesh_rank_bounds {k i : ℕ} (hk : 0 < k)
    {L S : ℝ} (hL : 1 ≤ L) (hS : 4 ≤ S) (hWide : 4 ≤ L^(2*tallRectangleChi:ℝ))
    (hI : L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ)+1) :
    k ≤ i+1 ∧ L^(tallRectangleChi/2:ℝ) ≤ (((i+1:ℕ):ℝ)/(k:ℝ))^(1/6:ℝ) ∧
      4 ≤ (((i+1:ℕ):ℝ)/(k:ℝ))^(1/3:ℝ) := by
  let ρ := ((i+1:ℕ):ℝ)/(k:ℝ)
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hS₀ : 0 < S := by linarith only [hS]
  have hχ : 0 < tallRectangleChi := by unfold tallRectangleChi; positivity
  have hρ : L^(3*S*tallRectangleChi/2:ℝ) ≤ ρ :=
    (le_div_iff₀ hk₀).mpr (by simpa only [Nat.cast_add,Nat.cast_one] using hI)
  have hOne : 1 ≤ L^(3*S*tallRectangleChi/2:ℝ) :=
    Real.one_le_rpow hL (by positivity)
  have hK : k ≤ i+1 := by
    have hkr := (le_div_iff₀ hk₀).mp (hOne.trans hρ)
    rw [one_mul] at hkr
    exact_mod_cast hkr
  have hSix := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hρ (by norm_num : 0≤(1/6:ℝ))
  have hThree := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hρ (by norm_num : 0≤(1/3:ℝ))
  rw [← Real.rpow_mul (zero_le_one.trans hL)] at hSix hThree
  refine ⟨hK,?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hL (by
      nlinarith only [mul_le_mul_of_nonneg_right hS hχ.le,hχ])).trans hSix
  · exact hWide.trans ((Real.rpow_le_rpow_of_exponent_le hL (by
      nlinarith only [mul_le_mul_of_nonneg_right hS hχ.le])).trans hThree)

theorem tallDensityMeshPoint_scaled_mem {k : ℕ} (hk : 0 < k)
    {A : ℝ} {p : ℤ} (hp : p ∈ meshIndices (holderMeshSize k) A) :
    (p:ℝ)*holderMeshSize k ∈ Icc (-A) A := by
  have hq := onScaleTime_pos hk
  have h := holderMeshPoint_mem hk hp
  change -A*onScaleTime k ≤ (p:ℝ)*(holderMeshSize k*onScaleTime k) ∧
    (p:ℝ)*(holderMeshSize k*onScaleTime k) ≤ A*onScaleTime k at h
  rw [← mul_assoc] at h
  exact ⟨le_of_mul_le_mul_right h.1 hq,le_of_mul_le_mul_right h.2 hq⟩

/-- Summing the pointwise bound over ranks and pairs of mesh times. -/
theorem measure_tallDensityMesh_failure {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {k P n : ℕ} (hk : 2 ≤ k) (hn : n ≤ P*k)
    {B L A β R S : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hA : A ∈ Icc (0:ℝ) 4)
    (hβ : 0 ≤ β) (hR : 1 ≤ R) (hS : 4 ≤ S)
    (hLarge : 192*B^3 ≤ L^(tallRectangleChi/2:ℝ)) (hWide : 4 ≤ L^(2*tallRectangleChi:ℝ))
    (hBudget : ∀ i : ℕ, k ≤ i → i ≤ P*k →
      (Real.log (i:ℝ))^3 ≤ Real.sqrt (k:ℝ) ∧
      (⌈R*Real.log ((P*k:ℕ):ℝ)*Real.sqrt (i:ℝ)⌉₊:ℝ) ≤
        R*Real.sqrt ((i:ℝ)/(k:ℝ))*(k:ℝ)) :
    μ (((boundaryTallRectangleEvent (P*k) k 4 B L ∩ completeTallRectangleEvent (P*k) k 4 (192*B^3) L) ∩
      tallDensityEvent k (P*k) n L A β R S) \ tallDensityMeshEvent k n L A β R S) ≤
      ENNReal.ofReal (324*(P:ℝ)^3*(k:ℝ)^203*Real.exp (-(4*Real.log (k:ℝ))^2)) := by
  let N := P*k
  let E := (boundaryTallRectangleEvent N k 4 B L ∩ completeTallRectangleEvent N k 4 (192*B^3) L) ∩
    tallDensityEvent k N n L A β R S
  let D := meshIndices (holderMeshSize k) A
  let I := Fin n × {j : ℤ // j ∈ D} × {j : ℤ // j ∈ D}
  let t (p : ℤ) := (p:ℝ)*holderMeshSize k
  let C := tallDensityBottomConstant R+4
  let q := onScaleTime k
  let W (j : I) : Set Ensemble := {X |
    L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (j.1.val:ℝ)+1 ∧
      X j.1.val (t j.2.2.val*q)-X j.1.val (t j.2.1.val*q) <
        -C*q^2*tallDensityBottomAllowance k (j.1.val+1) β |t j.2.2.val-t j.2.1.val|}
  let F (j : I) := E ∩ W j
  have hk₀ : 0 < k := by omega
  have hEach (j : I) : μ (F j) ≤ ENNReal.ofReal
      (4*(N:ℝ)^2*Real.exp (-(4*Real.log (k:ℝ))^2)) := by
    let i := j.1.val
    let s := t j.2.1.val
    let v := t j.2.2.val
    by_cases hj : L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ)+1
    · by_cases he : s=v
      · have hZero : F j = ∅ := by
          ext X
          simp [F,W,show t j.2.1.val = t j.2.2.val from he,tallDensityBottomAllowance]
        simp [hZero]
      have hRank := tallDensityMesh_rank_bounds hk₀ hL hS hWide hj
      have hin := (Nat.succ_le_of_lt j.1.isLt).trans hn
      have hBud := hBudget (i+1) hRank.1 hin
      have hin₁ : i+1 ≤ n := Nat.succ_le_of_lt j.1.isLt
      have hS₁ : s ∈ Icc (-A) A := tallDensityMeshPoint_scaled_mem hk₀ j.2.1.property
      have hV₁ : v ∈ Icc (-A) A := tallDensityMeshPoint_scaled_mem hk₀ j.2.2.property
      have hw : Icc (-A) A ⊆ Icc (-4:ℝ) 4 :=
        Icc_subset_Icc (neg_le_neg hA.2) hA.2
      have hProof := tallRectangle_density_downwardIncrement_of_completed hG hk hRank.1 hin
        hB hβ hR hLarge hRank.2.1 hRank.2.2 (hw hS₁) (hw hV₁) he hBud.2 hBud.1
      refine (measure_mono (show F j ⊆ _ from fun X hX => ?_)).trans (hProof.trans ?_)
      · exact ⟨⟨hX.1.1,hX.1.2 (i+1) hin₁ (by simpa only [Nat.cast_add,Nat.cast_one] using hj)
          s hS₁⟩,hX.2.2⟩
      · apply ENNReal.ofReal_le_ofReal
        have hPower : ((i+1:ℕ):ℝ)^2 ≤ (N:ℝ)^2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hin) _
        have hLog : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
        have hLogs := Real.log_le_log (by exact_mod_cast hk₀)
          (by exact_mod_cast hRank.1 : (k:ℝ) ≤ ((i+1:ℕ):ℝ))
        have hExp : Real.exp (-(4*Real.log ((i+1:ℕ):ℝ))^2) ≤
            Real.exp (-(4*Real.log (k:ℝ))^2) :=
          Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hLogs (by norm_num)) _))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPower (by norm_num)) hExp
          (Real.exp_nonneg _) (by positivity)
    · have hZero : F j = ∅ := by
        ext X
        simp [F,W,show ¬L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (j.1.val:ℝ)+1 from hj]
      simp [hZero]
  have hSub : E \ tallDensityMeshEvent k n L A β R S ⊆ ⋃ j : I, F j := by
    intro X hX
    by_contra h
    apply hX.2
    intro i hi hI p hp r hr
    apply le_of_not_gt
    intro hBad
    let j : I := (⟨i,hi⟩,⟨p,hp⟩,⟨r,hr⟩)
    exact h (mem_iUnion.mpr ⟨j,hX.1,hI,by
      simpa only [j,t,q,C,meshPoint,mul_assoc] using hBad⟩)
  change μ (E \ _) ≤ _
  refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun j _ => hEach j)).trans ?_
  have hCard : (Fintype.card I:ℝ) ≤ (P:ℝ)*(9^2:ℝ)*(k:ℝ)^201 := by
    have hD := holderMesh_card_le hk₀ hA
    have hn' : (n:ℝ) ≤ (P:ℝ)*(k:ℝ) := by exact_mod_cast hn
    change ((Fintype.card (Fin n × {j : ℤ // j ∈ D} × {j : ℤ // j ∈ D})):ℝ) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul]
    calc
      _ ≤ ((P:ℝ)*(k:ℝ))*((9*(k:ℝ)^100)*(9*(k:ℝ)^100)) :=
        mul_le_mul hn' (mul_le_mul hD hD (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        rw [show (201:ℕ) = 100+100+1 by decide,pow_add,pow_add,pow_one]
        ring
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ ↑(Fintype.card I))]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq ?_
  change _ * (4*((P*k:ℕ):ℝ)^2*Real.exp _) = _
  rw [Nat.cast_mul]
  rw [show (203:ℕ) = 201+2 by decide,pow_add]
  ring

theorem eventually_tallDensityMesh_rate (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, 324*(P:ℝ)^3*(k:ℝ)^203*Real.exp (-(4*Real.log (k:ℝ))^2) ≤
      Real.exp (-(Real.log (k:ℝ))^2) := by
  let D := 324*(P:ℝ)^3
  by_cases hD : D=0
  · exact Eventually.of_forall fun k => by
      change D*(k:ℝ)^203*Real.exp _ ≤ _
      rw [hD,zero_mul,zero_mul]
      positivity
  have hD' : 0 < D := lt_of_le_of_ne (by dsimp only [D]; positivity) (Ne.symm hD)
  have hAt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hAt.eventually_ge_atTop (max 203 (max (Real.log D) 1)),eventually_gt_atTop (0:ℕ)]
    with k h hk
  let x := Real.log (k:ℝ)
  have hx : 203 ≤ x := (le_max_left ..).trans h
  have hDx : Real.log D ≤ x := ((le_max_left ..).trans (le_max_right ..)).trans h
  have hx₁ : 1 ≤ x := ((le_max_right ..).trans (le_max_right ..)).trans h
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  change D*(k:ℝ)^203*Real.exp (-(4*x)^2) ≤ Real.exp (-x^2)
  rw [← Real.exp_log hD',show (k:ℝ)^203 = Real.exp (203*x) by
    rw [show (203:ℝ)=((203:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hK],
    ← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hDx,mul_le_mul_of_nonneg_left hx (show 0 ≤ x by linarith only [hx₁]),
    mul_le_mul_of_nonneg_left hx₁ (show 0 ≤ x by linarith only [hx₁])]

end
end AggarwalHuang

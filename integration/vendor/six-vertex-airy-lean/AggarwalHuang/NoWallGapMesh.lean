import AggarwalHuang.BridgeHolderEndpointShift
import AggarwalHuang.HermitianUniformRigidity
import AggarwalHuang.RecenteringGapEstimates

/-!
# From fixed-time gap bounds to uniform gap bounds

The comparison mesh stays in the middle half of the bridge. A
one-third modulus transfers its gap bound to all times in that half.
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def middleUnitTime (u : UnitTime) : UnitTime :=
  ⟨1/4+(u:ℝ)/2,by constructor <;> linarith [u.property.1,u.property.2]⟩

theorem middleUnitTime_mem (u : UnitTime) :
    (middleUnitTime u : ℝ) ∈ Icc (1/4:ℝ) (3/4) := by
  change 1/4 ≤ 1/4+(u:ℝ)/2 ∧ 1/4+(u:ℝ)/2 ≤ 3/4
  constructor <;> linarith [u.property.1,u.property.2]

theorem exists_middleMeshTime_near {N : ℕ} (hN : 0 < N) {t : UnitTime}
    (ht : (t:ℝ) ∈ Icc (1/4:ℝ) (3/4)) :
    ∃ i : Fin (N+1),
      |(t:ℝ)-(middleUnitTime (heatMeshTime N i):ℝ)| ≤ 1/(2*(N:ℝ)) := by
  let v : UnitTime := ⟨2*((t:ℝ)-1/4),by constructor <;> linarith [ht.1,ht.2]⟩
  obtain ⟨i,hi⟩ := exists_heatMeshTime_near hN v
  refine ⟨i,?_⟩
  have he : (t:ℝ)-(middleUnitTime (heatMeshTime N i):ℝ) =
      ((v:ℝ)-(heatMeshTime N i:ℝ))/2 := by
    change _-(1/4+(heatMeshTime N i:ℝ)/2) =
      (2*((t:ℝ)-1/4)-(heatMeshTime N i:ℝ))/2
    ring
  rw [he,abs_div,abs_of_pos (show 0 < (2:ℝ) by norm_num)]
  refine (div_le_div_of_nonneg_right hi (by norm_num)).trans_eq ?_
  rw [← one_div,div_div]
  ring

def blockMiddleModulusFailure (m k : ℕ) (H : ℝ) : Set (Block m) :=
  {p | ∃ i : Fin (m+1), i.val < k ∧ p ∈ rankInteriorHolderFailure i (1/4) H}

def blockFixedTimeGapFailure (m k : ℕ) (u : UnitTime) (R η : ℝ) : Set (Block m) :=
  {Z | ∃ p q : Fin (m+1), p < q ∧ q.val < k ∧
    R*(onScaleRankHeight q-onScaleRankHeight p)+η*onScaleInverseRank p < Z p u-Z q u}

theorem blockGapEvent_failure_le_of_middleMesh {m k N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) (μ : Measure (Block m))
    {R η η' H : ℝ} (hH : 0 ≤ H)
    {pMod pGap : ℝ≥0∞}
    (hMod : μ (blockMiddleModulusFailure m k H) ≤ pMod)
    (hPoints : ∀ i : Fin (N+1),
      μ (blockFixedTimeGapFailure m k (middleUnitTime (heatMeshTime N i)) R η) ≤ pGap)
    (hSlack : ∀ i : Fin (m+1),
      2*H*(1/(2*(N:ℝ)))^(1/3:ℝ) ≤ η'*onScaleInverseRank i) :
    μ (blockGapEvent m k a b (Icc (a+(b-a)/4) (b-(b-a)/4)) R (η+η'))ᶜ ≤
      pMod+((N+1:ℕ):ℝ≥0∞)*pGap := by
  let G (i : Fin (N+1)) := blockFixedTimeGapFailure m k (middleUnitTime (heatMeshTime N i)) R η
  have hSub : (blockGapEvent m k a b (Icc (a+(b-a)/4) (b-(b-a)/4)) R (η+η'))ᶜ ⊆
      blockMiddleModulusFailure m k H ∪ ⋃ i, G i := by
    intro Z hZ
    by_contra hBad
    have hM : Z ∉ blockMiddleModulusFailure m k H := fun hz => hBad (Or.inl hz)
    have hG (i : Fin (N+1)) : Z ∉ G i := fun hz => hBad (Or.inr (mem_iUnion.mpr ⟨i,hz⟩))
    apply hZ
    intro p q hpq hk u hu
    have hD := sub_pos.mpr hab
    rw [physicalTime_apply] at hu
    have hUM : (u:ℝ) ∈ Icc (1/4:ℝ) (3/4) := by
      constructor
      · apply le_of_mul_le_mul_left _ hD
        have h := hu.1
        linarith only [h]
      · apply le_of_mul_le_mul_left _ hD
        have h := hu.2
        linarith only [h]
    obtain ⟨i,hi⟩ := exists_middleMeshTime_near hN hUM
    let v := middleUnitTime (heatMeshTime N i)
    let e := H*(1/(2*(N:ℝ)))^(1/3:ℝ)
    have hVM : (v:ℝ) ∈ Icc (1/4:ℝ) (3/4) := middleUnitTime_mem _
    have hZmod (j : Fin (m+1)) (hj : j.val < k) : |Z j u-Z j v| ≤ e := by
      have hNear := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hi
        (show (0:ℝ) ≤ 1/3 by norm_num)) hH
      rcases lt_trichotomy (u:ℝ) (v:ℝ) with huv | he | hvu
      · have h := not_lt.mp (fun h : H*((v:ℝ)-(u:ℝ))^(1/3:ℝ) < |Z j v-Z j u| =>
          hM ⟨j,hj,u,v,hUM.1,huv,by linarith [hVM.2],h⟩)
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr huv.le)] at hNear
        exact (abs_sub_comm _ _).le.trans (h.trans hNear)
      · have he' : u = v := Subtype.ext he
        rw [he',sub_self,abs_zero]
        exact mul_nonneg hH (Real.rpow_nonneg (by positivity) _)
      · have h := not_lt.mp (fun h : H*((u:ℝ)-(v:ℝ))^(1/3:ℝ) < |Z j u-Z j v| =>
          hM ⟨j,hj,v,u,hVM.1,hvu,by linarith [hUM.2],h⟩)
        rw [abs_of_nonneg (sub_nonneg.mpr hvu.le)] at hNear
        exact h.trans hNear
    have hZgap : Z p v-Z q v ≤
        R*(onScaleRankHeight q-onScaleRankHeight p)+η*onScaleInverseRank p :=
      not_lt.mp fun h => hG i ⟨p,q,hpq,hk,h⟩
    have hP := (le_abs_self _).trans (hZmod p ((Fin.lt_def.mp hpq).trans hk))
    have hQ := (neg_le_abs _).trans (hZmod q hk)
    have hS := hSlack p
    rw [show 2*H*(1/(2*(N:ℝ)))^(1/3:ℝ) = 2*e by dsimp [e]; ring] at hS
    rw [add_mul]
    linarith only [hP,hQ,hZgap,hS]
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  apply add_le_add hMod
  exact (measure_iUnion_fintype_le μ G).trans
    ((Finset.sum_le_sum fun i _ => hPoints i).trans_eq (by simp [nsmul_eq_mul]))

end

end AggarwalHuang

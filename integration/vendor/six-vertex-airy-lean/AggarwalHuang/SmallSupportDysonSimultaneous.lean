import AggarwalHuang.SmallSupportDysonPaperTimeNineteen
import AggarwalHuang.DysonPathGapMesh
import AggarwalHuang.DysonPathGapBudgets
import AggarwalHuang.HermitianBrownianModulus

/-!
# Simultaneous small-source Dyson gaps

The actual Hermitian Brownian eigenvalue path has the checked Dyson
marginals and a simultaneous modulus for every rank.  A left time
mesh preserves the coefficient `25*sqrt t`.  The logarithmic margin
in the fixed-time estimate pays for the path increments and the mesh
union, with no stochastic estimate left as a hypothesis.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 1000000 in
theorem exists_smallSupport_dysonGap_simultaneous_eventually
    {B : ℝ} (hB : 1 < B) :
    ∃ c > (0:ℝ),∀ᶠ m : ℕ in atTop,∀ b : ℝ,∀ x : closedChamber (m+1),
      (∀ i,|x.val i-b| ≤ onScaleTime (m+1)^2/(200*Real.sqrt (2*B))) →
      hermitianBrownianEigenMeasure (B*onScaleTime (m+1)) x
        (spectralPathGapFailure (m+1) B⁻¹ B 25 ((Real.log (criticalCount m))^20)) ≤
        ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (criticalCount m))^2)) := by
  have hBpos : 0 < B := zero_lt_one.trans hB
  let K := 19*Real.sqrt B
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨c,hc,hBudget⟩ := exists_dysonPath_simultaneous_failure_budget
  refine ⟨c,hc,?_⟩
  have hSucc : Tendsto (fun m : ℕ => m+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [eventually_smallSupport_dysonGap_twentyFive_paper_time,
    hSucc.eventually (eventually_dysonPath_mesh_error K hK),
    hSucc.eventually (eventually_dysonPath_mesh_time hBpos),
    hSucc.eventually (eventually_dysonPath_logNineteen_absorbed B),
    hSucc.eventually hBudget,eventually_ge_atTop (4:ℕ)]
    with m hPaper hError hCut hAllowance hRate hmFour
  intro b x hx
  let n := m+1
  let S := onScaleTime n
  let T := B*S
  let q := n^15
  let ℓ := Real.log (criticalCount m)
  let H := K*(n:ℝ)^3
  let η := Real.sqrt B*ℓ^19
  let μ := hermitianBrownianEigenMeasure T x
  have hn : 0 < n := by dsimp only [n]; omega
  have hq : 0 < q := pow_pos hn _
  have hS : 0 < S := onScaleTime_pos hn
  have hT : 0 < T := mul_pos hBpos hS
  have hH : 0 ≤ H := mul_nonneg hK (pow_nonneg (Nat.cast_nonneg _) _)
  have hLog : Real.log (n:ℝ)=ℓ := by simp only [n,ℓ,criticalCount,Nat.cast_add,Nat.cast_one]
  have hℓ : 0 ≤ ℓ := by rw [← hLog]; exact Real.log_nonneg (by exact_mod_cast hn)
  have hMod : μ (spectralPathModulusFailure n H) ≤
      ENNReal.ofReal (10*(n:ℝ)^2*Real.exp (-(n:ℝ)^2/2)) := by
    have hCoeff := dysonPath_matrix_modulus_coefficient_le hB.le hn
    have hSub : spectralPathModulusFailure n H ⊆
        hermitianBrownianEigenModulusFailure n (19*(n:ℝ)*Real.sqrt ((n:ℝ)^2*T)) := by
      rintro p ⟨i,s,t,hFail⟩
      refine ⟨i,s,t,?_⟩
      exact (mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg (abs_nonneg _) _)).trans_lt hFail
    exact (measure_mono hSub).trans (hermitianBrownianEigenMeasure_modulus_bound_dimension hT.le x
      (by exact_mod_cast (show 5 ≤ n by dsimp only [n]; omega)))
  have hPoints (j : Fin (q+1)) :
      μ (spectralPathMeshGapFailure n q B⁻¹ B 25 η j) ≤
        ENNReal.ofReal (2*Real.exp (-(1/2:ℝ)*ℓ^2)) := by
    let u := heatMeshTime q j
    by_cases hValid : B⁻¹/2 ≤ B*(u:ℝ)
    · have hTime : 0 < B*(u:ℝ) := (div_pos (inv_pos.mpr hBpos) (by norm_num)).trans_le hValid
      have hu : 0 < (u:ℝ) := pos_of_mul_pos_right hTime hBpos.le
      have hRoot : (Real.sqrt (2*B))⁻¹ ≤ Real.sqrt (B*(u:ℝ)) := by
        have hLower : (2*B)⁻¹ ≤ B*(u:ℝ) := by
          convert hValid using 1
          field_simp
        simpa only [Real.sqrt_inv] using Real.sqrt_le_sqrt hLower
      have hSource : ∀ i,|x.val i-b| ≤ Real.sqrt (B*(u:ℝ))*S^2/200 := by
        intro i
        refine (hx i).trans ?_
        have h := mul_le_mul_of_nonneg_right hRoot (div_nonneg (sq_nonneg S) (by norm_num : (0:ℝ) ≤ 200))
        convert h using 1 <;> ring
      have hPoint := hPaper (B*(u:ℝ)) hTime b x hSource
      have hEvent : spectralPathMeshGapFailure n q B⁻¹ B 25 η j =
          (fun p : HermitianBrownianEigenPath n => p u) ⁻¹'
            spectralAbsoluteGapFailure n (25*Real.sqrt (B*(u:ℝ))) η := by
        ext p
        simp only [spectralPathMeshGapFailure,mem_setOf_eq,mem_preimage,hValid,true_and,u]
      rw [hEvent,← Measure.map_apply (continuous_eval_const u).measurable
        (isOpen_spectralAbsoluteGapFailure n _ _).measurableSet,
        hermitianBrownianEigenMeasure_map_eval hT x hu]
      have hTimeEq : T*(u:ℝ)=(B*(u:ℝ))*S := by dsimp only [T]; ring
      rw [hTimeEq,dysonMotionMeasure_spectralAbsoluteGapFailure_eq (mul_pos hTime hS)]
      have hη : Real.sqrt (B*(u:ℝ))*ℓ^19 ≤ η :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_of_le_one_right hBpos.le u.property.2))
          (pow_nonneg hℓ _)
      exact (measure_mono (spectralGapFailure_mono_threshold le_rfl hη)).trans hPoint
    · have hEmpty : spectralPathMeshGapFailure n q B⁻¹ B 25 η j=∅ := by
        ext p
        simp only [spectralPathMeshGapFailure,mem_setOf_eq,hValid,false_and,mem_empty_iff_false,u]
      rw [hEmpty,measure_empty]
      exact zero_le _
  have hSlack : ∀ i : Fin n,2*H*((q:ℝ)⁻¹)^(1/3:ℝ) ≤ (1:ℝ)*onScaleInverseRank i := by
    intro i
    simpa only [H,q,one_mul] using hError i.val i.isLt
  have hMesh := measure_spectralPathGapFailure_le_mesh_and_modulus hq μ hBpos.le
    (by norm_num : (0:ℝ) ≤ 25) hH hCut hSlack hMod hPoints
  have hAllowance : η+1 ≤ ℓ^20 := by
    simpa only [η,ℓ,criticalCount,n,Nat.cast_add,Nat.cast_one] using hAllowance
  have hFailure := (measure_mono (spectralPathGapFailure_mono_error hAllowance)).trans hMesh
  refine hFailure.trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg (q+1)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [q,n,ℓ,criticalCount,Nat.cast_add,Nat.cast_one] using hRate

end
end AggarwalHuang

import AggarwalHuang.AiryGUEGapLimit
import AggarwalHuang.CriticalDysonUniversality
import AggarwalHuang.DysonAiryRankLimit
import SixVertexJams.DysonMotionScaling

/-!
# Square-root Dyson gap universality for distinct starts
-/

namespace AggarwalHuang

open Filter Function MeasureTheory Set SixVertexJams.Dyson SixVertexJams.Airy
open SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def HasStrictSquareRootDysonUpperLimit (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) →
    ∀ (k : ℕ) (r : Fin k → ℝ), ∀ q > 0, ∀ᶠ m in atTop, ∀ hk : k ≤ m,
      ∀ x : strictChamber (m+1), HasSquareRootDysonEmpirical (η m) x.val →
        dysonMotionMeasure (t*criticalCount m) ⟨x.val,x.property.monotone⟩
          (dysonGapObservation (criticalDysonScale t/criticalTimeScale m) hk ⁻¹' Ici r) ≤
        airyGapLaw A k (Ici r)+ENNReal.ofReal q

theorem criticalDysonScale_eq_inv_cubeRoot {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hRoot : squareRootDysonReciprocalMoment a 2 = t⁻¹) :
    criticalDysonScale t = (t*(squareRootDysonReciprocalMoment a 3)^(1/3:ℝ))⁻¹ := by
  let A := squareRootDysonReciprocalMoment a 3
  have hA : 0 < A := squareRootDysonReciprocalMoment_pos ha 3
  rw [criticalDysonScale_eq_squareRootDysonReciprocalMoment ht ha hRoot]
  change (t^3*A)^(-(1/3:ℝ)) = _
  rw [Real.rpow_neg (mul_nonneg (pow_nonneg ht.le _) hA.le),
    Real.mul_rpow (pow_nonneg ht.le _) hA.le,← Real.rpow_natCast_mul ht.le]
  norm_num [A]

theorem map_normalizedDysonTopRankGaps {m k : ℕ} (hk : k ≤ m) {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hRoot : squareRootDysonReciprocalMoment a 2 = t⁻¹)
    (x : strictChamber (m+1)) (E : ℝ) :
    let N := criticalCount m
    let h := dysonSaddleStep m
    let T := t/N
    let ell := (squareRootDysonReciprocalMoment a 3) ^ (1/3:ℝ)
    let z (i : Fin (m+1)) := x.val i/N
    let hz : StrictMono z := fun _ _ hij => div_lt_div_of_pos_right (x.property hij) (criticalCount_pos m)
    let ν := dysonAiryNormalizedLaw (div_pos ht (criticalCount_pos m)) ⟨z,hz⟩ E (T/h*ell)
    ((((ν.map (finiteTopRankObservation (k+1))).map
      (topRankGaps k)) : ProbabilityMeasure (Fin k → ℝ)) :
        Measure (Fin k → ℝ)) =
      (dysonMotionMeasure (t*N) ⟨x.val,x.property.monotone⟩).map
        (dysonGapObservation (criticalDysonScale t/criticalTimeScale m) hk) := by
  intro N h T ell z hz ν
  let s := T/h*ell
  let X : closedChamber (m+1) := ⟨x.val,x.property.monotone⟩
  let Y : closedChamber (m+1) := ⟨z,hz.monotone⟩
  let dilate (y : Fin (m+1) → ℝ) (i : Fin (m+1)) := (N)⁻¹*y i
  have hN : 0 < N := criticalCount_pos m
  have hh : 0 < h := dysonSaddleStep_pos m
  have hell : 0 < ell := Real.rpow_pos_of_pos (squareRootDysonReciprocalMoment_pos ha 3) _
  have hs : 0 < s := mul_pos (div_pos (div_pos ht hN) hh) hell
  have hDil : (dysonMotionMeasure (t*N) X).map dilate = dysonMotionMeasure T Y := by
    rw [show dilate = (fun y i => (N)⁻¹*y i) from rfl,
      dysonMotionMeasure_map_mul (inv_pos.mpr hN) (mul_pos ht hN)]
    congr 1
    · dsimp only [T]
      field_simp [hN.ne']
    · apply Subtype.ext
      funext i
      simp [scaleChamberPoint,X,Y,z,div_eq_mul_inv,mul_comm]
  have hScale : (N*s)⁻¹ = criticalDysonScale t/criticalTimeScale m := by
    rw [criticalDysonScale_eq_inv_cubeRoot ht ha hRoot]
    rw [show criticalTimeScale m = h⁻¹ by dsimp only [h,dysonSaddleStep]; rw [inv_inv]]
    change (N*(t/N/h*ell))⁻¹ = (t*ell)⁻¹/(h⁻¹)
    rw [div_inv_eq_mul]
    field_simp [hN.ne',hh.ne',ht.ne',hell.ne']
  have hM : Measurable dilate := by unfold dilate; fun_prop
  have hO := measurable_dysonAiryObservation (m+1) E s
  have hR := measurable_finiteTopRankObservation (m+1) (k+1)
  have hG := (continuous_topRankGaps k).measurable
  change (((dysonMotionMeasure T Y).map (dysonAiryObservation E s)).map
    (finiteTopRankObservation (k+1))).map (topRankGaps k) = _
  rw [← hDil,Measure.map_map hO hM,Measure.map_map hR (hO.comp hM),
    Measure.map_map hG (hR.comp (hO.comp hM))]
  congr 1
  funext y j
  have hj₁ : j.castSucc.val < m+1 := j.isLt.trans (Nat.lt_succ_of_le hk)
  have hj₂ : j.succ.val < m+1 := Nat.succ_lt_succ (j.isLt.trans_le hk)
  simp only [Function.comp_apply,topRankGaps,finiteTopRankObservation,dif_pos hj₁,dif_pos hj₂,
    dysonAiryObservation,dilate,dysonGapObservation,← hScale]
  change ((N)⁻¹*y (Fin.castLE hk j).castSucc.rev-E)/s-
    ((N)⁻¹*y (Fin.castLE hk j).succ.rev-E)/s =
      (N*s)⁻¹*(y (Fin.castLE hk j).castSucc.rev-y (Fin.castLE hk j).succ.rev)
  field_simp [hN.ne',hs.ne']
  ring

theorem hasStrictSquareRootDysonUpperLimit_of_Airy
    (A : ProbabilityMeasure Ensemble) (hA : IsStationaryAiryLaw (A : Measure Ensemble)) :
    HasStrictSquareRootDysonUpperLimit A := by
  classical
  intro t ht η hη k r q hq
  by_contra hBad
  have H (j : ℕ) :
      ∃ m ≥ j, ∃ hk : k ≤ m,
        ∃ x : strictChamber (m+1), HasSquareRootDysonEmpirical (η m) x.val ∧
          airyGapLaw A k (Ici r)+ENNReal.ofReal q <
            dysonMotionMeasure (t*criticalCount m) ⟨x.val,x.property.monotone⟩
              (dysonGapObservation (criticalDysonScale t/criticalTimeScale m) hk ⁻¹' Ici r) := by
    obtain ⟨m,hm,hn⟩ := frequently_atTop.mp (not_eventually.mp hBad) j
    push_neg at hn
    obtain ⟨hk,x,he,hn⟩ := hn
    exact ⟨m,hm,hk,x,he,hn⟩
  choose m hm hk x hEmp hBig using H
  have hN : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  obtain ⟨a,⟨ha,hRoot⟩,_⟩ := existsUnique_squareRootDysonSaddle ht.1
  have hB (j : ℕ) :
      ∃ b : ℝ, (∀ i, (x j).val i/criticalCount (m j) < b) ∧
        finiteDysonReciprocalMoment (fun i => (x j).val i/criticalCount (m j)) b 2 =
          criticalCount (m j)/t :=
    (existsUnique_finiteDysonSaddle (fun i => (x j).val i/criticalCount (m j)) ht.1).exists
  choose b hb using hB
  have hRanks := tendsto_dysonAiryTopRankLaw hN (hη.comp hN) hEmp (fun j => (x j).property)
    ht.1 ha hRoot b hb A hA (k+1)
  have hGaps := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hRanks
    (continuous_topRankGaps k)
  rw [map_airyTopRankLaw_eq_airyGapLaw] at hGaps
  have hUpper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hGaps (isClosed_Ici (a := r))
  have hEach (j : ℕ) :
      airyGapLaw A k (Ici r)+ENNReal.ofReal q ≤
        ((((dysonAiryNormalizedLaw (div_pos ht.1 (criticalCount_pos (m j)))
          ⟨fun i => (x j).val i/criticalCount (m j),fun _ _ hij =>
            div_lt_div_of_pos_right ((x j).property hij) (criticalCount_pos (m j))⟩
          (b j+(t/criticalCount (m j))*finiteDysonReciprocalMoment
            (fun i => (x j).val i/criticalCount (m j)) (b j) 1)
          ((t/criticalCount (m j))/dysonSaddleStep (m j)*
            (squareRootDysonReciprocalMoment a 3)^(1/3:ℝ))).map
            (finiteTopRankObservation (k+1))).map
              (topRankGaps k) : ProbabilityMeasure (Fin k → ℝ)) :
                Measure (Fin k → ℝ)) (Ici r) := by
    rw [map_normalizedDysonTopRankGaps (hk j) ht.1 ha hRoot (x j) _,
      Measure.map_apply (measurable_dysonGapObservation _ _) measurableSet_Ici]
    exact (hBig j).le
  have hForce :=
    (le_limsup_of_frequently_le' (Eventually.of_forall hEach).frequently).trans hUpper
  exact (not_lt_of_ge hForce)
    (ENNReal.lt_add_right (measure_ne_top (airyGapLaw A k) _) (ENNReal.ofReal_pos.mpr hq).ne')

end

end AggarwalHuang

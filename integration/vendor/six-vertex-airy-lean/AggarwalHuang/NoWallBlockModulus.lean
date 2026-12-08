import AggarwalHuang.FreeBridgeMiddleModulus
import AggarwalHuang.NoWallBridgeMarginal

/-!
# Interior modulus of the physical no-wall block
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem isOpen_blockMiddleModulusFailure (m k : ℕ) (H : ℝ) :
    IsOpen (blockMiddleModulusFailure m k H) := by
  have h : blockMiddleModulusFailure m k H =
      ⋃ i : Fin (m+1), ⋃ (_ : i.val < k), rankInteriorHolderFailure i (1/4) H := by
    ext p
    simp only [blockMiddleModulusFailure,mem_setOf_eq,mem_iUnion,exists_prop]
  rw [h]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_rankInteriorHolderFailure _ _ _

theorem blockMiddleModulusFailure_mono {m k : ℕ} {H H' : ℝ} (hH : H ≤ H') :
    blockMiddleModulusFailure m k H' ⊆ blockMiddleModulusFailure m k H := by
  rintro p ⟨i,hi,s,t,hs,hst,ht,h⟩
  refine ⟨i,hi,s,t,hs,hst,ht,?_⟩
  exact (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)).trans_lt h

theorem preimage_smul_blockMiddleModulusFailure {m k : ℕ} {d : ℝ} (hd : 0 < d) (H : ℝ) :
    (fun p : Block m => d • p) ⁻¹' blockMiddleModulusFailure m k (d*H) =
      blockMiddleModulusFailure m k H := by
  ext p
  simp only [mem_preimage,blockMiddleModulusFailure,rankInteriorHolderFailure,mem_setOf_eq,
    Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ← mul_sub,abs_mul,abs_of_pos hd,mul_assoc,mul_lt_mul_iff_of_pos_left hd]

theorem strictAnti_normalizedEndpoint_of_order {m : ℕ} {a b : ℝ} (hab : a < b)
    (L : Ensemble) (hOrder : StrictlyOrdered L) (t : ℝ) :
    StrictAnti (normalizedEndpoint a b 0 t m L) := by
  intro i j hij
  apply (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr (sub_pos.mpr hab))).mpr
  have h : StrictAnti (fun i : Fin (m+1) => L i t) :=
    Fin.strictAnti_iff_succ_lt.mpr (fun i => hOrder i t)
  exact sub_lt_sub_right (h hij) _

set_option maxHeartbeats 800000 in
theorem exists_noWallBlock_middleModulus_bound :
    ∃ C₀ > (0:ℝ), ∃ C > (0:ℝ),
    ∀ A > (1:ℝ), ∀ B > (1:ℝ), ∀ C₁ > (1:ℝ), ∃ K > (0:ℝ),
    ∀ᶠ m : ℕ in atTop, ∀ T ∈ Icc C₁ (A*C₁), ∀ (a b : ℝ),
      b-a = T*onScaleTime (m+1) → ∀ L : Ensemble, StrictlyOrdered L →
      (∀ j ≤ m, |L j a| ≤ B*onScaleTime (m+1)^2 ∧ |L j b| ≤ B*onScaleTime (m+1)^2) →
      let n : ℝ := (m+1:ℕ)
      noWallBlockMeasure a b m L (blockMiddleModulusFailure m ((m+1)/2) (K*n^3)) ≤
        ENNReal.ofReal (n*(2*C₀*Real.exp (-n/5)+C*Real.exp (5*n-n^2/16))) := by
  obtain ⟨C₀,hC₀,hTail⟩ := exists_hermitianBridgeEigenMeasure_sharpSpectrumTail_explicit
  obtain ⟨Q₀,hQ₀,C,hC,hMod⟩ := exists_freeBridge_middleModulus_bound
  refine ⟨C₀,hC₀,C,hC,?_⟩
  intro A hA B hB C₁ hC₁
  let D := A*C₁+1
  let K₀ := 200*(B+10)
  let K := D*K₀
  have hAC : 0 < A*C₁ := mul_pos (zero_lt_one.trans hA) (zero_lt_one.trans hC₁)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; linarith
  refine ⟨K,mul_pos hD hK₀,?_⟩
  have hn : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hEps : Tendsto (fun m : ℕ => C₀*Real.exp (-(((m+1:ℕ):ℝ))/5)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hn.atTop_div_const (by norm_num : (0:ℝ)<5)))
    simpa only [neg_div,mul_zero,Function.comp_apply] using h.const_mul C₀
  filter_upwards [hn.eventually_ge_atTop Q₀,
    hEps.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with m hn₀ hε'
  intro T hT a b hLen L hOrder hEnds n
  let τ := onScaleTime (m+1)
  let d := Real.sqrt (b-a)
  let M := B*n^2
  let r := 3*Real.sqrt n
  let F := M+1+(r+1)
  let H := 18*(n+4*(F+M+2*n))+2*M
  let ε := C₀*Real.exp (-n/5)
  have hn₁ : 1 ≤ n := Nat.one_le_cast.mpr (Nat.succ_pos m)
  have hnp : 0 < n := zero_lt_one.trans_le hn₁
  have hτ : 0 < τ := onScaleTime_pos (Nat.succ_pos m)
  have hτ₀ : 1 ≤ τ := Real.one_le_rpow hn₁ (by norm_num)
  have hτ' : τ ≤ n := by
    have h := Real.rpow_le_rpow_of_exponent_le hn₁ (show (1/3:ℝ) ≤ 1 by norm_num)
    simpa only [Real.rpow_one,τ,onScaleTime,n] using h
  have hT₀ : 1 ≤ T := hC₁.le.trans hT.1
  have hTpos := zero_lt_one.trans_le hT₀
  have hB : 0 < B := zero_lt_one.trans hB
  have hL : 0 < b-a := by rw [hLen]; exact mul_pos hTpos hτ
  have hab : a < b := sub_pos.mp hL
  have hd : 0 < d := Real.sqrt_pos.mpr hL
  have hd₁ : 1 ≤ d := Real.one_le_sqrt.mpr (by
    rw [hLen]
    exact one_le_mul_of_one_le_of_one_le hT₀ hτ₀)
  have hd' : d ≤ D*n := by
    apply Real.sqrt_le_iff.mpr ⟨(mul_pos hD hnp).le,?_⟩
    rw [hLen]
    have h := mul_le_mul hT.2 hτ' hτ.le hAC.le
    have hh : A*C₁*n ≤ (D*n)^2 := by
      have hu : 1 ≤ D*n := one_le_mul_of_one_le_of_one_le (by dsimp [D]; linarith) hn₁
      have h₀ : A*C₁*n ≤ D*n := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnp.le
      exact h₀.trans (by simpa only [pow_two] using (le_mul_of_one_le_right (mul_pos hD hnp).le hu))
    exact h.trans hh
  have hM : 0 ≤ M := mul_nonneg hB.le (sq_nonneg _)
  have hF : 0 ≤ F := by dsimp [F,r]; positivity
  have hH' : H ≤ K₀*n^2 := by
    have hn₂ : n ≤ n^2 := by nlinarith [mul_nonneg hnp.le (sub_nonneg.mpr hn₁)]
    have hRoot : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr
      ⟨hnp.le,hn₂⟩
    dsimp only [H,F,M,r,K₀]
    linarith only [hRoot,hn₂,hn₁,mul_nonneg hB.le (sq_nonneg n)]
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hdH : d*H ≤ K*n^3 := by
    refine (mul_le_mul hd' hH' hH (mul_pos hD hnp).le).trans_eq ?_
    dsimp only [K]
    ring
  let x := normalizedEndpoint a b 0 a m L
  let y := normalizedEndpoint a b 0 b m L
  have hx : StrictAnti x := strictAnti_normalizedEndpoint_of_order hab L hOrder a
  have hy : StrictAnti y := strictAnti_normalizedEndpoint_of_order hab L hOrder b
  have hEnds' (i : Fin (m+1)) :
      |x i| ≤ M ∧ |y i| ≤ M := by
    have hX := hEnds i (Nat.le_of_lt_succ i.isLt)
    have hPow : B*τ^2 ≤ M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτ' _) hB.le
    have hAbs (z : ℝ) : |z|/d ≤ |z| :=
      (div_le_iff₀ hd).mpr (le_mul_of_one_le_right (abs_nonneg _) hd₁)
    change |(L i a-0)/d| ≤ M ∧ |(L i b-0)/d| ≤ M
    simp only [sub_zero,abs_div,abs_of_pos hd]
    exact ⟨(hAbs _).trans (hX.1.trans hPow),(hAbs _).trans (hX.2.trans hPow)⟩
  let W := (freeBrownianBlockLaw x y hx hy : Measure (Block m))
  have hEnv : W (upperBridgeEnvelope F)ᶜ ≤ ENNReal.ofReal (2*ε) := by
    have hX' (i : Fin (m+1)) : x i ≤ M := (le_abs_self _).trans (hEnds' i).1
    have hY' (i : Fin (m+1)) : y i ≤ M := (le_abs_self _).trans (hEnds' i).2
    have hε₁ : 0 < ε := mul_pos hC₀ (Real.exp_pos _)
    have hε₂ : ε < 1/4 := hε'
    have hTail' : hermitianBridgeEigenMeasure (m+1) {p | r < ‖p‖} ≤ ENNReal.ofReal ε := by
      have hOrig := hTail (m+1)
      rw [show -(1/5:ℝ)*((m+1:ℕ):ℝ) = -n/5 by dsimp only [n]; ring] at hOrig
      exact hOrig
    have hh : W {p | ∃ u : UnitTime, F < p 0 u} ≤ ENNReal.ofReal (2*ε) :=
      freeBridge_upperEnvelope_tail hx hy hX' hY' (R := r+1)
        (lt_add_of_pos_right r zero_lt_one) hε₁ hε₂ hTail'
    have he : (upperBridgeEnvelope (m := m) F)ᶜ = {p | ∃ u : UnitTime, F < p 0 u} := by
      ext p
      change (¬∀ u : UnitTime, p 0 u ≤ F) ↔ ∃ u : UnitTime, F < p 0 u
      simp only [not_forall,not_le]
    rw [he]
    exact hh
  have hW := hMod m ((m+1)/2) (by omega) x y hx hy M F hM hF
    (fun i => (hEnds' i).1) (fun i => (hEnds' i).2) n hn₀
  change W (blockMiddleModulusFailure m ((m+1)/2) H) ≤ _ at hW
  have hLaw := noWallBlockMeasure_eq_map_freeBrownianBlockLaw hab L hx hy
  have hScale :
      noWallBlockMeasure a b m L (blockMiddleModulusFailure m ((m+1)/2) (d*H)) =
        W (blockMiddleModulusFailure m ((m+1)/2) H) := by
    rw [hLaw]
    change (W.map (fun p : Block m => d • p)) (blockMiddleModulusFailure m ((m+1)/2) (d*H)) = _
    have hS : Measurable (fun p : Block m => d • p) := (continuous_id.const_smul d).measurable
    rw [Measure.map_apply hS
      (isOpen_blockMiddleModulusFailure _ _ _).measurableSet,
      preimage_smul_blockMiddleModulusFailure hd]
  apply (measure_mono (blockMiddleModulusFailure_mono hdH)).trans
  rw [hScale]
  refine hW.trans ?_
  refine (mul_le_mul_right (add_le_add_left hEnv _) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by dsimp only [ε]; positivity) (by positivity),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  dsimp only [n,ε]
  ring

end

end AggarwalHuang

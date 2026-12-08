import AggarwalHuang.HermiteEdgeCompact

/-!
# Integrability and tail control of the spectral mesh
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

def hermiteMeshCoefficient (forward : Bool) (n : ℕ) (d x y : ℝ) (j : ℕ) : ℝ :=
  if spectralMeshValid forward n j then
    hermiteSpectralTerm n (if forward then n+j else n-(j+1)) d x y else 0

theorem hermiteMeshTerm_eq_coefficient (forward : Bool) (n : ℕ) (d x y z : ℝ) :
    hermiteMeshTerm forward n d x y z =
      hermiteMeshCoefficient forward n d x y (spectralMeshIndex (hermiteEdgeStep n) z) := rfl

theorem summable_abs_hermiteMeshCoefficient (forward : Bool) {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : forward = true → 0 < d) (x y : ℝ) :
    Summable (fun j : ℕ => |hermiteMeshCoefficient forward n d x y j|) := by
  cases forward
  · apply summable_of_ne_finset_zero (s := Finset.range n)
    intro i hi
    have hn' := show ¬ i < n by simpa only [Finset.mem_range] using hi
    simp [hermiteMeshCoefficient,hn']
  · have h := summable_abs_hermiteSpectralTerm hn (hd rfl) x y
    simpa only [hermiteMeshCoefficient,spectralMeshValid,true_or,if_true,add_comm n] using
      (summable_nat_add_iff n).mpr h

theorem integral_hermiteMeshTerm_eq_sum (forward : Bool) {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : forward = true → 0 < d) (x y : ℝ) :
    (∫ z in Ici (0:ℝ), hermiteMeshTerm forward n d x y z) =
      hermiteEdgeStep n * ∑' j : ℕ, hermiteMeshCoefficient forward n d x y j := by
  simp_rw [hermiteMeshTerm_eq_coefficient]
  exact integral_spectralMesh (hermiteEdgeStep_pos hn) _
    (summable_abs_hermiteMeshCoefficient forward hn hd x y)

theorem integrableOn_hermiteMeshTerm (forward : Bool) {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : forward = true → 0 < d) (x y : ℝ) :
    IntegrableOn (hermiteMeshTerm forward n d x y) (Ici 0) := by
  have he : hermiteMeshTerm forward n d x y =
      fun z => hermiteMeshCoefficient forward n d x y (spectralMeshIndex (hermiteEdgeStep n) z) :=
    funext (hermiteMeshTerm_eq_coefficient forward n d x y)
  rw [he]
  exact interval_spectralMesh_integrable (hermiteEdgeStep_pos hn)
    (summable_abs_hermiteMeshCoefficient forward hn hd x y)

def spectralMeshDegreeAt (forward : Bool) (n j : ℕ) : ℕ :=
  if forward then n+j else n-(j+1)

theorem hermiteMeshCoefficient_offset (forward : Bool) {n : ℕ} (j : ℕ)
    (hv : spectralMeshValid forward n j) :
    spectralEdgeOffset n (spectralMeshDegreeAt forward n j) =
      if forward then -(j:ℝ)*hermiteEdgeStep n else ((j:ℝ)+1)*hermiteEdgeStep n := by
  cases forward
  · have hj : j < n := by simpa only [spectralMeshValid,Bool.false_eq_true,false_or] using hv
    simp only [spectralMeshDegreeAt,spectralEdgeOffset,Bool.false_eq_true,if_false,
      Nat.cast_sub (Nat.succ_le_of_lt hj),Nat.cast_succ]
    ring
  · simp only [spectralMeshDegreeAt,if_true,spectralEdgeOffset,Nat.cast_add]
    ring

private theorem absSum_spectralTerm_eq_diagonal_sum {n : ℕ} (hn : 0 < n)
    {D : ℝ} (hD : 0 < D) (x y : ℝ) :
    Summable (fun j : ℕ => Real.exp (D*spectralEdgeOffset n j) *
      (hermiteEdgeTransplanted n j x^2+hermiteEdgeTransplanted n j y^2)/2) := by
  have hx := summable_abs_hermiteSpectralTerm hn hD x x
  have hy := summable_abs_hermiteSpectralTerm hn hD y y
  have hOne (j : ℕ) (w : ℝ) :
      |hermiteSpectralTerm n j D w w| =
        Real.exp (D*spectralEdgeOffset n j)*hermiteEdgeTransplanted n j w^2 := by
    rw [hermiteSpectralTerm,mul_assoc,← sq,abs_of_nonneg (by positivity)]
  simp_rw [hOne] at hx hy
  apply ((hx.add hy).div_const 2).congr
  intro j
  ring

theorem sum_valid_spectralDegrees_le (forward : Bool) (n : ℕ)
    {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (hS : Summable M) :
    (∑' j : ℕ, if spectralMeshValid forward n j then M (spectralMeshDegreeAt forward n j) else 0) ≤
      ∑' k : ℕ, M k := by
  classical
  let f (j : ℕ) := if spectralMeshValid forward n j then M (spectralMeshDegreeAt forward n j) else 0
  change (∑' j, f j) ≤ _
  cases forward
  · have hF (j : ℕ) : f j = if j < n then M (n-1-j) else 0 := by
      by_cases hj : j < n
      · simp only [f,spectralMeshValid,Bool.false_eq_true,false_or,if_pos hj,spectralMeshDegreeAt,if_false]
        rw [show n-(j+1)=n-1-j by omega]
      · simp [f,hj]
    have hSum : (∑' j, f j) = ∑ j ∈ Finset.range n, M j := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · calc
          _ = ∑ j ∈ Finset.range n, M (n-1-j) :=
            Finset.sum_congr rfl fun j hj => by rw [hF,if_pos (Finset.mem_range.mp hj)]
          _ = _ := Finset.sum_range_reflect M n
      · intro j hj
        rw [hF,if_neg (by simpa only [Finset.mem_range] using hj)]
    rw [hSum]
    exact hS.sum_le_tsum _ fun j _ => hM j
  · have hF (j : ℕ) : f j = M (j+n) := by
      simp [f,spectralMeshDegreeAt,add_comm n]
    simp_rw [hF]
    have h := hS.sum_add_tsum_nat_add n
    have h₀ : 0 ≤ ∑ j ∈ Finset.range n, M j := Finset.sum_nonneg (fun j _ => hM j)
    linarith only [h,h₀]

theorem summable_valid_spectralDegrees (forward : Bool) (n : ℕ)
    {M : ℕ → ℝ} (hS : Summable M) :
    Summable (fun j : ℕ => if spectralMeshValid forward n j then M (spectralMeshDegreeAt forward n j) else 0) := by
  classical
  cases forward
  · apply summable_of_ne_finset_zero (s := Finset.range n)
    intro j hj
    have hN : ¬ j < n := by simpa only [Finset.mem_range] using hj
    simp [hN]
  · simpa only [spectralMeshValid,true_or,if_true,spectralMeshDegreeAt,add_comm n] using
      (summable_nat_add_iff n).mpr hS

private theorem hermiteMeshCoefficient_spectral_majorant (forward : Bool) {n : ℕ}
    (d D x y R : ℝ) (hDirection : if forward then D ≤ d else d ≤ D) (hD : 0 < D)
    (hn : 0 < n) :
    hermiteEdgeStep n * (∑' j : ℕ, if R-1 ≤ (j:ℝ)*hermiteEdgeStep n then
      |hermiteMeshCoefficient forward n d x y j| else 0) ≤
      Real.exp (-|D-d| *(R-1)) *
        (hermiteEdgeStep n*(∑' j : ℕ, Real.exp (D*spectralEdgeOffset n j) *
          (hermiteEdgeTransplanted n j x^2+hermiteEdgeTransplanted n j y^2)/2)) := by
  classical
  let h := hermiteEdgeStep n
  let M (j : ℕ) := Real.exp (D*spectralEdgeOffset n j) *
    (hermiteEdgeTransplanted n j x^2+hermiteEdgeTransplanted n j y^2)/2
  let E := Real.exp (-|D-d| *(R-1))
  let f (j : ℕ) := if R-1 ≤ (j:ℝ)*h then |hermiteMeshCoefficient forward n d x y j| else 0
  let F (j : ℕ) := if spectralMeshValid forward n j then M (spectralMeshDegreeAt forward n j) else 0
  have hM (j : ℕ) : 0 ≤ M j := by dsimp only [M]; positivity
  have hF (j : ℕ) : 0 ≤ F j := by unfold F; split <;> positivity
  have hBound (j : ℕ) : f j ≤ E*F j := by
    by_cases hR : R-1 ≤ (j:ℝ)*h
    · by_cases hv : spectralMeshValid forward n j
      · simp only [f,F,if_pos hR,if_pos hv,hermiteMeshCoefficient]
        change |hermiteSpectralTerm n (spectralMeshDegreeAt forward n j) d x y| ≤ _
        have hOff := hermiteMeshCoefficient_offset forward j hv
        apply hermiteSpectralTerm_tail
        cases forward
        · exact Or.inl ⟨by simpa only [Bool.false_eq_true,if_false] using hDirection,
            by
              simp only [hOff,Bool.false_eq_true,if_false,add_mul,one_mul]
              linarith only [hR,(hermiteEdgeStep_pos hn).le]⟩
        · exact Or.inr ⟨by simpa only [if_true] using hDirection,
            by
              simp only [hOff,if_true,neg_mul]
              linarith only [hR]⟩
      · simp [f,F,hv,hermiteMeshCoefficient]
    · simp only [f,if_neg hR]
      exact mul_nonneg (Real.exp_nonneg _) (hF j)
  have hSum := absSum_spectralTerm_eq_diagonal_sum hn hD x y
  have hS := summable_valid_spectralDegrees forward n hSum
  have hFs : Summable (fun j => E*F j) := hS.mul_left E
  have hfs : Summable f := hFs.of_nonneg_of_le (fun j => by unfold f; split <;> positivity) hBound
  have h_le := hfs.tsum_le_tsum hBound hFs
  rw [tsum_mul_left] at h_le
  have hS_le := sum_valid_spectralDegrees_le forward n hM hSum
  calc
    _ = h*(∑' j, f j) := rfl
    _ ≤ h*(E*(∑' j, F j)) := mul_le_mul_of_nonneg_left h_le (hermiteEdgeStep_pos hn).le
    _ ≤ h*(E*(∑' j, M j)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hS_le (Real.exp_nonneg _)) (hermiteEdgeStep_pos hn).le
    _ = _ := by ring

/-- The integrated remainder outside a compact spectral window is
exponentially small, uniformly at large matrix sizes. -/
theorem exists_integral_hermiteMeshTerm_tail (forward : Bool) (d D x y : ℝ)
    (hDirection : if forward then D ≤ d else d ≤ D) (hD : 0 < D) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ R ≥ 0,
      |∫ z in Ioi R, hermiteMeshTerm forward n d x y z| ≤
        C*Real.exp (-|D-d| *(R-1)) := by
  obtain ⟨C,hC,hBound⟩ := exists_hermiteSpectralTerm_abs_sum_bound hD x y
  refine ⟨C,hC,?_⟩
  have hd : forward = true → 0 < d := by
    intro hf
    subst forward
    exact hD.trans_le hDirection
  have hH := tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds
  filter_upwards [eventually_gt_atTop 0,hBound,hH.eventually_le_const zero_lt_one] with n hn hN hh
  intro R hR
  let h := hermiteEdgeStep n
  let I (j : ℕ) := if R-1 ≤ (j:ℝ)*h then |hermiteMeshCoefficient forward n d x y j| else 0
  have hI : ∀ j, 0 ≤ I j := fun j => by unfold I; split <;> positivity
  have hSi := summable_abs_hermiteMeshCoefficient forward hn hd x y
  have hABS : Summable (fun j => |I j|) := by
    apply hSi.of_nonneg_of_le (fun _ => abs_nonneg _)
    intro j
    rw [abs_of_nonneg (hI j)]
    unfold I
    split <;> simp
  have hInd : IntegrableOn (fun z => I (spectralMeshIndex h z)) (Ici (0:ℝ)) :=
    interval_spectralMesh_integrable (hermiteEdgeStep_pos hn) hABS
  have hG := integrableOn_hermiteMeshTerm forward hn hd x y
  have hSub : Ioi R ⊆ Ici (0:ℝ) := fun z hz => hR.trans hz.le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z in Ioi R, I (spectralMeshIndex h z) := by
      apply integral_mono_ae ((hG.mono_set hSub).norm) (hInd.mono_set hSub)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
      have hZ : R < z := hz
      have hf := Nat.lt_floor_add_one (z/h)
      have hf' := (div_lt_iff₀ (hermiteEdgeStep_pos hn)).mp hf
      have hIdx : R-1 ≤ (spectralMeshIndex h z:ℝ)*h := by
        dsimp only [spectralMeshIndex]
        change h ≤ 1 at hh
        nlinarith only [hZ,hf',hh]
      rw [Real.norm_eq_abs,hermiteMeshTerm_eq_coefficient]
      change _ ≤ if R-1 ≤ (spectralMeshIndex h z:ℝ)*h then
        |hermiteMeshCoefficient forward n d x y (spectralMeshIndex h z)| else 0
      rw [if_pos hIdx]
    _ ≤ ∫ z in Ici (0:ℝ), I (spectralMeshIndex h z) :=
      setIntegral_mono_set hInd (ae_of_all _ fun z => hI _) (ae_of_all _ hSub)
    _ = h*(∑' j, I j) := integral_spectralMesh (hermiteEdgeStep_pos hn) I hABS
    _ ≤ _ := (hermiteMeshCoefficient_spectral_majorant forward d D x y R hDirection hD hn).trans
      ((mul_le_mul_of_nonneg_left hN (Real.exp_nonneg _)).trans_eq (mul_comm _ _))

end

end AggarwalHuang

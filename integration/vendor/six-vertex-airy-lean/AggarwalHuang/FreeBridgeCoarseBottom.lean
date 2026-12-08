import AggarwalHuang.FreeBridgeLowerEnvelope
import AggarwalHuang.HermitianBridgeSharpSpectrumTail

/-!
# A coarse all-time lower bound for the bottom free bridge

The actual Hermitian bridge spectrum bounds the bottom curve of every
free ordered bridge with lower bounded endpoints.  On time windows at
most `A n^(1/3)`, its Brownian fluctuation costs at most
`4 sqrt(A) n^(2/3)` once `n ≥ 4`.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

theorem freeBridge_coarse_bottom_lowerTail_with_noise :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ), K ≤ m+1 → ∀ (T B M : ℝ), 0 < T → 0 ≤ B →
        ∀ {x y : Fin (m+1) → ℝ}, StrictAnti x → StrictAnti y →
          (∀ i, -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*x i) →
          (∀ i, -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*y i) →
          freeOrderedBridgeMeasure x y
            {p | ∃ t : UnitTime, Real.sqrt T*p (Fin.last m) t <
              -M-B*((m+1:ℕ):ℝ)^(2/3:ℝ)-Real.sqrt T*(3*Real.sqrt ((m+1:ℕ):ℝ)+2)} ≤
                ENNReal.ofReal (C*Real.exp (-(1/5:ℝ)*((m+1:ℕ):ℝ))) := by
  obtain ⟨C,hC,hTail⟩ := exists_hermitianBridgeEigenMeasure_sharpSpectrumTail_explicit
  let Q := 5*(|Real.log (4*C)|+1)
  let K := max 1 ⌈Q⌉₊
  refine ⟨K,le_max_left _ _,2*C,by positivity,?_⟩
  intro m hm T B M hT hB x y hx hy hX hY
  let N : ℕ := m+1
  let ε := C*Real.exp (-(1/5:ℝ)*(N:ℝ))
  let r := 3*Real.sqrt (N:ℝ)
  let R := r+1
  let H := (M+B*(N:ℝ)^(2/3:ℝ))/Real.sqrt T
  have hS : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hLarge : Q ≤ (N:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 1 ⌈Q⌉₊).trans hm)
  have hε : 0 < ε := mul_pos hC (Real.exp_pos _)
  have hεSmall : ε < 1/4 := by
    have hExp : -(1/5:ℝ)*(N:ℝ) < -Real.log (4*C) := by
      dsimp only [Q] at hLarge
      linarith only [hLarge,le_abs_self (Real.log (4*C))]
    calc
      _ < C*Real.exp (-Real.log (4*C)) := mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr hExp) hC
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity : 0<4*C)]; field_simp
  have hDepth (i : Fin (m+1)) : ((i.val:ℝ)+1)^(2/3:ℝ) ≤ (N:ℝ)^(2/3:ℝ) := by
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast i.isLt
    · norm_num
  have hEndpoint (z : Fin (m+1) → ℝ)
      (hZ : ∀ i, -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*z i) : ∀ i, -H ≤ z i := by
    intro i
    have hD := mul_le_mul_of_nonneg_left (hDepth i) hB
    have hLow : -(M+B*(N:ℝ)^(2/3:ℝ)) ≤ Real.sqrt T*z i := by
      linarith only [hZ i,hD]
    change -((M+B*(N:ℝ)^(2/3:ℝ))/Real.sqrt T) ≤ z i
    rw [←neg_div]
    exact (div_le_iff₀ hS).mpr (by linarith only [hLow])
  have hBase := freeBridge_lowerEnvelope_tail hx hy (hEndpoint x hX) (hEndpoint y hY)
    (r:=r) (R:=R) (ε:=ε) (by dsimp only [R]; linarith) hε hεSmall (hTail N)
  have hSub : {p : Block m | ∃ t : UnitTime, Real.sqrt T*p (Fin.last m) t <
      -M-B*(N:ℝ)^(2/3:ℝ)-Real.sqrt T*(3*Real.sqrt (N:ℝ)+2)} ⊆
      {p : Block m | ∃ t : UnitTime, p (Fin.last m) t < -(H+1+R)} := by
    rintro p ⟨t,ht⟩
    refine ⟨t,?_⟩
    have hHeight : -M-B*(N:ℝ)^(2/3:ℝ)-Real.sqrt T*(3*Real.sqrt (N:ℝ)+2) =
        Real.sqrt T*(-(H+1+R)) := by
      dsimp only [H,R,r]
      field_simp [hS.ne']
      ring
    rw [hHeight] at ht
    exact (mul_lt_mul_iff_right₀ hS).mp ht
  refine (measure_mono hSub).trans (hBase.trans_eq ?_)
  congr 1
  dsimp only [ε,N]
  ring

theorem coarse_bottom_noise_le {A T N : ℝ} (hA : 0 ≤ A) (hN : 4 ≤ N)
    (hT : T ≤ A*N^(1/3:ℝ)) :
    Real.sqrt T*(3*Real.sqrt N+2) ≤ 4*Real.sqrt A*N^(2/3:ℝ) := by
  have hNP : 0 < N := by linarith only [hN]
  have hSqrtN : 2 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hN
    have hFour : Real.sqrt (4:ℝ)=2 := by
      simpa only [show (2:ℝ)^2=4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ)≤2)
    rw [hFour] at h
    exact h
  have hThird : Real.sqrt (N^(1/3:ℝ)) = N^(1/6:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hNP.le]
    norm_num
  have hSqrtT : Real.sqrt T ≤ Real.sqrt A*N^(1/6:ℝ) := by
    have h := Real.sqrt_le_sqrt hT
    rwa [Real.sqrt_mul hA,hThird] at h
  have hPowers : N^(1/6:ℝ)*Real.sqrt N=N^(2/3:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hNP]
    norm_num
  calc
    _ ≤ (Real.sqrt A*N^(1/6:ℝ))*(3*Real.sqrt N+2) :=
      mul_le_mul_of_nonneg_right hSqrtT (by positivity)
    _ ≤ (Real.sqrt A*N^(1/6:ℝ))*(4*Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (by linarith only [hSqrtN]) (by positivity)
    _ = _ := by rw [show (Real.sqrt A*N^(1/6:ℝ))*(4*Real.sqrt N)=
      4*Real.sqrt A*(N^(1/6:ℝ)*Real.sqrt N) by ring,hPowers]

theorem freeBridge_coarse_bottom_lowerTail :
    ∃ K : ℕ, 4 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ), K ≤ m+1 → ∀ (A T B M : ℝ), 0 ≤ A → 0 < T → 0 ≤ B →
        T ≤ A*((m+1:ℕ):ℝ)^(1/3:ℝ) →
        ∀ {x y : Fin (m+1) → ℝ}, StrictAnti x → StrictAnti y →
          (∀ i, -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*x i) →
          (∀ i, -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*y i) →
          freeOrderedBridgeMeasure x y {p | ∃ t : UnitTime, Real.sqrt T*p (Fin.last m) t <
              -M-(B+4*Real.sqrt A)*((m+1:ℕ):ℝ)^(2/3:ℝ)} ≤
            ENNReal.ofReal (C*Real.exp (-(1/5:ℝ)*((m+1:ℕ):ℝ))) := by
  obtain ⟨K,hK,C,hC,hTail⟩ := freeBridge_coarse_bottom_lowerTail_with_noise
  refine ⟨max 4 K,le_max_left _ _,C,hC,?_⟩
  intro m hm A T B M hA hT hB hTn x y hx hy hX hY
  have hN : (4:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (le_max_left 4 K).trans hm
  have hNoise := coarse_bottom_noise_le hA hN hTn
  refine (measure_mono (t := {p : Block m | ∃ t : UnitTime, Real.sqrt T*p (Fin.last m) t <
      -M-B*((m+1:ℕ):ℝ)^(2/3:ℝ)-Real.sqrt T*(3*Real.sqrt ((m+1:ℕ):ℝ)+2)}) ?_).trans
    (hTail m ((le_max_right _ _).trans hm) T B M hT hB hx hy hX hY)
  rintro p ⟨t,ht⟩
  exact ⟨t,ht.trans_le (by nlinarith only [hNoise])⟩

theorem four_mul_sqrt_le_two_sq_add_three {A : ℝ} (hA : 0 ≤ A) :
    4*Real.sqrt A ≤ 2*A^2+3 := by
  nlinarith only [Real.sq_sqrt hA,sq_nonneg (Real.sqrt A-1),sq_nonneg (A-1/2)]

/-- The bottom bound with the literal coefficient `2A²+B+3` from
Lemma 4.35.  Its failure is exponentially small in the number of paths. -/
theorem freeBridge_coarse_bottom_lowerTail_paperConstant :
    ∃ K : ℕ, 4 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ), K ≤ m+1 → ∀ (A T B M : ℝ), 0 ≤ A → 0 < T → 0 ≤ B →
        T ≤ A*((m+1:ℕ):ℝ)^(1/3:ℝ) →
        ∀ {x y : Fin (m+1) → ℝ}, StrictAnti x → StrictAnti y →
          (∀ i, -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*x i) →
          (∀ i, -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*y i) →
          freeOrderedBridgeMeasure x y {p | ∃ t : UnitTime, Real.sqrt T*p (Fin.last m) t <
              -M-(2*A^2+B+3)*((m+1:ℕ):ℝ)^(2/3:ℝ)} ≤
            ENNReal.ofReal (C*Real.exp (-(1/5:ℝ)*((m+1:ℕ):ℝ))) := by
  obtain ⟨K,hK,C,hC,hTail⟩ := freeBridge_coarse_bottom_lowerTail
  refine ⟨K,hK,C,hC,?_⟩
  intro m hm A T B M hA hT hB hTn x y hx hy hX hY
  have hCoeff : B+4*Real.sqrt A ≤ 2*A^2+B+3 := by
    linarith only [four_mul_sqrt_le_two_sq_add_three hA]
  have hHeight : -M-(2*A^2+B+3)*((m+1:ℕ):ℝ)^(2/3:ℝ) ≤
      -M-(B+4*Real.sqrt A)*((m+1:ℕ):ℝ)^(2/3:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hCoeff
      (Real.rpow_nonneg (Nat.cast_nonneg (m+1)) (2/3:ℝ))]
  refine (measure_mono (t:={p : Block m | ∃ t : UnitTime, Real.sqrt T*p (Fin.last m) t <
      -M-(B+4*Real.sqrt A)*((m+1:ℕ):ℝ)^(2/3:ℝ)}) ?_).trans
    (hTail m hm A T B M hA hT hB hTn hx hy hX hY)
  rintro p ⟨t,ht⟩
  exact ⟨t,ht.trans_le hHeight⟩

end
end AggarwalHuang

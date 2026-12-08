import AggarwalHuang.DysonVerticalPhase
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Proper growth of the finite-source phase at complex infinity

The quadratic term dominates the principal logarithms uniformly in
the direction of escape. Consequently a bounded phase excludes complex
infinity, including along a prescribed imaginary-phase level.
-/

namespace AggarwalHuang

open Complex Set Filter

noncomputable section

theorem norm_complex_log_le_norm_add_pi {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖Complex.log w‖ ≤ ‖w‖+Real.pi := by
  calc
    _ ≤ |(Complex.log w).re|+|(Complex.log w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = Real.log ‖w‖+|Complex.arg w| := by
      rw [Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg hw)]
    _ ≤ ‖w‖+Real.pi := add_le_add (Real.log_le_self (norm_nonneg w)) (Complex.abs_arg_le_pi w)

theorem norm_finiteDysonPhase_lower_bound {n : ℕ} {t E A : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A) {w : ℂ}
    (hwSource : 1+A ≤ ‖w‖) (hwE : 2*|E| ≤ ‖w‖) :
    ‖w‖^2/(8*t)-(n:ℝ)*(‖w‖+A+Real.pi) ≤ ‖finiteDysonPhase t E x w‖ := by
  have hDiff (i : Fin n) : 1 ≤ ‖w-(x i:ℂ)‖ := by
    have h := norm_sub_norm_le w (x i:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    linarith only [hwSource,hx i,h]
  have hLog : ‖∑ i,Complex.log (w-(x i:ℂ))‖ ≤ (n:ℝ)*(‖w‖+A+Real.pi) := by
    calc
      _ ≤ ∑ i,‖Complex.log (w-(x i:ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (‖w‖+A+Real.pi) := Finset.sum_le_sum fun i _ =>
        (norm_complex_log_le_norm_add_pi (hDiff i)).trans
          (add_le_add_left ((norm_sub_le w (x i:ℂ)).trans
            (by simpa only [Complex.norm_real,Real.norm_eq_abs] using add_le_add_right (hx i) ‖w‖)) _)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hE : ‖w‖/2 ≤ ‖w-(E:ℂ)‖ := by
    have h := norm_sub_norm_le w (E:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    linarith only [hwE,h]
  have hQ : ‖w‖^2/(8*t) ≤ ‖(w-(E:ℂ))^2/((2*t:ℝ):ℂ)‖ := by
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*t)]
    have hSq := pow_le_pow_left₀ (by positivity : 0≤‖w‖/2) hE 2
    calc
      _ = (‖w‖/2)^2/(2*t) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hSq (by positivity : 0≤2*t)
  have h := norm_sub_norm_le ((w-(E:ℂ))^2/((2*t:ℝ):ℂ))
    (-(∑ i,Complex.log (w-(x i:ℂ))))
  rw [norm_neg,sub_neg_eq_add] at h
  exact (sub_le_sub hQ hLog).trans h

theorem exists_norm_finiteDysonPhase_ge_norm {n : ℕ} {t : ℝ} (ht : 0 < t)
    (E : ℝ) (x : Fin n → ℝ) :
    ∃ R : ℝ,∀ w : ℂ,R ≤ ‖w‖ → ‖w‖ ≤ ‖finiteDysonPhase t E x w‖ := by
  let A := ∑ i,|x i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx (i : Fin n) : |x i| ≤ A :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  let C := (n:ℝ)*(A+Real.pi)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let R := max (1+A) (max (2*|E|) (16*t*((n:ℝ)+1)+16*t*C+1))
  refine ⟨R,?_⟩
  intro w hw
  have hSource : 1+A ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hWE : 2*|E| ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have hLarge : 16*t*((n:ℝ)+1)+16*t*C+1 ≤ ‖w‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have hW : 0 ≤ ‖w‖ := norm_nonneg w
  have hWone : 1 ≤ ‖w‖ := by linarith only [hSource,hA]
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hL₁ : 16*t*((n:ℝ)+1) ≤ ‖w‖ := by nlinarith only [hLarge,mul_nonneg ht.le hC]
  have hL₂ : 16*t*C ≤ ‖w‖ := by nlinarith only [hLarge,mul_nonneg ht.le (add_nonneg hN zero_le_one)]
  have hSq₁ := mul_le_mul_of_nonneg_right hL₁ hW
  have hSq₂ := (mul_le_mul_of_nonneg_left hWone (mul_nonneg ht.le hC))
  have hSq₃ := mul_le_mul_of_nonneg_right hL₂ hW
  have hPoly : ‖w‖ ≤ ‖w‖^2/(8*t)-(n:ℝ)*(‖w‖+A+Real.pi) := by
    rw [le_sub_iff_add_le]
    apply (le_div_iff₀ (by positivity : 0<8*t)).mpr
    dsimp only [C] at hSq₁ hSq₂ hSq₃
    nlinarith only [hSq₁,hSq₂,hSq₃]
  exact hPoly.trans (norm_finiteDysonPhase_lower_bound ht x hx hSource hWE)

theorem tendsto_norm_finiteDysonPhase_cobounded_atTop {n : ℕ} {t : ℝ} (ht : 0 < t)
    (E : ℝ) (x : Fin n → ℝ) :
    Tendsto (fun w : ℂ => ‖finiteDysonPhase t E x w‖) (Bornology.cobounded ℂ) atTop := by
  obtain ⟨R,hR⟩ := exists_norm_finiteDysonPhase_ge_norm ht E x
  exact tendsto_atTop_mono' _ ((eventually_cobounded_le_norm R).mono hR) tendsto_norm_cobounded_atTop

theorem exists_norm_bound_of_finiteDysonPhase_norm_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (E : ℝ) (x : Fin n → ℝ) (M : ℝ) :
    ∃ R : ℝ,0 ≤ R ∧ ∀ w : ℂ,‖finiteDysonPhase t E x w‖ ≤ M → ‖w‖ ≤ R := by
  obtain ⟨R,hR⟩ := exists_norm_finiteDysonPhase_ge_norm ht E x
  refine ⟨max 0 (max R M),le_max_left _ _,?_⟩
  intro w hw
  by_cases hLarge : R ≤ ‖w‖
  · exact ((hR w hLarge).trans hw).trans ((le_max_right R M).trans (le_max_right _ _))
  · exact (le_of_not_ge hLarge).trans ((le_max_left R M).trans (le_max_right _ _))

theorem isBounded_finiteDysonPhase_norm_sublevel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (E : ℝ) (x : Fin n → ℝ) (M : ℝ) :
    Bornology.IsBounded {w : ℂ | ‖finiteDysonPhase t E x w‖ ≤ M} := by
  obtain ⟨R,-,hR⟩ := exists_norm_bound_of_finiteDysonPhase_norm_le ht E x M
  apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := R)).subset
  intro w hw
  simpa only [Metric.mem_closedBall,dist_zero_right] using hR w hw

theorem isBounded_finiteDysonPhase_strip {n : ℕ} {t : ℝ} (ht : 0 < t)
    (E : ℝ) (x : Fin n → ℝ) (a b θ : ℝ) :
    Bornology.IsBounded {w : ℂ | (finiteDysonPhase t E x w).re ∈ Icc a b ∧
      (finiteDysonPhase t E x w).im=θ} := by
  apply (isBounded_finiteDysonPhase_norm_sublevel ht E x (|a|+|b|+|θ|)).subset
  intro w hw
  have hRe : |(finiteDysonPhase t E x w).re| ≤ |a|+|b| := by
    rw [abs_le]
    constructor <;> linarith only [hw.1.1,hw.1.2,neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [hw.2]; exact add_le_add_left hRe _)

end
end AggarwalHuang

module

public import HalfSpaceKPZ.Probability.DyadicMidpointChaining
public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The square-root logarithmic modulus from dyadic midpoint defects -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ

private theorem dyadic_weight_le_geometric {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (j : ℕ) :
    ((1/2:ℝ)^(1/2:ℝ))^j * sqrt ((j:ℝ)+1) ≤
      (sqrt g)⁻¹ * ((1/2:ℝ)^(1/2-g))^j := by
  have hLog : (1:ℝ) ≤ 2*log 2 := by linarith [log_two_gt_d9]
  have h₀ : g*((j:ℝ)+1) ≤ exp (2*g*(j:ℝ)*log 2) := by
    calc
      _ ≤ 1+g*(j:ℝ) := by nlinarith only [hg₁]
      _ ≤ exp (g*(j:ℝ)) := (add_comm _ _).trans_le (add_one_le_exp _)
      _ ≤ _ := exp_le_exp.mpr (by
        have he := mul_le_mul_of_nonneg_right hLog (show 0 ≤ g*(j:ℝ) by positivity)
        linarith only [he])
  have hS := sqrt_le_sqrt h₀
  have hExp : exp (2*g*(j:ℝ)*log 2) = (exp (g*(j:ℝ)*log 2))^2 := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [sqrt_mul hg.le, hExp, sqrt_sq (exp_nonneg _)] at hS
  have hS' : sqrt ((j:ℝ)+1) ≤ (sqrt g)⁻¹*exp (g*(j:ℝ)*log 2) := by
    apply (le_inv_mul_iff₀ (sqrt_pos.mpr hg)).mpr
    exact hS
  have hr : ((1/2:ℝ)^(1/2:ℝ))^j * exp (g*(j:ℝ)*log 2) = ((1/2:ℝ)^(1/2-g))^j := by
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2), ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),
      rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2), rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),← exp_add]
    have hLog' : log (1/2:ℝ) = -log 2 := by rw [one_div,log_inv]
    rw [hLog']
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left hS' (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_comm (((1/2:ℝ)^(1/2:ℝ))^j) ((sqrt g)⁻¹),mul_assoc,hr]

/-- Dyadic midpoint defects at the Brownian scale give the critical
square-root logarithmic modulus on the unit interval. -/
theorem exists_dyadic_sqrt_log_modulus_of_chordDefect_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), Continuous f → f 0 = f 1 → ∀ B ≥ 0,
      (∀ (n : ℕ) (j : ℤ), 0 ≤ j → j < ((2^n:ℕ):ℤ) →
        |dyadicMidpointChordDefect f n j| ≤ B*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1)) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        dist (f s) (f t) ≤ C*B*sqrt (dist s t*(1-log (dist s t))) := by
  let r₀ := (1/2:ℝ)^(1/2:ℝ)
  let r₁ := (1/2:ℝ)^(1/4:ℝ)
  have hr₀ : (1/2:ℝ) < r₀ := by
    unfold r₀
    calc
      _ = (1/2:ℝ)^(1:ℝ) := (rpow_one _).symm
      _ < _ := rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  have hr₁ : r₁ < 1 := Real.rpow_lt_one (x := (1/2:ℝ)) (z := (1/4:ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hr₁₀ : 0 < r₁ := rpow_pos_of_pos (by norm_num) _
  let D := 1+2*r₁/(1-r₁)
  let C := 4*D*exp (1/4)/(r₀-1/2)
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro f hf hEnds B hB hDef s hs t ht
  let x := dist s t
  by_cases h : s = t
  · subst t
    simp
  have hx : 0 < x := dist_pos.mpr h
  have hx₁ : x ≤ 1 := by
    change dist s t ≤ 1
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hs.1,ht.2], by linarith [hs.2,ht.1]⟩
  have hLog : log x ≤ 0 := log_nonpos hx.le hx₁
  have hLog₀ : 0 < 1-log x := by linarith
  let g := 1/(4*(1-log x))
  let α := 1/2-g
  let r := (1/2:ℝ)^α
  have hg : 0 < g := by unfold g; positivity
  have hg₁ : g ≤ 1/4 := by
    unfold g
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hR₀ : r₀ ≤ r := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (show α ≤ 1/2 by dsimp [α]; linarith)
  have hR₁ : r ≤ r₁ := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (show (1/4:ℝ) ≤ α by dsimp [α]; linarith)
  have hr : 0 < r := rpow_pos_of_pos (by norm_num) _
  have hr' := hR₁.trans_lt hr₁
  let W := B*(sqrt g)⁻¹
  let M := W/(r₀-1/2)
  have hW : 0 ≤ W := by unfold W; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hMW : W ≤ M*(r-1/2) := by
    have he : M*(r₀-1/2) = W := div_mul_cancel₀ _ (sub_pos.mpr hr₀).ne'
    rw [← he]
    gcongr
  have hMid (n : ℕ) (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j < ((2^n:ℕ):ℤ)) :
      |dyadicMidpointChordDefect f n j| ≤ W*r^n := by
    refine (hDef n j hj₀ hj₁).trans ?_
    let hm := dyadic_weight_le_geometric hg (hg₁.trans (by norm_num)) n
    unfold W
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hB
  have hHolder := dyadic_holder_bound_of_chordDefect_le f hf hM hα hr hr'
    (le_refl r) hMW (by rw [hEnds,dist_self]; exact hM) hMid s hs t ht
  have hCoeff : M+2*(M*r)/(1-r) ≤ M*D := by
    have he : 2*(M*r)/(1-r) = 2*M*(r/(1-r)) := by ring
    rw [he,show M*D = M+2*M*(r₁/(1-r₁)) by dsimp [D]; ring]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_iff₀ (sub_pos.mpr hr') (sub_pos.mpr hr₁)).mpr
    nlinarith only [hR₁]
  have hTwo : (2:ℝ)^α ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [α]; linarith)
      _ = _ := rpow_one _
  have hXp : x^α ≤ sqrt x*exp (1/4) := by
    have hAux : -g*log x ≤ 1/4 := by
      rw [show -g*log x = -log x/(4*(1-log x)) by dsimp [g]; ring]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    rw [show α = (1/2:ℝ)+(-g) by unfold α; ring, rpow_add hx, sqrt_eq_rpow,
      rpow_def_of_pos hx (-g)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simpa only [mul_comm] using hAux)) (by positivity)
  have hInv : (sqrt g)⁻¹ = 2*sqrt (1-log x) := by
    rw [← sqrt_inv]
    have he : g⁻¹ = 4*(1-log x) := by dsimp [g]; rw [one_div,inv_inv]
    rw [he,sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show sqrt (4:ℝ) = 2 from (show (4:ℝ) = 2^2 by norm_num) ▸ sqrt_sq (by norm_num)]
  change dist (f s) (f t) ≤ C*B*sqrt (x*(1-log x))
  refine hHolder.trans ?_
  calc
    (M+2*(M*r)/(1-r))*2^α*x^α ≤ (M*D)*2*(sqrt x*exp (1/4)) := by
      gcongr
    _ = _ := by
      rw [sqrt_mul hx.le]
      unfold C M W
      rw [hInv]
      ring

/-- Gaussian bounds for the normalized dyadic midpoint defects give an
exponential tail for the critical modulus constant. -/
theorem exists_measure_dyadic_critical_modulus_bad_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (f : Ω → ℝ → ℝ) (_hCont : ∀ ω, Continuous (f ω)) (_hEnds : ∀ ω, f ω 0 = f ω 1)
      (L d B : ℝ), 0 ≤ L → 0 < d → 0 ≤ B → log 4 ≤ d*B^2 →
      (∀ (n : ℕ) (j : ℤ), 0 ≤ j → j < ((2^n:ℕ):ℤ) →
        μ {ω | B*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1) < |dyadicMidpointChordDefect (f ω) n j|} ≤
          ENNReal.ofReal (L*exp (-d*B^2*((n:ℝ)+1)))) →
      μ {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
        C*B*sqrt (dist s t*(1-log (dist s t))) < dist (f ω s) (f ω t)} ≤
          ENNReal.ofReal (2*L*exp (-d*B^2)) := by
  obtain ⟨C,hC,hMod⟩ := exists_dyadic_sqrt_log_modulus_of_chordDefect_le
  refine ⟨C,hC,?_⟩
  intro Ω _ μ f hCont hEnds L d B hL hd hB hBig hTail
  let E (n : ℕ) (i : Fin (2^n)) : Set Ω :=
    {ω | B*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1) <
      |dyadicMidpointChordDefect (f ω) n (i.val:ℤ)|}
  have hSub : {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      C*B*sqrt (dist s t*(1-log (dist s t))) < dist (f ω s) (f ω t)} ⊆ ⋃ n, ⋃ i, E n i := by
    rintro ω ⟨s,hs,t,ht,hBad⟩
    by_contra ho
    have hBounds (n : ℕ) (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j < ((2^n:ℕ):ℤ)) :
        |dyadicMidpointChordDefect (f ω) n j| ≤ B*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1) := by
      by_contra! h
      have hEq := Int.toNat_of_nonneg hj₀
      let i : Fin (2^n) := ⟨j.toNat, by exact_mod_cast hEq ▸ hj₁⟩
      apply ho (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i, ?_⟩⟩)
      change _ < |dyadicMidpointChordDefect (f ω) n (j.toNat:ℤ)|
      rwa [hEq]
    exact hBad.not_ge (hMod (f ω) (hCont ω) (hEnds ω) B hB hBounds s hs t ht)
  let r := 2*exp (-d*B^2)
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr : r ≤ 1/2 := by
    have he : exp (-d*B^2) ≤ (1/4:ℝ) := by
      have h := exp_le_exp.mpr (show -d*B^2 ≤ -log 4 by linarith only [hBig])
      rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 4)] at h
      simpa only [one_div] using h
    unfold r
    linarith
  let A := L*exp (-d*B^2)
  have hA : 0 ≤ A := mul_nonneg hL (exp_nonneg _)
  have hLevel (n : ℕ) : μ (⋃ i, E n i) ≤ ENNReal.ofReal (A*r^n) := by
    refine (measure_iUnion_fintype_le μ (E n)).trans
      ((Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (L*exp (-d*B^2*((n:ℝ)+1))))
        fun i _ ↦ ?_).trans_eq ?_)
    · exact hTail n (i.val:ℤ) (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      have he : exp (-d*B^2*((n:ℝ)+1)) = exp (-d*B^2)*(exp (-d*B^2))^n := by
        rw [← exp_natCast_mul,← exp_add]
        congr 1
        ring
      rw [he]
      unfold A r
      rw [mul_pow]
      ring
  refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ((tsum_le_tsum hLevel).trans ?_))
  have hr₁ : r < 1 := hr.trans_lt (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hA (pow_nonneg hr₀ n))
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left A),tsum_mul_left,
    tsum_geometric_of_lt_one hr₀ hr₁]
  apply ENNReal.ofReal_le_ofReal
  change A*(1-r)⁻¹ ≤ 2*L*exp (-d*B^2)
  rw [show 2*L*exp (-d*B^2) = A*2 by dsimp [A]; ring]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [← one_div]
  exact (div_le_iff₀ (sub_pos.mpr hr₁)).mpr (by linarith)

end HalfSpaceKPZ

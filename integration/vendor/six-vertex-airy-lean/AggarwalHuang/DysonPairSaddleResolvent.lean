import AggarwalHuang.DysonPairSaddlePhase
import AggarwalHuang.VerticalContourIntegrationByParts

/-!
# The removable local pole on transverse saddle contours
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

/-- The two tilted local contours remain uniformly transverse at their
common saddle. -/
theorem abs_parameter_le_pairRay_distance (u v q r : ℝ) :
    |q| ≤ 2*‖dysonPairSaddleRay 1 u v q-dysonPairSaddleRay (-1) u v r‖ := by
  let z := dysonPairSaddleRay 1 u v q-dysonPairSaddleRay (-1) u v r
  have hRe : z.re=(q+r)/2 := by
    simp only [z,dysonPairSaddleRay,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_self,add_zero,one_mul,neg_one_mul]
    ring
  have hIm : z.im=q-r := by
    simp only [z,dysonPairSaddleRay,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,
      add_zero,zero_add,one_mul,neg_one_mul]
    ring
  have hEq : q=z.re+z.im/2 := by rw [hRe,hIm]; ring
  change |q|≤2*‖z‖
  have hBound := (abs_add_le z.re (z.im/2)).trans
    (add_le_add (Complex.abs_re_le_norm z) (by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]))
  rw [← hEq] at hBound
  linarith only [hBound,norm_nonneg z,Complex.abs_im_le_norm z]

theorem pairRay_eq_iff_parameters_zero (u v q r : ℝ) :
    dysonPairSaddleRay 1 u v q=dysonPairSaddleRay (-1) u v r ↔ q=0 ∧ r=0 := by
  constructor
  · intro he
    have hQ := abs_parameter_le_pairRay_distance u v q r
    rw [he,sub_self,norm_zero,mul_zero] at hQ
    have hq : q=0 := abs_eq_zero.mp (le_antisymm hQ (abs_nonneg q))
    have hi := congrArg Complex.im he
    simp only [dysonPairSaddleRay,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add] at hi
    exact ⟨hq,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    simp [dysonPairSaddleRay]

/-- The derivative of the phase carries a factor equal to displacement
from the saddle, with a bound independent of the saddle height. -/
theorem norm_dysonPhaseDeriv_pairRay_le {n : ℕ} {x : Fin n → ℝ}
    {t u v q : ℝ} (ht : 0<t) (hv : 0<v) (hM : dysonHeightMass x u v=t⁻¹)
    (hD : ∀ i, (1/2:ℝ)≤dysonDistanceSq (u-x i) v)
    (hp : ∀ i, (1/2:ℝ)≤u+q/2-x i) :
    let w := dysonPairSaddleRay 1 u v q
    let y := dysonGraphEdge t x u v
    ‖(w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹‖ ≤
      16*(n:ℝ) * |q| * (v+|q|) := by
  intro w y
  let z := (u:ℂ)+(v:ℂ)*I
  let z' := (u:ℂ)-(v:ℂ)*I
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  have hwRe (i : Fin n) : (w-(x i:ℂ)).re=u+q/2-x i := by
    simp [w,dysonPairSaddleRay,Complex.add_re,Complex.mul_re,Complex.sub_re]
  have hwN (i : Fin n) : (1/2:ℝ)≤‖w-(x i:ℂ)‖ :=
    (hp i).trans ((hwRe i) ▸ Complex.re_le_norm _)
  have hwNe (i : Fin n) : w≠(x i:ℂ) := by
    intro he
    have h := hwN i
    rw [he,sub_self,norm_zero] at h
    norm_num at h
  have hFactor := dysonPhaseDeriv_eq_conj_pair x ht hv hM w hwNe
  change (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹ =
    (w-z)*(w-z')*∑ i, (((D i:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹ at hFactor
  have hS : ‖∑ i, (((D i:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹‖ ≤ 4*(n:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i : Fin n, ‖(((D i:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹‖) ≤ ∑ _i : Fin n, (4:ℝ) :=
        Finset.sum_le_sum fun i _ => by
          rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hD i]:0≤D i)]
          have hI : (1/4:ℝ)≤D i*‖w-(x i:ℂ)‖ :=
            by
              have hh := mul_le_mul (hD i) (hwN i) (by norm_num : (0:ℝ)≤1/2)
                (by change 0≤dysonDistanceSq _ _; linarith [hD i])
              norm_num at hh
              exact hh
          simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/4) hI
      _ = _ := by simp; ring
  have h1 : ‖w-z‖ ≤ 2*|q| := by
    have hEq : w-z=((q/2:ℝ):ℂ)+(q:ℂ)*I := by
      unfold w z dysonPairSaddleRay
      push_cast
      ring
    rw [hEq]
    have h := norm_add_le ((q/2:ℝ):ℂ) ((q:ℂ)*I)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,abs_nonneg q]
  have h2 : ‖w-z'‖ ≤ 2*(v+|q|) := by
    have hEq : w-z'=(w-z)+((2*v:ℝ):ℂ)*I := by
      unfold z z'
      push_cast
      ring
    rw [hEq]
    have h := norm_add_le (w-z) (((2*v:ℝ):ℂ)*I)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos hv,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,h1]
  rw [hFactor,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    hS (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- After one integration by parts, the simple resolvent pole is
canceled by the phase derivative on the two transverse local paths. -/
theorem norm_dysonPhaseDeriv_div_pairRay_le {n : ℕ} {x : Fin n → ℝ}
    {t u v q r : ℝ} (ht : 0<t) (hv : 0<v) (hM : dysonHeightMass x u v=t⁻¹)
    (hD : ∀ i, (1/2:ℝ)≤dysonDistanceSq (u-x i) v)
    (hp : ∀ i, (1/2:ℝ)≤u+q/2-x i) :
    let w := dysonPairSaddleRay 1 u v q
    let z := dysonPairSaddleRay (-1) u v r
    let y := dysonGraphEdge t x u v
    ‖((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z)‖ ≤
      32*(n:ℝ)*(v+|q|) := by
  intro w z y
  by_cases hNe : w-z=0
  · simp only [hNe,div_zero,norm_zero]
    positivity
  have hN := norm_dysonPhaseDeriv_pairRay_le ht hv hM hD hp
  change ‖(w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹‖ ≤ 16*(n:ℝ) * |q| * (v+|q|) at hN
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hNe)).2
  have hQ := abs_parameter_le_pairRay_distance u v q r
  change |q|≤2*‖w-z‖ at hQ
  exact hN.trans (by
    have h := mul_le_mul_of_nonneg_left hQ (show 0≤16*(n:ℝ)*(v+|q|) by positivity)
    nlinarith only [h])

end
end AggarwalHuang

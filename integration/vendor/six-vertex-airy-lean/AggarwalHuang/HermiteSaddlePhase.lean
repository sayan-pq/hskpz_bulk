import AggarwalHuang.HermiteContour
import SixVertexJams.AiryKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The cubic limiting phase of the Hermite contour

The radius is shifted inside the double saddle by one unit in Airy
coordinates. On local contour time the limit is the vertical Airy
integrand with the integration parameter reversed.
-/

namespace AggarwalHuang

open Set Filter Complex
open scoped Topology

noncomputable section

def hermiteSaddlePhase (h u v : ℝ) : ℂ :=
  let w := (((1-h:ℝ):ℂ)*Complex.exp (((h*v:ℝ):ℂ)*I))
  let J : ℂ := ((h:ℂ)*(v:ℂ)*I)
  2*(w-1)-(w^2-1)/2-J - ((Real.log (1-h):ℝ):ℂ) + (u:ℂ)*(h:ℂ)^2*(w-1)

private theorem exp_cubic_remainder {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z-(1+z+z^2/2+z^3/6)‖ ≤ ‖z‖^4 := by
  have h := Complex.exp_bound (n := 4) hz (by norm_num)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at h
  norm_num [Nat.factorial_succ] at h ⊢
  refine h.trans ?_
  nlinarith only [pow_nonneg (norm_nonneg z) 4]

private theorem exp_scaled_cubic_remainder (v h : ℝ) (hh : |h*v| ≤ 1) :
    ‖Complex.exp (((h*v:ℝ):ℂ)*I) -
      (1+((h:ℂ)*(v:ℂ)*I)+((h:ℂ)*(v:ℂ)*I)^2/2+((h:ℂ)*(v:ℂ)*I)^3/6)‖ ≤
      ‖((v:ℂ)*I)‖^4*|h|^4 := by
  let z : ℂ := (h:ℂ)*(v:ℂ)*I
  have hNorm : ‖z‖ = |h*v| := by simp [z,Real.norm_eq_abs,abs_mul]
  have hBound := exp_cubic_remainder (show ‖z‖ ≤ 1 by rwa [hNorm])
  push_cast
  refine hBound.trans_eq ?_
  rw [show z = (h:ℂ)*((v:ℂ)*I) by dsimp only [z]; ring, norm_mul, mul_pow,Complex.norm_real,
    Real.norm_eq_abs,mul_comm]

theorem log_one_sub_cubic_remainder {h : ℝ} (hh : |h| ≤ 1/2) :
    |Real.log (1-h) - (-h-h^2/2-h^3/3)| ≤ 4*|h|^4 := by
  have hlog : HasSum (fun n : ℕ => h^(n+1)/(n+1)) (-Real.log (1-h)) := by
    exact Real.hasSum_pow_div_log_of_abs_lt_one (hh.trans_lt (by norm_num))
  have hn := hlog.summable.sum_add_tsum_nat_add 3
  rw [hlog.tsum_eq] at hn
  have hTail : Summable (fun n : ℕ => h^(n+3+1)/((n:ℝ)+3+1)) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
      (summable_nat_add_iff 3).mpr hlog.summable
  have hGeo : Summable (fun n : ℕ => |h|^4*(1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hTerm (n : ℕ) : ‖(h^(n+3+1)/((n:ℝ)+3+1):ℝ)‖ ≤ |h|^4*(1/2:ℝ)^n := by
    rw [Real.norm_eq_abs,abs_div,abs_pow]
    have hn : (1:ℝ) ≤ (n:ℝ)+3+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg (zero_le_one.trans hn),show n+3+1=4+n by omega,pow_add]
    exact (div_le_self (by positivity) hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh n) (by positivity))
  have hAbs : Summable (fun n : ℕ => ‖(h^(n+3+1)/((n:ℝ)+3+1):ℝ)‖) :=
    hGeo.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm
  have hBound := (norm_tsum_le_tsum_norm hAbs).trans (hAbs.tsum_le_tsum hTerm hGeo)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hBound
  have he : Real.log (1-h)-(-h-h^2/2-h^3/3) = -(∑' n : ℕ, h^(n+3+1)/((n:ℝ)+3+1)) := by
    norm_num [Finset.sum_range_succ] at hn
    linarith only [hn]
  rw [he,abs_neg,← Real.norm_eq_abs]
  exact hBound.trans (by nlinarith only [pow_nonneg (abs_nonneg h) 4])


private theorem hermitePhase_eq_smallIncrement (h u v : ℝ) :
    hermiteSaddlePhase h u v =
      let a := 1-(v:ℂ)*I
      let H := (h:ℂ)
      let Δ := ((1-h:ℝ):ℂ)*Complex.exp (((h*v:ℝ):ℂ)*I)-1
      (Δ+H*a) - Δ^2/2 - ((Real.log (1-h)+h:ℝ):ℂ) +
        (u:ℂ)*H^2*Δ := by
  unfold hermiteSaddlePhase
  push_cast
  ring

/-- The local phase at the shifted saddle has the cubic Airy limit. -/
theorem tendsto_hermiteSaddlePhase_div_cube (u v : ℝ) :
    Tendsto (fun h : ℝ => hermiteSaddlePhase h u v/(h:ℂ)^3)
      (𝓝[>] (0:ℝ))
      (𝓝 ((1-(v:ℂ)*I)^3/3-(u:ℂ)*(1-(v:ℂ)*I))) := by
  let A := (v:ℂ)*I
  let F := 𝓝[>] (0:ℝ)
  have hH : Tendsto (fun h : ℝ => h) F (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have hP : ∀ᶠ h : ℝ in F, 0 < h := self_mem_nhdsWithin
  have hSmall : ∀ᶠ h : ℝ in F, |h| ≤ 1/2 ∧ |h*v| ≤ 1 := by
    have h1 := ((continuous_abs.tendsto (0:ℝ)).comp hH).eventually_le_const
      (show |(0:ℝ)| < 1/2 by norm_num)
    have h2 := ((continuous_abs.tendsto (0*v)).comp (hH.mul_const v)).eventually_le_const
      (show |0*v| < (1:ℝ) by norm_num)
    exact h1.and h2
  let E (h : ℝ) := (Complex.exp (((h*v:ℝ):ℂ)*I) -
      (1+(h:ℂ)*A+(h:ℂ)^2*A^2/2+(h:ℂ)^3*A^3/6))/(h:ℂ)^3
  let K (h : ℝ) := (((Real.log (1-h)-(-h-h^2/2-h^3/3):ℝ):ℂ))/(h:ℂ)^3
  have hE : Tendsto E F (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hLim : Tendsto (fun h : ℝ => ‖A‖^4*|h|) F (𝓝 0) := by
      simpa only [abs_zero,mul_zero,Function.comp_def] using
        ((continuous_abs.tendsto (0:ℝ)).comp hH).const_mul (‖A‖^4)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
    filter_upwards [hP,hSmall] with h hp hs
    have hD : 0 < |h|^3 := pow_pos (abs_pos.mpr hp.ne') _
    dsimp only [E]
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    apply (div_le_iff₀ hD).mpr
    have hErr := exp_scaled_cubic_remainder v h hs.2
    rw [mul_assoc (h:ℂ) (v:ℂ) I] at hErr
    change ‖Complex.exp (((h*v:ℝ):ℂ)*I) -
      (1+(h:ℂ)*A+((h:ℂ)*A)^2/2+((h:ℂ)*A)^3/6)‖ ≤ ‖A‖^4*|h|^4 at hErr
    have hPoly : 1+(h:ℂ)*A+((h:ℂ)*A)^2/2+((h:ℂ)*A)^3/6 =
        1+(h:ℂ)*A+(h:ℂ)^2*A^2/2+(h:ℂ)^3*A^3/6 := by ring
    rw [hPoly] at hErr
    exact hErr.trans_eq (by ring)
  have hK : Tendsto K F (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hLim : Tendsto (fun h : ℝ => (4:ℝ)*|h|) F (𝓝 0) := by
      simpa only [abs_zero,mul_zero,Function.comp_def] using
        ((continuous_abs.tendsto (0:ℝ)).comp hH).const_mul (4:ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
    filter_upwards [hP,hSmall] with h hp hs
    have hD : 0 < |h|^3 := pow_pos (abs_pos.mpr hp.ne') _
    dsimp only [K]
    rw [norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    apply (div_le_iff₀ hD).mpr
    exact (log_one_sub_cubic_remainder hs.1).trans_eq (by ring)
  let a := A-1
  let b := A^2/2-A
  let c (h : ℝ) := A^3/6 - A^2/2 - (h:ℂ)*A^3/6 + (1-(h:ℂ))*E h
  let V (h : ℝ) := a+(h:ℂ)*b+(h:ℂ)^2*c h
  let U (h : ℝ) := b+(h:ℂ)*c h
  have hCof : Tendsto (fun h : ℝ => (h:ℂ)) F (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hH
  have hC : Tendsto c F (𝓝 (A^3/6-A^2/2)) := by
    unfold c
    have h := ((tendsto_const_nhds (x := A^3/6-A^2/2)).sub ((hCof.mul_const (A^3)).div_const 6)).add
      (((tendsto_const_nhds (x := (1:ℂ))).sub hCof).mul hE)
    simpa only [zero_mul,zero_div,sub_zero,mul_zero,add_zero] using h
  have hU : Tendsto U F (𝓝 b) := by
    simpa only [zero_mul,add_zero,U] using (tendsto_const_nhds (x := b)).add (hCof.mul hC)
  have hV : Tendsto V F (𝓝 a) := by
    have h := (tendsto_const_nhds (x := a)).add ((hCof.mul_const b).add ((hCof.pow 2).mul hC))
    simpa only [V,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,add_assoc] using h
  have hδ (h : ℝ) (hp : 0 < h) :
      ((1-h:ℝ):ℂ)*Complex.exp (((h*v:ℝ):ℂ)*I)-1 = (h:ℂ)*V h := by
    have hN : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hE' : E h*(h:ℂ)^3 = Complex.exp (((h*v:ℝ):ℂ)*I) -
        (1+(h:ℂ)*A+(h:ℂ)^2*A^2/2+(h:ℂ)^3*A^3/6) := by
      dsimp only [E]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
    have hExp : Complex.exp (((h*v:ℝ):ℂ)*I) =
        (1+(h:ℂ)*A+(h:ℂ)^2*A^2/2+(h:ℂ)^3*A^3/6)+E h*(h:ℂ)^3 := by
      rw [hE']
      ring
    rw [hExp]
    dsimp only [V,c,a,b]
    push_cast
    ring
  have hPhase : (fun h : ℝ => hermiteSaddlePhase h u v/(h:ℂ)^3) =ᶠ[F]
      (fun h : ℝ => c h - a*U h - (h:ℂ)*(U h)^2/2 + 1/3-K h+(u:ℂ)*V h) := by
    filter_upwards [hP] with h hp
    rw [hermitePhase_eq_smallIncrement,hδ h hp]
    dsimp only
    have hN : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hK' : K h*(h:ℂ)^3 =
        ((Real.log (1-h)-(-h-h^2/2-h^3/3):ℝ):ℂ) := by
      dsimp only [K]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
    have hLog : ((Real.log (1-h)+h:ℝ):ℂ) =
        K h*(h:ℂ)^3 - (h:ℂ)^2/2-(h:ℂ)^3/3 := by
      rw [hK']
      push_cast
      ring
    rw [hLog]
    have hVU : V h = a+(h:ℂ)*U h := by
      dsimp only [V,U]
      ring
    nth_rw 1 2 [hVU]
    apply (div_eq_iff (pow_ne_zero _ hN)).mpr
    dsimp only [a,b,U]
    ring
  apply Filter.Tendsto.congr' hPhase.symm
  have h := ((((((hC.sub (hU.const_mul a)).sub
      (((hCof.mul (hU.pow 2))).div_const 2)).add_const (1/3:ℂ)).sub hK)).add (hV.const_mul (u:ℂ)))
  have he : (A^3/6-A^2/2 - a*b - 0*b^2/2+1/3-0+(u:ℂ)*a) =
      (1-(v:ℂ)*I)^3/3-(u:ℂ)*(1-(v:ℂ)*I) := by dsimp only [a,b,A]; ring
  exact he ▸ h


/-- The first-order radial and angular perturbation of the saddle. -/
theorem tendsto_hermiteSaddleIncrement_div (v : ℝ) :
    Tendsto (fun h : ℝ => (((1-h:ℝ):ℂ)*Complex.exp (((h*v:ℝ):ℂ)*I)-1)/(h:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 ((v:ℂ)*I-1)) := by
  let B : ℂ := (v:ℂ)*I
  let f (h : ℂ) := (1-h)*Complex.exp (h*B)
  have h₁ : HasDerivAt (fun h : ℂ => 1-h) (-1) 0 := by
    convert (hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id (0:ℂ)) using 1
    · rfl
    · norm_num
  have h₂ : HasDerivAt (fun h : ℂ => Complex.exp (h*B)) B 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).mul_const B).cexp)
  have hD : HasDerivAt f (B-1) 0 := by
    convert h₁.mul h₂ using 1
    simp
    ring
  have hLim := (hasDerivAt_iff_tendsto_slope.mp hD)
  have hCast : Tendsto (fun h : ℝ => (h:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0)
      simpa only [Complex.ofReal_zero] using h
    · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioi 0)] with h hp
      exact Complex.ofReal_ne_zero.mpr (show 0 < h from hp).ne'
  have h := hLim.comp hCast
  simpa only [Function.comp_def,slope_def_module,sub_zero,f,zero_mul,Complex.exp_zero,mul_one,
    smul_eq_mul,← div_eq_inv_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,
    mul_assoc,B] using h

/-- The cubic limit persists when the observation coordinate also
converges along an arbitrary filter. -/
theorem tendsto_hermiteSaddlePhase_moving_div_cube {α : Type*} {l : Filter α}
    {h u : α → ℝ} {x : ℝ} (hh : Tendsto h l (𝓝[>] (0:ℝ))) (hu : Tendsto u l (𝓝 x)) (v : ℝ) :
    Tendsto (fun a => hermiteSaddlePhase (h a) (u a) v/((h a:ℝ):ℂ)^3)
      l (𝓝 ((1-(v:ℂ)*I)^3/3-(x:ℂ)*(1-(v:ℂ)*I))) := by
  have hU := (Complex.continuous_ofReal.tendsto x).comp hu
  have hDelta := (tendsto_hermiteSaddleIncrement_div v).comp hh
  have hP := (tendsto_hermiteSaddlePhase_div_cube x v).comp hh
  have hSmall := (hU.sub (tendsto_const_nhds (x := (x:ℂ)))).mul hDelta
  simp only [sub_self,zero_mul] at hSmall
  have hT := hP.add hSmall
  simp only [add_zero] at hT
  refine hT.congr' ?_
  filter_upwards [hh.eventually (self_mem_nhdsWithin :
      ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioi 0)] with a ha
  have hH : ((h a:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < h a from ha).ne'
  dsimp only [Function.comp_def]
  unfold hermiteSaddlePhase
  field_simp [hH]
  ring

end

end AggarwalHuang

module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeSpectralMeasures

/-! # Upper-edge convergence of the tilted Hermite spectral measures -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem integrable_exp_mul_airyAi_pair {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    Integrable (fun r : ℝ => exp (d*r)*airyAi (x+r)*airyAi (y+r)) volume := by
  let f (r : ℝ) := exp (d*r)*airyAi (x+r)*airyAi (y+r)
  have hContinuous : Continuous f := ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_airyAi.comp (continuous_const.add continuous_id))).mul
    (continuous_airyAi.comp (continuous_const.add continuous_id))
  have hAux (a : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖f r‖ ≤ C*exp ((d-2*a)*r) := by
    obtain ⟨C,hC,h⟩ := exists_abs_airyAi_le_exp_contour ha
    refine ⟨C^2*exp (-a*(x+y)),by positivity,fun r => ?_⟩
    have hProd := mul_le_mul (h (x+r)) (h (y+r)) (abs_nonneg _) (by positivity)
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (exp_nonneg _),mul_assoc]
    refine (mul_le_mul_of_nonneg_left hProd (exp_nonneg _)).trans_eq ?_
    rw [show exp (d*r)*(C*exp (-a*(x+r))*(C*exp (-a*(y+r)))) =
      C^2*(exp (d*r)*exp (-a*(x+r))*exp (-a*(y+r))) by ring,←exp_add,←exp_add,←exp_add]
    congr 2
    ring
  have hI₁ : IntegrableOn f (Ioi (0:ℝ)) := by
    obtain ⟨C,_,hC⟩ := hAux d hd
    exact ((integrableOn_exp_mul_Ioi (show d-2*d<0 by linarith) 0).const_mul C).mono'
      hContinuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hI₂ : IntegrableOn f (Iic (0:ℝ)) := by
    obtain ⟨C,_,hC⟩ := hAux (d/4) (by positivity)
    exact ((integrableOn_exp_mul_Iic (show 0<d-2*(d/4) by linarith) 0).const_mul C).mono'
      hContinuous.aestronglyMeasurable (Eventually.of_forall hC)
  simpa only [Ioi_union_Iic,integrableOn_univ] using hI₁.union hI₂

/-- Positive Airy spectral measure with the same exponential tilt and the
same spatial polarization as the finite Hermite measures. -/
@[expose] def airyTiltedSpectralDensity (a x y c r : ℝ) : ℝ :=
  exp (a*r)*(airyAi (x+r)+c*airyAi (y+r))^2

theorem continuous_airyTiltedSpectralDensity (a x y c : ℝ) : Continuous (airyTiltedSpectralDensity a x y c) :=
  (continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (((continuous_airyAi.comp (continuous_const.add continuous_id)).add
      ((continuous_airyAi.comp (continuous_const.add continuous_id)).const_mul c)).pow 2)

private theorem airyTiltedSpectralDensity_nonneg (a x y c r : ℝ) : 0 ≤ airyTiltedSpectralDensity a x y c r := by
  unfold airyTiltedSpectralDensity
  positivity

private theorem airyTiltedSpectralDensity_eq_add (a x y c r : ℝ) :
    airyTiltedSpectralDensity a x y c r = exp (a*r)*airyAi (x+r)*airyAi (x+r)+
      (2*c)*(exp (a*r)*airyAi (x+r)*airyAi (y+r))+c^2*(exp (a*r)*airyAi (y+r)*airyAi (y+r)) := by
  unfold airyTiltedSpectralDensity
  ring

theorem integrable_airyTiltedSpectralDensity {a : ℝ} (ha : 0 < a) (x y c : ℝ) :
    Integrable (airyTiltedSpectralDensity a x y c) volume := by
  change Integrable (fun r => airyTiltedSpectralDensity a x y c r) volume
  simp_rw [airyTiltedSpectralDensity_eq_add]
  exact ((integrable_exp_mul_airyAi_pair ha x x).add ((integrable_exp_mul_airyAi_pair ha x y).const_mul _)).add
    ((integrable_exp_mul_airyAi_pair ha y y).const_mul _)

/-- The limiting measure over the full spectral line. -/
@[expose] def airyTiltedSpectralMeasure (a x y c : ℝ) : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (airyTiltedSpectralDensity a x y c r))

theorem isFiniteMeasure_airyTiltedSpectralMeasure {a : ℝ} (ha : 0 < a) (x y c : ℝ) :
    IsFiniteMeasure (airyTiltedSpectralMeasure a x y c) := by
  constructor
  unfold airyTiltedSpectralMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (integrable_airyTiltedSpectralDensity ha x y c)
      (Eventually.of_forall (airyTiltedSpectralDensity_nonneg a x y c))]
  exact ENNReal.ofReal_lt_top

/-- Finite version of the limiting positive spectral measure. -/
@[expose] def airyTiltedSpectralFiniteMeasure (a : ℝ) (ha : 0 < a) (x y c : ℝ) : FiniteMeasure ℝ :=
  ⟨airyTiltedSpectralMeasure a x y c,isFiniteMeasure_airyTiltedSpectralMeasure ha x y c⟩

theorem airyTiltedSpectralMeasure_singleton (a x y c z : ℝ) : airyTiltedSpectralMeasure a x y c {z} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton z)

private theorem airyTiltedSpectralDensity_mul_exp (a x y c s r : ℝ) :
    airyTiltedSpectralDensity a x y c r*exp (s*r) = airyTiltedSpectralDensity (a+s) x y c r := by
  unfold airyTiltedSpectralDensity
  rw [add_mul,exp_add]
  ring

theorem integrable_exp_airyTiltedSpectralMeasure (a x y c s : ℝ) (hs : 0 < a+s) :
    Integrable (fun r : ℝ => exp (s*r)) (airyTiltedSpectralMeasure a x y c) := by
  unfold airyTiltedSpectralMeasure
  apply (integrable_withDensity_iff_integrable_smul' (continuous_airyTiltedSpectralDensity a x y c).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
  simp_rw [ENNReal.toReal_ofReal (airyTiltedSpectralDensity_nonneg _ _ _ _ _),smul_eq_mul,airyTiltedSpectralDensity_mul_exp]
  exact integrable_airyTiltedSpectralDensity hs x y c

theorem mgf_airyTiltedSpectralMeasure (a x y c s : ℝ) :
    mgf id (airyTiltedSpectralMeasure a x y c) s = ∫ r, airyTiltedSpectralDensity (a+s) x y c r := by
  unfold mgf airyTiltedSpectralMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (continuous_airyTiltedSpectralDensity a x y c).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [id_eq,ENNReal.toReal_ofReal (airyTiltedSpectralDensity_nonneg _ _ _ _ _),smul_eq_mul,airyTiltedSpectralDensity_mul_exp]

/-- Pointwise convergence of the full tilted spectral Laplace transforms. -/
theorem tendsto_mgf_hermiteTiltedSpectralMeasure (a x y c s : ℝ) (hs : 0 < a+s) :
    Tendsto (fun n => mgf id (hermiteTiltedSpectralMeasure n a x y c) s) atTop
      (𝓝 (mgf id (airyTiltedSpectralMeasure a x y c) s)) := by
  let I (u v : ℝ) := ∫ r, exp ((a+s)*r)*airyAi (u+r)*airyAi (v+r)
  have h (u v : ℝ) : Tendsto (fun n => shiftedMehlerSpectralKernel n (a+s) u v) atTop (𝓝 (I u v)) := by
    unfold I
    rw [integral_exp_mul_airyAi_pair_eq_airyHeatKernel hs,one_div]
    exact tendsto_scaled_symmetricMehlerKernel hs u v
  simp_rw [mgf_hermiteTiltedSpectralMeasure _ _ _ _ _ _ hs,mgf_airyTiltedSpectralMeasure]
  have hI : (∫ r,airyTiltedSpectralDensity (a+s) x y c r) = I x x+(2*c)*I x y+c^2*I y y := by
    simp_rw [airyTiltedSpectralDensity_eq_add]
    let f (u v r : ℝ) := exp ((a+s)*r)*airyAi (u+r)*airyAi (v+r)
    have hf (u v : ℝ) : Integrable (f u v) := integrable_exp_mul_airyAi_pair hs u v
    have h1 : Integrable (fun r => f x x r+(2*c)*f x y r) := (hf x x).add ((hf x y).const_mul _)
    have h2 : Integrable (fun r => c^2*f y y r) := (hf y y).const_mul _
    have h3 : Integrable (fun r => (2*c)*f x y r) := (hf x y).const_mul _
    change (∫ r,f x x r+(2*c)*f x y r+c^2*f y y r) = _
    rw [integral_add h1 h2,integral_add (hf x x) h3,integral_const_mul,integral_const_mul]
  rw [hI]
  exact ((h x x).add ((h x y).const_mul _)).add ((h y y).const_mul _)

/-- Weak convergence on the entire spectral line for the positive tilted
measures. The proof uses only the Mehler and Airy heat transforms. -/
theorem tendsto_hermiteTiltedSpectralFiniteMeasure (a : ℝ) (ha : 0 < a) (x y c : ℝ) :
    Tendsto (fun n => hermiteTiltedSpectralFiniteMeasure n a ha x y c) atTop
      (𝓝 (airyTiltedSpectralFiniteMeasure a ha x y c)) := by
  let b := a/2
  have hb : 0 < b := half_pos ha
  have h₁ : 0 < a+b := by dsimp [b]; linarith
  have h₂ : 0 < a+(-b) := by dsimp [b]; linarith
  have he (r : ℝ) : exp (b*|r|) ≤ exp (b*r)+exp (-b*r) := by
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
      exact le_add_of_nonneg_right (exp_nonneg _)
    · rw [abs_of_nonpos (le_of_not_ge hr),mul_neg,←neg_mul]
      exact le_add_of_nonneg_left (exp_nonneg _)
  obtain ⟨C₁,hC₁⟩ := (tendsto_mgf_hermiteTiltedSpectralMeasure a x y c b h₁).bddAbove_range
  obtain ⟨C₂,hC₂⟩ := (tendsto_mgf_hermiteTiltedSpectralMeasure a x y c (-b) h₂).bddAbove_range
  let M := max 0 (C₁+C₂)
  have hM : 0 ≤ M := le_max_left _ _
  apply tendsto_finiteMeasure_of_local_mgf_of_exp_abs_bound (b := b) (M := M) _ _ hb hM
  · intro n
    have h := (integrable_exp_hermiteTiltedSpectralMeasure n a x y c b h₁).add
      (integrable_exp_hermiteTiltedSpectralMeasure n a x y c (-b) h₂)
    have hMeas : Continuous (fun r : ℝ => exp (b*|r|)) := by fun_prop
    refine h.mono' hMeas.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    change ‖exp (b*|r|)‖ ≤ exp (b*r)+exp (-b*r)
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact he r
  · intro n
    have hplus := integrable_exp_hermiteTiltedSpectralMeasure n a x y c b h₁
    have hminus := integrable_exp_hermiteTiltedSpectralMeasure n a x y c (-b) h₂
    change (∫ r,exp (b*|r|) ∂hermiteTiltedSpectralMeasure n a x y c) ≤ M
    calc
      _ ≤ ∫ r,exp (b*r)+exp (-b*r) ∂hermiteTiltedSpectralMeasure n a x y c :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => exp_nonneg _) (hplus.add hminus) (Eventually.of_forall he)
      _ = mgf id (hermiteTiltedSpectralMeasure n a x y c) b+
          mgf id (hermiteTiltedSpectralMeasure n a x y c) (-b) := by rw [integral_add hplus hminus]; rfl
      _ ≤ M := (add_le_add (hC₁ (mem_range_self n)) (hC₂ (mem_range_self n))).trans (le_max_right _ _)
  · intro s hs
    exact integrable_exp_airyTiltedSpectralMeasure a x y c s (by have := hs.1; dsimp [b] at this; linarith)
  · intro s hs
    exact tendsto_mgf_hermiteTiltedSpectralMeasure a x y c s (by have := hs.1; dsimp [b] at this; linarith)

end HalfSpaceKPZ.Polymer

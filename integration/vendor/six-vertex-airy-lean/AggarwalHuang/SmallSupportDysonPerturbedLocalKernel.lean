import AggarwalHuang.DysonLocalKernelPerturbation

/-!
# Local kernel bounds at two nearby observations
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

def dysonPairPerturbedLocalKernelIntegrand {n : ℕ} (t u v : ℝ) (x : Fin n → ℝ)
    (δy δz : ℝ) (p : ℝ×ℝ) : ℂ :=
  dysonLocalKernelPerturbationFactor t u δy δz
      (dysonPairSaddleRay 1 u v p.1) (dysonPairSaddleRay (-1) u v p.2)*
    dysonPairLocalKernelIntegrand t u v x p

/-- The perturbed local integrand is exactly the two-observation kernel
phase with the same real Gaussian gauge as the crossing residue. -/
theorem dysonPairPerturbedLocalKernelIntegrand_eq_gauged {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t≠0) (u v δy δz : ℝ) (p : ℝ×ℝ) :
    let y := dysonGraphEdge t x u v
    let w := dysonPairSaddleRay 1 u v p.1
    let z := dysonPairSaddleRay (-1) u v p.2
    dysonPairPerturbedLocalKernelIntegrand t u v x δy δz p =
      Complex.exp (-((((y+δz-(y+δy))/t:ℝ):ℂ)*(u:ℂ))-
          ((((y+δy)^2-(y+δz)^2)/(2*t):ℝ):ℂ))*
        (Complex.exp (finiteDysonPhase t (y+δy) x w-finiteDysonPhase t (y+δz) x z)/(w-z)) := by
  intro y w z
  have h := congrArg (fun c : ℂ => c/(w-z))
    (finiteDysonPhase_offDiagonal_perturbation_gauge x ht u y δy δz w z)
  simpa only [dysonPairPerturbedLocalKernelIntegrand,dysonPairLocalKernelIntegrand,
    mul_div_assoc] using h.symm

theorem norm_smallSupport_dysonPairPerturbedLocalKernelIntegrand_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v δy δz : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) (hNv : 1≤criticalCount m*v^3)
    (hδy : criticalCount m*|δy|≤v⁻¹) (hδz : criticalCount m*|δz|≤v⁻¹) {p : ℝ×ℝ}
    (hp : p∈(Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))) :
    ‖dysonPairPerturbedLocalKernelIntegrand (criticalCount m)⁻¹ u v x δy δz p‖≤
      (2*Real.exp 10)*gaussianRadialSimplePole (criticalCount m*v/80) p := by
  let N := criticalCount m
  let A := (N*v/80)*(p.1^2+p.2^2)
  have hW : (dysonPairSaddleRay 1 u v p.1-(u:ℂ)).re=p.1/2 := by
    simp only [dysonPairSaddleRay,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,one_mul]
    ring
  have hZ : (dysonPairSaddleRay (-1) u v p.2-(u:ℂ)).re= -p.2/2 := by
    simp only [dysonPairSaddleRay,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,neg_one_mul]
    ring
  have hP := norm_dysonLocalKernelPerturbationFactor_le (criticalCount_pos m) hv hNv hδy hδz hW hZ
  have hK := norm_smallSupport_dysonPairLocalKernelIntegrand_le hx hu hv hv' hM hp
  unfold dysonPairPerturbedLocalKernelIntegrand
  rw [norm_mul]
  refine (mul_le_mul hP hK (norm_nonneg _) (by positivity)).trans_eq ?_
  change (Real.exp 10*Real.exp A)*(2*gaussianRadialSimplePole (N*v/40) p)=
    (2*Real.exp 10)*gaussianRadialSimplePole (N*v/80) p
  have hExp : Real.exp A*Real.exp (-(N*v/40)*(p.1^2+p.2^2))=Real.exp (-A) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [A]
    ring
  unfold gaussianRadialSimplePole
  calc
    _ = (2*Real.exp 10)*(Real.exp A*Real.exp (-(N*v/40)*(p.1^2+p.2^2)))/
        Real.sqrt (p.1^2+p.2^2) := by ring
    _ = _ := by rw [hExp]; simp only [A,neg_mul,mul_div_assoc]

/-- The local simple-pole estimate remains absolutely integrable
throughout a microscopic two-observation window. -/
theorem norm_integral_smallSupport_dysonPairPerturbedLocalKernel_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v δy δz : ℝ}
    (hu : u∈Icc (3/4:ℝ) (5/4)) (hv : 0<v) (hv' : v≤1/8)
    (hM : dysonHeightMass x u v=criticalCount m) (hNv : 1≤criticalCount m*v^3)
    (hδy : criticalCount m*|δy|≤v⁻¹) (hδz : criticalCount m*|δz|≤v⁻¹) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v) (1/8-v))×ˢ(Icc (-v) (1/8-v))
    let f := J.indicator (dysonPairPerturbedLocalKernelIntegrand (criticalCount m)⁻¹ u v x δy δz)
    Integrable f μ ∧ ‖∫ p : ℝ×ℝ, f p ∂μ‖≤
      (2*Real.exp 10)*Real.pi*Real.sqrt (Real.pi/(criticalCount m*v/80)) := by
  intro μ J f
  have hf : AEStronglyMeasurable f μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ (measurableSet_Icc.prod measurableSet_Icc)
    unfold dysonPairPerturbedLocalKernelIntegrand dysonLocalKernelPerturbationFactor
      dysonPairLocalKernelIntegrand dysonPairSaddleRay finiteDysonPhase dysonGraphEdge
    fun_prop
  have hBound : ∀ p : ℝ×ℝ, ‖f p‖≤(2*Real.exp 10)*gaussianRadialSimplePole (criticalCount m*v/80) p := by
    intro p
    by_cases hp : p∈J
    · rw [show f p=dysonPairPerturbedLocalKernelIntegrand (criticalCount m)⁻¹ u v x δy δz p from
        indicator_of_mem hp _]
      exact norm_smallSupport_dysonPairPerturbedLocalKernelIntegrand_le hx hu hv hv' hM hNv hδy hδz hp
    · rw [show f p=0 from indicator_of_notMem hp _,norm_zero]
      unfold gaussianRadialSimplePole
      positivity
  exact norm_integral_le_gaussianRadialSimplePole
    (by have := criticalCount_pos m; positivity) (by positivity : (0:ℝ)≤2*Real.exp 10) f hf (ae_of_all _ hBound)

end
end AggarwalHuang

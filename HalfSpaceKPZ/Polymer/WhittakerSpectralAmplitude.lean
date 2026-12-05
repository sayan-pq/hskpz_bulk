module

public import HalfSpaceKPZ.Polymer.WhittakerGammaCauchy
public import HalfSpaceKPZ.Polymer.SchwartzCompactFamily
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The smooth spectral amplitudes of matched Whittaker regulators -/

public section

open Filter Finset Metric Real MeasureTheory Set
open scoped ComplexConjugate ContDiff SchwartzMap Topology

namespace HalfSpaceKPZ.Polymer

abbrev WhittakerSpectrum (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

theorem contDiff_Gamma_of_pos_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hPos : ∀ x, 0 < (ψ x).re) :
    ContDiff ℝ ∞ (fun x ↦ Complex.Gamma (ψ x)) := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro k hk
    change 0 < z.re at hz
    rw [hk,Complex.neg_re,Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hC : ContDiffOn ℂ ∞ Complex.Gamma U := hG.contDiffOn hU
  rw [contDiff_iff_contDiffAt]
  intro x
  have hx : ψ x ∈ U := hPos x
  exact (((hC _ hx).contDiffAt (hU.mem_nhds hx)).restrict_scalars ℝ).comp x hψ.contDiffAt

/-- The regular portion of the centered spectral kernel after matching
each coordinate of the two spectra. Squaring the regulator parameter
keeps all Gamma arguments away from their poles for real parameters. -/
@[expose] noncomputable def whittakerMatchedAmplitude {n : ℕ}
    (f g : WhittakerSpectrum n → ℂ) (η : ℝ) (x t : WhittakerSpectrum n) : ℂ :=
  let y := x+(2*π) • t
  f y*conj (g x)*(whittakerSklyaninSinhFactor (⇑y):ℂ)*(whittakerSklyaninSinhFactor (⇑x):ℂ)*
    ∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
      Complex.Gamma (whittakerGramDifference (η^2) (x p.2) (y p.1)+1)

theorem contDiff_whittakerMatchedAmplitude {n : ℕ} {f g : WhittakerSpectrum n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : (ℝ × WhittakerSpectrum n) × WhittakerSpectrum n ↦
      whittakerMatchedAmplitude f g p.1.1 p.1.2 p.2) := by
  let E := (ℝ × WhittakerSpectrum n) × WhittakerSpectrum n
  let y (p : E) := p.1.2+(2*π) • p.2
  have hx : ContDiff ℝ ∞ (fun p : E ↦ p.1.2) := by fun_prop
  have ht : ContDiff ℝ ∞ (fun p : E ↦ p.2) := contDiff_snd
  have hy : ContDiff ℝ ∞ y := hx.add (ht.const_smul (2*π))
  have hcoord (i : Fin (n+1)) : ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦ x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) i).contDiff
  have hs : ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦ (whittakerSklyaninSinhFactor (⇑x):ℂ)) := by
    have h : ContDiff ℝ ∞ (fun x : WhittakerSpectrum n ↦ whittakerSklyaninSinhFactor (⇑x)) := by
      unfold whittakerSklyaninSinhFactor
      apply contDiff_prod
      intro p _
      exact (contDiff_const.mul ((hcoord p.2).sub (hcoord p.1))).sinh.div_const π
    exact Complex.ofRealCLM.contDiff.comp h
  have hT (i j : Fin (n+1)) : ContDiff ℝ ∞ (fun p : E ↦
      Complex.Gamma (whittakerGramDifference (p.1.1^2) (p.1.2 j) (y p i)+1)) := by
    apply contDiff_Gamma_of_pos_re
    · have hη : ContDiff ℝ ∞ (fun p : E ↦ p.1.1^2) := by fun_prop
      unfold whittakerGramDifference
      exact (((Complex.ofRealCLM.contDiff.comp hη).add
        ((Complex.ofRealCLM.contDiff.comp (((hcoord i).comp hy).sub ((hcoord j).comp hx))).mul contDiff_const)).add
          contDiff_const)
    · intro p
      simp only [whittakerGramDifference,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero,Complex.one_re]
      positivity
  have hP : ContDiff ℝ ∞ (fun p : E ↦ ∏ q : Fin (n+1) × Fin (n+1), if q.1 = q.2 then 1 else
      Complex.Gamma (whittakerGramDifference (p.1.1^2) (p.1.2 q.2) (y p q.1)+1)) := by
    apply contDiff_prod
    intro q _
    by_cases h : q.1 = q.2
    · simp only [h,ite_true]; exact contDiff_const
    · simpa only [ite_eq_right h] using hT q.1 q.2
  change ContDiff ℝ ∞ (fun p : E ↦ f (y p)*conj (g p.1.2)*
    (whittakerSklyaninSinhFactor (⇑(y p)):ℂ)*(whittakerSklyaninSinhFactor (⇑p.1.2):ℂ)*_)
  exact ((((hf.comp hy).mul (Complex.conjCLE.contDiff.comp (hg.comp hx))).mul (hs.comp hy)).mul
    (hs.comp hx)).mul hP

/-- The matched amplitude on the diagonal has the unnormalized Sklyanin
density. -/
theorem whittakerMatchedAmplitude_zero {n : ℕ} (f g : WhittakerSpectrum n → ℂ) (x : WhittakerSpectrum n) :
    whittakerMatchedAmplitude f g 0 x 0 = f x*conj (g x)*
      ((∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
        ‖Complex.Gamma (((x p.1-x p.2:ℝ):ℂ)*Complex.I)‖⁻¹):ℝ) := by
  have h : (whittakerSklyaninSinhFactor (⇑x):ℂ)*
      (∏ p : Fin (n+1) × Fin (n+1), if p.1 = p.2 then 1 else
        Complex.Gamma (whittakerGramDifference 0 (x p.2) (x p.1)+1)) =
      ((Matrix.vandermonde (⇑x)).det:ℂ) := by
    simpa only [whittakerSklyaninSinhFactor,Complex.ofReal_prod] using
      whittakerGammaGram_diagonal_hyperbolic_cancel (⇑x)
  simp only [whittakerMatchedAmplitude,smul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [whittakerSklyanin_ordered_gamma_product_eq_mul_sinh,Complex.ofReal_mul,
    mul_assoc (f x*conj (g x)*(whittakerSklyaninSinhFactor (⇑x):ℂ)),h]
  ring

/-- The matched spectral term converges to the diagonal pairing for
smooth compactly supported packets. -/
theorem tendsto_integral_whittakerMatchedAmplitude {n : ℕ} {f g : WhittakerSpectrum n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ ∫ x : WhittakerSpectrum n, ∫ t : WhittakerSpectrum n,
      (∏ i, whittakerGammaRegulator ε (t i))*whittakerMatchedAmplitude f g (sqrt ε) x t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, whittakerMatchedAmplitude f g 0 x 0)) := by
  let X := WhittakerSpectrum n
  obtain ⟨R₀,hR₀⟩ := (hfK.union hgK).isBounded.subset_closedBall (0:X)
  let R := 1+|R₀|
  let K := closedBall (0:X) R
  let K' := closedBall (0:X) (R/π)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hFG : tsupport f ∪ tsupport g ⊆ K :=
    hR₀.trans (closedBall_subset_closedBall (by unfold R; linarith [le_abs_self R₀]))
  have hF (x : X) (hx : x ∉ K) : f x = 0 := by
    by_contra h
    exact hx (hFG (Or.inl (subset_tsupport _ h)))
  have hG (x : X) (hx : x ∉ K) : g x = 0 := by
    by_contra h
    exact hx (hFG (Or.inr (subset_tsupport _ h)))
  let A (p : ℝ × X) (t : X) := whittakerMatchedAmplitude f g p.1 p.2 t
  have hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_whittakerMatchedAmplitude hf hg
  have hSup (p : ℝ × X) : tsupport (A p) ⊆ K' := by
    apply closure_minimal _ isClosed_closedBall
    intro t ht
    have ht₀ : A p t ≠ 0 := ht
    let y : X := p.2+(2*π) • t
    have hy : y ∈ K := by
      by_contra h
      exact ht₀ (by simp [A,whittakerMatchedAmplitude,show f y = 0 from hF y h,y])
    have hx : p.2 ∈ K := by
      by_contra h
      exact ht₀ (by simp [A,whittakerMatchedAmplitude,hG _ h])
    have hn : (2*π)*‖t‖ ≤ 2*R := by
      calc
        _ = ‖y-p.2‖ := by
          rw [show y-p.2 = (2*π) • t by unfold y; abel,norm_smul,Real.norm_of_nonneg (by positivity)]
        _ ≤ ‖y‖+‖p.2‖ := norm_sub_le _ _
        _ ≤ _ := by
          unfold K at hx hy
          rw [mem_closedBall_zero_iff] at hx hy
          linarith
    exact mem_closedBall_zero_iff.mpr ((le_div_iff₀ pi_pos).mpr (by linarith))
  have hCompact (p : ℝ × X) : HasCompactSupport (A p) :=
    hK'.of_isClosed_subset isClosed_closure (hSup p)
  let φ (p : ℝ × X) : 𝓢(X,ℂ) := (hCompact p).toSchwartzMap (hA.comp (contDiff_prodMk_right p))
  have hDef (p : ℝ × X) : (⇑(φ p)) = A p := rfl
  have hcφ : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro p
    have h := tendsto_schwartz_of_compact_support (U := univ) (mem_univ p) hK' φ
      (fun u _ ↦ by rw [hDef]; exact hSup u) fun j ↦ by
        simp_rw [hDef]
        exact (continuous_iteratedFDeriv_fiber hA j).continuousOn
    change Tendsto φ (𝓝 p) (𝓝 (φ p))
    simpa only [nhdsWithin_univ] using h
  let Φ (p : ℝ × X) := φ (sqrt p.1,p.2)
  have hΦ : Continuous Φ := hcφ.comp ((continuous_sqrt.comp continuous_fst).prodMk continuous_snd)
  have hm (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) : AEStronglyMeasurable
      (fun x : X ↦ ∫ t : X, (∏ i, whittakerGammaRegulator ε (t i))*Φ (ε,x) t)
      (volume.restrict K) := by
    have mΓ (i : Fin (n+1)) : Measurable (fun t : X ↦ whittakerGammaRegulator ε (t i)) := by
      let z (t : X) := (ε:ℂ)+((2*π*t i:ℝ):ℂ)*Complex.I
      have hz : ContDiff ℝ ∞ z := by
        have hcoord : ContDiff ℝ ∞ (fun x : X ↦ x i) :=
          (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (n+1) ↦ ℝ) i).contDiff
        exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hcoord)).mul contDiff_const)
      have hg : Continuous (fun t ↦ Complex.Gamma (z t)) := (contDiff_Gamma_of_pos_re hz (fun t ↦ by
        simpa [z,Complex.add_re,Complex.mul_re] using he.1)).continuous
      exact ((Complex.continuous_exp.comp (hz.continuous.neg.mul continuous_const)).mul hg).measurable
    have ma : Measurable (fun p : X × X ↦ (Φ (ε,p.1)) p.2) := by
      change Measurable (fun p : X × X ↦ A (sqrt ε,p.1) p.2)
      exact (hA.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
    have m : Measurable (fun p : X × X ↦ (∏ i, whittakerGammaRegulator ε (p.2 i))*Φ (ε,p.1) p.2) :=
      (Finset.measurable_prod univ fun i _ ↦ (mΓ i).comp measurable_snd).mul ma
    exact m.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
  have h := tendsto_integral_prod_whittakerGammaRegulator_compact (volume : Measure X) hK Φ hΦ.continuousOn hm
  have he (ε : ℝ) : (∫ x in K, ∫ t : X,
      (∏ i, whittakerGammaRegulator ε (t i))*Φ (ε,x) t) =
      ∫ x : X, ∫ t : X, (∏ i, whittakerGammaRegulator ε (t i))*A (sqrt ε,x) t := by
    simp_rw [Φ,hDef]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [A,whittakerMatchedAmplitude,hG x hx]
  have h₀ : (∫ x in K, Φ (0,x) 0) = ∫ x : X, A (0,x) 0 := by
    simp only [Φ,hDef,sqrt_zero]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [A,whittakerMatchedAmplitude,hG x hx]
  rw [h₀] at h
  exact h.congr he

end HalfSpaceKPZ.Polymer

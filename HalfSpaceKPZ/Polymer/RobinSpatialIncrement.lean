module

public import HalfSpaceKPZ.Polymer.RobinGaussian
public import HalfSpaceKPZ.Polymer.SimpleWalkSpatialIncrement

/-! # Spatial increments of the diffusive Robin image kernel -/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem robinImageWeight_gaussian_sum_le (A : ℝ) {T : ℝ} (hT : 0 < T)
    {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (hshort : (n:ℝ) ≤ T*N)
    (hlarge : 2* |A| ≤ sqrt N) {z : ℤ} (hz : 0 ≤ z) :
    ∑ k ∈ Finset.range n, robinImageCoefficient A N^k*
      exp (-((z+2*((k:ℤ)+1):ℤ):ℝ)^2/(8*(n:ℝ))) ≤
      (sqrt N/2)*(exp (16*T* |A|^2)*sqrt (π/(1/(16*T))))*
        exp (-(z:ℝ)^2/(8*(n:ℝ))) := by
  let s := sqrt (N:ℝ)
  let δ := 2/s
  let r := robinImageCoefficient A N
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < s := sqrt_pos.mpr hN₀
  have hδ : 0 < δ := by unfold δ; positivity
  have hr : 0 ≤ r := robinImageCoefficient_nonneg (by linarith only [hlarge,abs_nonneg A])
  have hz₀ : (0:ℝ) ≤ z := by exact_mod_cast hz
  let v (k : ℕ) := r^k*exp (-((z+2*((k:ℤ)+1):ℤ):ℝ)^2/(8*(n:ℝ)))
  let f (k : ℕ) := if k < n then v k else 0
  let c := exp (16*T* |A|^2)*exp (-(z:ℝ)^2/(8*(n:ℝ)))
  let G (w : ℝ) := c*exp (-(1/(16*T))*w^2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(16*T))).const_mul c
  have hf₀ (w : ℝ) : 0 ≤ f ⌊w/δ⌋₊ := by unfold f v; split <;> positivity
  have hbound : (∫ w in Ici (0:ℝ), f ⌊w/δ⌋₊) ≤
      ∫ w in Ici (0:ℝ), G w := by
    apply integral_mono_of_nonneg (ae_of_all _ hf₀) hG.integrableOn
    change ∀ᵐ w ∂(volume : Measure ℝ).restrict (Ici 0), f ⌊w/δ⌋₊ ≤ G w
    rw [ae_restrict_iff' measurableSet_Ici]
    refine ae_of_all _ fun w (hw : 0 ≤ w) ↦ ?_
    let k := ⌊w/δ⌋₊
    change f k ≤ G w
    by_cases hk : k < n
    · have hK : (k:ℝ) ≤ w*s/2 := by
        simpa only [k,δ,div_div_eq_mul_div] using Nat.floor_le (div_nonneg hw hδ.le)
      have hD : (z:ℝ)+w*s ≤ ((z+2*((k:ℤ)+1):ℤ):ℝ) := by
        have h := Nat.lt_floor_add_one (w/δ)
        change w/δ < (k:ℝ)+1 at h
        simp only [δ,div_div_eq_mul_div] at h
        push_cast
        linarith only [h]
      have hpow : r^k ≤ exp (2* |A| *w) := by
        refine (robinImageCoefficient_pow_le_exp hN₀ hlarge k).trans (exp_le_exp.mpr ?_)
        apply (div_le_iff₀ hs).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ 4* |A| by positivity)]
      have hSquare : (z:ℝ)^2+(w*s)^2 ≤ ((z+2*((k:ℤ)+1):ℤ):ℝ)^2 := by
        exact (by nlinarith only [mul_nonneg hz₀ (mul_nonneg hw hs.le)] :
          (z:ℝ)^2+(w*s)^2 ≤ ((z:ℝ)+w*s)^2).trans
          (pow_le_pow_left₀ (add_nonneg hz₀ (mul_nonneg hw hs.le)) hD _)
      have hDecay : w^2/(8*T) ≤ (w*s)^2/(8*(n:ℝ)) := by
        rw [mul_pow,sq_sqrt hN₀.le]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hshort (sq_nonneg w)]
      have hExponent : 2* |A| *w-((z+2*((k:ℤ)+1):ℤ):ℝ)^2/(8*(n:ℝ)) ≤
          16*T* |A|^2-(z:ℝ)^2/(8*(n:ℝ))-(1/(16*T))*w^2 := by
        have h := div_le_div_of_nonneg_right hSquare (show 0 ≤ 8*(n:ℝ) by positivity)
        rw [add_div] at h
        have hh : 2* |A| *w-w^2/(16*T) ≤ 16*T* |A|^2 := by
          have hnq := sq_nonneg (w-16*T* |A|)
          field_simp
          nlinarith only [hnq]
        have hhalve : w^2/(8*T) = 2*((1/(16*T))*w^2) := by ring
        rw [hhalve] at hDecay
        rw [div_eq_mul_inv, mul_comm (w^2), ← one_div] at hh
        linarith only [h,hDecay,hh]
      simp only [f,ite_eq_left hk]
      refine (mul_le_mul_of_nonneg_right hpow (exp_nonneg _)).trans ?_
      unfold G c
      rw [← exp_add,← exp_add,← exp_add]
      apply exp_le_exp.mpr
      convert hExponent using 1 <;> ring
    · simp only [f,ite_eq_right hk]
      dsimp [G,c]
      positivity
  have hStep := integral_floor_step_eq_sum hδ f n (fun k hk ↦ ite_eq_right (not_lt.mpr hk))
  rw [hStep] at hbound
  have hInt : (∫ w in Ici (0:ℝ), G w) ≤ c*sqrt (π/(1/(16*T))) := by
    refine (setIntegral_le_integral hG (ae_of_all _ fun _ ↦ by unfold G c; positivity)).trans_eq ?_
    unfold G
    rw [integral_const_mul,integral_gaussian]
  have hSum : (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, v k :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
  rw [hSum] at hbound
  refine ((le_div_iff₀' hδ).mpr (hbound.trans hInt)).trans_eq ?_
  unfold δ c
  field_simp
  ring

/-- A uniform spatial increment bound for the Robin image kernel, for
durations up to a fixed multiple of the diffusive time scale. -/
theorem robinImageKernel_abs_spatial_diff_le (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 0 < N → 0 < n → (n:ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
        |robinImageKernel (robinImageCoefficient A N) n i (j+2)-
          robinImageKernel (robinImageCoefficient A N) n i j| ≤ C/(n:ℝ) := by
  obtain ⟨C,hC,h⟩ := simpleWalkMass_abs_spatial_diff_le_gaussian
  let M := exp (16*T* |A|^2)*sqrt (π/(1/(16*T)))
  refine ⟨4*C+8* |A| *C*M,by unfold M; positivity,?_⟩
  intro N n hN hn hshort hlarge i j hi hj
  let r := robinImageCoefficient A N
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨_,hr,hr₃,hrdiff⟩ := robinImageCoefficient_bounds hN₀ hlarge
  have hSimple (k : ℤ) : |simpleWalkMass n (k+2)-simpleWalkMass n k| ≤ C/(n:ℝ) := by
    refine (h n hn k).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  let z := j+i
  have hz : 0 ≤ z := add_nonneg hj hi
  have hTail : |robinImageTail r n (z+2)-robinImageTail r n z| ≤ 8* |A| *C*M/(n:ℝ) := by
    unfold robinImageTail
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range n, (16* |A|/sqrt N)*(C/(n:ℝ))*
          (r^k*exp (-((z+2*((k:ℤ)+1):ℤ):ℝ)^2/(8*(n:ℝ)))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
        let l := z+2*((k:ℤ)+1)
        have hl : 0 ≤ l := by dsimp [l]; omega
        have h' := h n hn l
        rw [abs_of_nonneg hl,abs_of_nonneg (show 0 ≤ l+2 by omega),
          min_eq_left (show l ≤ l+2 by omega)] at h'
        rw [show z+2+2*((k:ℤ)+1) = l+2 by unfold l; ring]
        calc
          _ ≤ ((16* |A|/sqrt N)*r^k)*(C/(n:ℝ)*exp (-(l:ℝ)^2/(8*(n:ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hrdiff (pow_nonneg hr _)) h'
              (abs_nonneg _) (by positivity [pow_nonneg hr k])
          _ = _ := by ring
      _ = (16* |A|/sqrt N)*(C/(n:ℝ))*
          (∑ k ∈ Finset.range n, r^k*exp (-((z+2*((k:ℤ)+1):ℤ):ℝ)^2/(8*(n:ℝ)))) := by
        rw [Finset.mul_sum]
      _ ≤ (16* |A|/sqrt N)*(C/(n:ℝ))*((sqrt N/2)*M) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply (robinImageWeight_gaussian_sum_le A hT hN hn hshort hlarge hz).trans
        apply mul_le_of_le_one_right (by positivity)
        exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ = _ := by field_simp [(sqrt_pos.mpr hN₀).ne']; ring
  unfold robinImageKernel
  change |simpleWalkMass n (j+2-i)+r*simpleWalkMass n (j+2+i)+robinImageTail r n (j+2+i)-
    (simpleWalkMass n (j-i)+r*simpleWalkMass n (j+i)+robinImageTail r n (j+i))| ≤ _
  rw [show j+2-i = j-i+2 by ring,show j+2+i = z+2 by unfold z; ring]
  change |simpleWalkMass n (j-i+2)+r*simpleWalkMass n (z+2)+robinImageTail r n (z+2)-
    (simpleWalkMass n (j-i)+r*simpleWalkMass n z+robinImageTail r n z)| ≤ _
  rw [show ∀ a b c d e f : ℝ, a+b+c-(d+e+f) = ((a-d)+(b-e))+(c-f) by intros; ring,
    ← mul_sub]
  have hImage : |r*(simpleWalkMass n (z+2)-simpleWalkMass n z)| ≤ 3*(C/(n:ℝ)) := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul hr₃ (hSimple z) (abs_nonneg _) (by positivity)
  refine ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hSimple (j-i)) hImage)) hTail)).trans_eq ?_
  ring

/-- The Robin image kernel has an increment of order `n⁻³ᐟ²` over two time
steps on any fixed diffusive time window. -/
theorem robinImageKernel_abs_time_diff_le (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 0 < N → 0 < n → (n:ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
        |robinImageKernel (robinImageCoefficient A N) (n+2) i j-
          robinImageKernel (robinImageCoefficient A N) n i j| ≤ C/((n:ℝ)*sqrt n) := by
  obtain ⟨C,hC,h⟩ := simpleWalkMass_abs_time_diff_le_gaussian
  let M := exp (16*T* |A|^2)*sqrt (π/(1/(16*T)))
  refine ⟨4*C+16* |A| *C*(1+3*M/2),by unfold M; positivity,?_⟩
  intro N n hN hn hshort hlarge i j hi hj
  let r := robinImageCoefficient A N
  let d : ℝ := (n:ℝ)*sqrt n
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hsN : 0 < sqrt (N:ℝ) := sqrt_pos.mpr hN₀
  have hsN₁ : 1 ≤ sqrt (N:ℝ) := one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨_,hr,hr₃,hrdiff⟩ := robinImageCoefficient_bounds hN₀ hlarge
  have hSimple (k : ℤ) : |simpleWalkMass (n+2) k-simpleWalkMass n k| ≤ C/d := by
    exact (h n hn k).trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  let z := j+i
  have hz : 0 ≤ z := add_nonneg hj hi
  have hSum : ∑ k ∈ Finset.range n, r^k*exp (-((z+2*(k:ℤ):ℤ):ℝ)^2/(8*(n:ℝ))) ≤
      1+3*((sqrt N/2)*M) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ']
    have hfirst : exp (-(z:ℝ)^2/(8*(l+1:ℕ))) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hl : Finset.range l ⊆ Finset.range (l+1) := Finset.range_subset_range.mpr (by omega)
    have hExpand : (∑ k ∈ Finset.range l, r^(k+1)*exp
        (-((z+2*((k+1:ℕ):ℤ):ℤ):ℝ)^2/(8*(l+1:ℕ)))) = r * (∑ k ∈ Finset.range l,
          r^k*exp (-((z+2*((k:ℤ)+1):ℤ):ℝ)^2/(8*(l+1:ℕ)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    change (∑ k ∈ Finset.range l, r^(k+1)*exp
        (-((z+2*((k+1:ℕ):ℤ):ℤ):ℝ)^2/(8*(l+1:ℕ)))) +
        r^0*exp (-((z+2*((0:ℕ):ℤ):ℤ):ℝ)^2/(8*(l+1:ℕ))) ≤ _
    rw [hExpand]
    simp only [pow_zero,one_mul,Nat.cast_zero,mul_zero,add_zero]
    have hsmall := Finset.sum_le_sum_of_subset_of_nonneg hl (f := fun (k : ℕ) ↦
      r^k*exp (-((z+2*((k:ℤ)+1):ℤ):ℝ)^2/(8*(l+1:ℕ)))) (fun k _ _ ↦ by positivity)
    have hfull := (robinImageWeight_gaussian_sum_le A hT hN hn hshort hlarge hz).trans
      (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    have hsmall' := hsmall.trans hfull
    rw [add_comm]
    exact add_le_add hfirst
      (mul_le_mul hr₃ hsmall' (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num))
  have hTail : |robinImageTail r (n+2) z-robinImageTail r n z| ≤ 16* |A| *C*(1+3*M/2)/d := by
    unfold robinImageTail
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_right n 2)),← Finset.sum_sub_distrib]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ k ∈ Finset.range n, (16* |A|/sqrt N)*(C/d)*
          (r^k*exp (-((z+2*(k:ℤ):ℤ):ℝ)^2/(8*(n:ℝ)))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
          let l := z+2*((k:ℤ)+1)
          have hl : 2 ≤ l := by dsimp [l]; omega
          have h' := h n hn l
          rw [abs_of_nonneg (show 0 ≤ l by omega),max_eq_right (show 0 ≤ l-2 by omega),
            show l-2 = z+2*(k:ℤ) by unfold l; ring] at h'
          refine (mul_le_mul (mul_le_mul_of_nonneg_right hrdiff (pow_nonneg hr _)) h'
            (abs_nonneg _) (by positivity)).trans_eq ?_
          ring
        _ = (16* |A|/sqrt N)*(C/d)*
          (∑ k ∈ Finset.range n, r^k*exp (-((z+2*(k:ℤ):ℤ):ℝ)^2/(8*(n:ℝ)))) := by
          rw [Finset.mul_sum]
        _ ≤ (16* |A|/sqrt N)*(C/d)*((sqrt N)*(1+3*M/2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply hSum.trans
          nlinarith only [hsN₁]
        _ = _ := by field_simp [hsN.ne']
    · intro k _ hk
      have hk' : n ≤ k := by simpa only [Finset.mem_range,not_lt] using hk
      rw [simpleWalkMass_eq_zero_of_outside _ _ (by
        rw [abs_of_nonneg (by omega)]
        omega),mul_zero]
  unfold robinImageKernel
  change |simpleWalkMass (n+2) (j-i)+r*simpleWalkMass (n+2) z+robinImageTail r (n+2) z-
    (simpleWalkMass n (j-i)+r*simpleWalkMass n z+robinImageTail r n z)| ≤ _
  rw [show ∀ a b c d e f : ℝ, a+b+c-(d+e+f) = ((a-d)+(b-e))+(c-f) by intros; ring,
    ← mul_sub]
  have hImage : |r*(simpleWalkMass (n+2) z-simpleWalkMass n z)| ≤ 3*(C/d) := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul hr₃ (hSimple z) (abs_nonneg _) (by positivity)
  refine ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hSimple (j-i)) hImage)) hTail)).trans_eq ?_
  change C/d+3*(C/d)+16* |A| *C*(1+3*M/2)/d = _/d
  ring

end HalfSpaceKPZ.Polymer

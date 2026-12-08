import AggarwalHuang.DysonVerticalPhase

/-!
# The height graph of the finite Dyson phase

The zero vertical derivative condition is a reciprocal-distance
equation. On its positive height graph the image edge coordinate is
strictly increasing, and its difference from the observation
coordinate controls the real derivative of the phase.
-/

namespace AggarwalHuang

open Filter Set
open scoped BigOperators Topology

noncomputable section

def dysonDistanceSq (d v : ℝ) : ℝ := d^2+v^2

def dysonHeightMass {n : ℕ} (x : Fin n → ℝ) (s v : ℝ) : ℝ :=
  ∑ i, (dysonDistanceSq (s-x i) v)⁻¹

def dysonHeightFirst {n : ℕ} (x : Fin n → ℝ) (s v : ℝ) : ℝ :=
  ∑ i, (s-x i)/dysonDistanceSq (s-x i) v

def dysonHeightMassSq {n : ℕ} (x : Fin n → ℝ) (s v : ℝ) : ℝ :=
  ∑ i, ((dysonDistanceSq (s-x i) v)^2)⁻¹

def dysonHeightFirstSq {n : ℕ} (x : Fin n → ℝ) (s v : ℝ) : ℝ :=
  ∑ i, (s-x i)/(dysonDistanceSq (s-x i) v)^2

def dysonGraphEdge {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (s v : ℝ) : ℝ :=
  s+t*dysonHeightFirst x s v

def dysonHeightPhase {n : ℕ} (t E : ℝ) (x : Fin n → ℝ) (s v : ℝ) : ℝ :=
  ((s-E)^2-v^2)/(2*t)+
    (∑ i, Real.log (dysonDistanceSq (s-x i) v))/2

private theorem dysonDistanceSq_pos (d : ℝ) {v : ℝ} (hv : 0 < v) : 0 < dysonDistanceSq d v :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)

theorem dysonHeightPhase_eq_phase_re {n : ℕ} (t E : ℝ) (x : Fin n → ℝ) (s v : ℝ) :
    dysonHeightPhase t E x s v = (finiteDysonPhase t E x ((s:ℂ)+Complex.I*(v:ℂ))).re := by
  have hQ :
      (((s:ℂ)+Complex.I*(v:ℂ)-(E:ℂ))^2/((2*t:ℝ):ℂ)).re =
        ((s-E)^2-v^2)/(2*t) := by
    simp only [Complex.div_ofReal_re,pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero]
  have hLog (i : Fin n) :
      (Complex.log ((s:ℂ)+Complex.I*(v:ℂ)-(x i:ℂ))).re =
        Real.log (dysonDistanceSq (s-x i) v)/2 := by
    let z : ℂ := (s:ℂ)+Complex.I*(v:ℂ)-(x i:ℂ)
    have hN : ‖z‖^2 = dysonDistanceSq (s-x i) v := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp [z,dysonDistanceSq,Complex.mul_re,Complex.mul_im,pow_two]
    change (Complex.log z).re = _
    rw [Complex.log_re,← hN,Real.log_pow]
    norm_num
  simp only [dysonHeightPhase,finiteDysonPhase,Complex.add_re,Complex.re_sum,hQ,hLog]
  simp only [div_eq_mul_inv,Finset.sum_mul]

private theorem hasDerivAt_dysonDistanceSq_along {s d : ℝ} {v : ℝ → ℝ}
    {v' : ℝ} (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => dysonDistanceSq (r-d) (v r)) (2*((s-d)+v s*v')) s := by
  have h := (((hasDerivAt_id s).sub_const d).pow 2).add (hv.pow 2)
  norm_num only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at h
  convert h using 1
  · rfl
  · ring

theorem hasDerivAt_dysonHeightMass {n : ℕ} {x : Fin n → ℝ} {s v' : ℝ}
    {v : ℝ → ℝ} (hv : HasDerivAt v v' s) (hpos : 0 < v s) :
    HasDerivAt (fun r => dysonHeightMass x r (v r))
      (-2*(dysonHeightFirstSq x s (v s)+v s*v'*dysonHeightMassSq x s (v s))) s := by
  unfold dysonHeightMass dysonHeightFirstSq dysonHeightMassSq
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  let D := dysonDistanceSq (s-x i) (v s)
  have hD : 0 < D := dysonDistanceSq_pos _ hpos
  have h := (hasDerivAt_dysonDistanceSq_along (d := x i) hv).inv hD.ne'
  convert h using 1
  change -2*((s-x i)/D^2+v s*v'*(D^2)⁻¹) = -(2*(s-x i+v s*v'))/D^2
  ring

theorem dysonHeightMassSq_pos {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (s : ℝ)
    {v : ℝ} (hv : 0 < v) : 0 < dysonHeightMassSq x s v := by
  unfold dysonHeightMassSq
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (pow_pos (dysonDistanceSq_pos _ hv) _))
    Finset.univ_nonempty

private theorem hasDerivAt_dysonHeightFirst {n : ℕ} {x : Fin n → ℝ} {s v' : ℝ}
    {v : ℝ → ℝ} (hv : HasDerivAt v v' s) (hpos : 0 < v s) :
    HasDerivAt (fun r => dysonHeightFirst x r (v r))
      (-dysonHeightMass x s (v s)+2*(v s)^2*dysonHeightMassSq x s (v s)-
        2*v s*v'*dysonHeightFirstSq x s (v s)) s := by
  unfold dysonHeightFirst dysonHeightMass dysonHeightMassSq dysonHeightFirstSq
  rw [← Finset.sum_neg_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  let D := dysonDistanceSq (s-x i) (v s)
  have hD : D ≠ 0 := (dysonDistanceSq_pos _ hpos).ne'
  have h := ((hasDerivAt_id s).sub_const (x i)).div
    (hasDerivAt_dysonDistanceSq_along (d := x i) hv) hD
  convert h using 1
  · rfl
  change -D⁻¹+2*(v s)^2*(D^2)⁻¹-2*v s*v'*((s-x i)/D^2) =
    (1*D-(s-x i)*(2*((s-x i)+v s*v')))/D^2
  field_simp [hD]
  dsimp only [D,dysonDistanceSq]
  ring

theorem hasDerivAt_dysonGraphEdge_of_mass_constant {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} {s t v' : ℝ} {v : ℝ → ℝ} (ht : 0 < t)
    (hv : HasDerivAt v v' s) (hpos : 0 < v s)
    (hMass : ∀ᶠ r in 𝓝 s, dysonHeightMass x r (v r) = t⁻¹) :
    HasDerivAt (fun r => dysonGraphEdge t x r (v r))
      (2*t*((v s)^2*dysonHeightMassSq x s (v s)+
        (dysonHeightFirstSq x s (v s))^2/dysonHeightMassSq x s (v s))) s := by
  let B := dysonHeightMassSq x s (v s)
  let C := dysonHeightFirstSq x s (v s)
  have hB : 0 < B := dysonHeightMassSq_pos _ _ hpos
  have hM : dysonHeightMass x s (v s) = t⁻¹ :=
    mem_of_mem_nhds (s := {r | dysonHeightMass x r (v r) = t⁻¹}) hMass
  have hD := hasDerivAt_dysonHeightMass (x := x) hv hpos
  have hZero : HasDerivAt (fun r => dysonHeightMass x r (v r)) 0 s :=
    (hasDerivAt_const s t⁻¹).congr_of_eventuallyEq hMass
  have h := hD.unique hZero
  change -2*(C+v s*v'*B) = 0 at h
  have hV : v s*v' = -C/B :=
    (eq_div_iff hB.ne').mpr (by linarith only [h])
  have hE := (hasDerivAt_id s).add
    ((hasDerivAt_dysonHeightFirst (x := x) hv hpos).const_mul t)
  change HasDerivAt (fun r => dysonGraphEdge t x r (v r))
    (1+t*(-dysonHeightMass x s (v s)+2*(v s)^2*B-2*v s*v'*C)) s at hE
  rw [hM,mul_assoc (2:ℝ) (v s) v',hV] at hE
  change HasDerivAt (fun r => dysonGraphEdge t x r (v r))
    (2*t*((v s)^2*B+C^2/B)) s
  convert hE using 1
  field_simp [ht.ne',hB.ne']
  ring

theorem hasDerivAt_dysonHeightPhase_of_mass {n : ℕ} {x : Fin n → ℝ}
    {s t E v' : ℝ} {v : ℝ → ℝ} (ht : 0 < t)
    (hv : HasDerivAt v v' s) (hpos : 0 < v s)
    (hMass : dysonHeightMass x s (v s) = t⁻¹) :
    HasDerivAt (fun r => dysonHeightPhase t E x r (v r))
      ((dysonGraphEdge t x s (v s)-E)/t) s := by
  have hQ := ((((hasDerivAt_id s).sub_const E).pow 2).sub (hv.pow 2)).div_const (2*t)
  norm_num only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hQ
  have hLog (i : Fin n) : HasDerivAt (fun r => Real.log (dysonDistanceSq (r-x i) (v r)))
      (2*(s-x i+v s*v')/dysonDistanceSq (s-x i) (v s)) s := by
    exact (hasDerivAt_dysonDistanceSq_along (d := x i) hv).log
      (dysonDistanceSq_pos _ hpos).ne'
  have hSum : HasDerivAt (fun r => ∑ i, Real.log (dysonDistanceSq (r-x i) (v r)))
      (∑ i, 2*(s-x i+v s*v')/dysonDistanceSq (s-x i) (v s)) s :=
    HasDerivAt.fun_sum (fun i _ => hLog i)
  have hE := hQ.add (hSum.div_const 2)
  have hSum' : (∑ i, 2*(s-x i+v s*v')/dysonDistanceSq (s-x i) (v s)) =
      2*dysonHeightFirst x s (v s)+2*v s*v'*dysonHeightMass x s (v s) := by
    unfold dysonHeightMass dysonHeightFirst
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSum',hMass] at hE
  convert hE using 1
  · funext r
    simp only [dysonHeightPhase, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  unfold dysonGraphEdge
  field_simp [ht.ne']
  ring

end

end AggarwalHuang

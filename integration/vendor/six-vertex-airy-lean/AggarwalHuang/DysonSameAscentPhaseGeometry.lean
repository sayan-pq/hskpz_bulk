import AggarwalHuang.DysonAscentLargeEndpointLogGeometry
import AggarwalHuang.DysonMixedSteepSourceRadius

/-! # Source bounds for two points on the same ascent phase line -/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem dyson_same_ascent_phase_geometry {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P p q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |dysonGraphEdge t x u v| ≤ P)
    (hp : 0 < p) (hq : 0 < q) {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u v) x w =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u v) x z =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ |p-q| ≤ L * ‖w-z‖ ∧ ‖w-conj z‖ ≤ M ∧
      Real.log L + Real.log M ≤ 2*(Real.log 768+6*Real.log P)+10*(p+q) := by
  let E := dysonGraphEdge t x u v
  let Φ := finiteDysonPhase t E x
  let c := Φ (stieltjesSpectralPoint u v)
  let B := dysonPhasePairRadiusBase (m+1) t E A c
  let H := Real.sqrt t/4
  let K := H*Real.exp (-4*(p+q))
  let L := 2*(B+(p+q))/t+((m+1:ℕ):ℝ)/K
  let M := 2*(B+(p+q))
  obtain ⟨hB,hE⟩ := dysonPhasePairRadiusBase_bounds (n:=m+1) (E:=E) ht.le hA c
  have hBR : 0 < B+(p+q) := by linarith only [hB,hp,hq]
  have hH : 0 < H := by dsimp only [H]; positivity
  have hK : 0 < K := mul_pos hH (Real.exp_pos _)
  have hL : 0 < L := add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) hBR) ht)
    (div_nonneg (by positivity) hK.le)
  have hM : 0 < M := mul_pos (by norm_num) hBR
  have hNormW : ‖w‖ ≤ B+p := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hp.le
    (by norm_num) (by simpa only [one_mul] using hW)
  have hNormZ : ‖z‖ ≤ B+q := norm_steep_point_le_source_radius (σ:=1) x ht hA hX hq.le
    (by norm_num) (by simpa only [one_mul] using hZ)
  have hBand' := hBand.trans_lt (by norm_num : (1/4:ℝ) < 1/2)
  have hHeightW : K ≤ w.im := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hq] : -4*(p+q) ≤ -4*p)) hH.le).trans
      (dyson_ascent_point_height_lower_bound x ht hv hMass k hBand' hp hw hW)
  have hHeightZ : K ≤ z.im := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hp] : -4*(p+q) ≤ -4*q)) hH.le).trans
      (dyson_ascent_point_height_lower_bound x ht hv hMass k hBand' hq hz hZ)
  have hGap := norm_finiteDysonPhase_sub_le_on_upper_ball x ht hK
    (hE.trans (by linarith only [hp,hq] : B ≤ B+(p+q)))
    (by linarith only [hNormW,hq] : ‖w‖ ≤ B+(p+q))
    (by linarith only [hNormZ,hp] : ‖z‖ ≤ B+(p+q)) hHeightW hHeightZ
  change ‖Φ w-Φ z‖ ≤ L*‖w-z‖ at hGap
  change Φ w=c+(p:ℂ) at hW
  change Φ z=c+(q:ℂ) at hZ
  rw [hW,hZ,show c+(p:ℂ)-(c+(q:ℂ))=((p-q:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs] at hGap
  have hCross := norm_sub_le w (conj z)
  rw [Complex.norm_conj] at hCross
  have hPref := (dyson_saddle_log_prefactors_le_commonCap x ht hv hMass hP hN hT hInv hA hAP hX ha).1
  have hLog := (log_prefactors_add_radius_exponential_height_le hB ht
    (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) hH (add_nonneg hp.le hq.le)).1
  change max (Real.log M) (Real.log L) ≤
    max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/H))+5*(p+q) at hLog
  change max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/H)) ≤ _ at hPref
  refine ⟨L,M,hL,hM,hGap,by dsimp only [M]; linarith only [hCross,hNormW,hNormZ,hBR,hp,hq],?_⟩
  have h₁ := le_max_left (Real.log M) (Real.log L)
  have h₂ := le_max_right (Real.log M) (Real.log L)
  linarith only [h₁,h₂,hLog,hPref]

end

end AggarwalHuang

import AggarwalHuang.TallRectangleInnerExterior
import AggarwalHuang.GibbsChordSnapshot
import AggarwalHuang.FreeBridgeLowerEnvelope

/-!
# Lower inner endpoint estimates

For each requested rank, resample the prefix ending at that rank.
The bottom-line snapshot estimate controls its downward fluctuation
from its own endpoint chord. Only the two inner endpoints are needed
in Proposition 16.1.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private theorem scale_sqrt_mul_sqrt (k : ℕ) :
    Real.sqrt (onScaleTime k)*Real.sqrt (k:ℝ) = onScaleTime k^2 := by
  have hT : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hC : onScaleTime k ^ 3 = (k:ℝ) := by
    unfold onScaleTime
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [← Real.sqrt_mul hT,← hC]
  rw [show onScaleTime k*onScaleTime k^3 = (onScaleTime k^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg (onScaleTime k))]

private theorem scale_sqrt_rank_le (k i : ℕ) :
    Real.sqrt (onScaleTime k)*Real.sqrt ((i:ℝ)+1) ≤
      onScaleRankHeight i+onScaleTime k^2 := by
  have hT : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hi : 0 ≤ onScaleRankHeight i := by unfold onScaleRankHeight; positivity
  by_cases h : i+1 ≤ k
  · have hr : (i:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg (onScaleTime k))
    rw [scale_sqrt_mul_sqrt] at hh
    exact hh.trans (le_add_of_nonneg_left hi)
  · have hk : (k:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show k ≤ i+1 by omega)
    have hRank : onScaleTime k ≤ onScaleTime (i+1) := by
      unfold onScaleTime
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk) (by norm_num)
    have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRank) (Real.sqrt_nonneg ((i:ℝ)+1))
    rw [← Nat.cast_succ i,scale_sqrt_mul_sqrt,onScaleTime_sq] at hh
    have hEq : ((i+1:ℕ):ℝ)^(2/3:ℝ) = onScaleRankHeight i := by
      simp only [onScaleRankHeight,Nat.cast_add,Nat.cast_one]
    rw [hEq] at hh
    simpa only [Nat.cast_succ] using hh.trans
      (le_add_of_nonneg_right (sq_nonneg (onScaleTime k)))

private theorem bridgePointDeviation_le_half (t : UnitTime) :
    bridgePointDeviation t ≤ 1/2 := by
  change Real.sqrt ((t:ℝ)*(1-t)) ≤ 1/2
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  nlinarith only [sq_nonneg ((t:ℝ)-1/2)]

private theorem eventually_log_nat_le_sqrt :
    ∀ᶠ k : ℕ in atTop, Real.log (k:ℝ) ≤ Real.sqrt (k:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1/2) 1 (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually h),
    eventually_ge_atTop (1:ℕ)] with k hk h₁
  change ‖(Real.log (k:ℝ))^(1:ℝ)‖ ≤ 1*‖(k:ℝ)^(1/2:ℝ)‖ at hk
  rw [Real.rpow_one,one_mul,Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast h₁)),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hk
  rwa [Real.sqrt_eq_rpow]

private theorem lowerLocation_snapshot {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {N k i : ℕ} {B L : ℝ}
    (hk : 0 < k) (hi : i < N) (hB : 1 ≤ B)
    (hLog : Real.log (k:ℝ) ≤ Real.sqrt (k:ℝ))
    (t : UnitTime) (ht : (t:ℝ) ∈ Ioo 0 1) :
    μ (boundaryTallRectangleEvent N k 4 B L ∩
      {X | X i (physicalTime (-4*onScaleTime k) (4*onScaleTime k) t) <
         -(192*B^3)*onScaleRankHeight i-(192*B^3)*onScaleTime k^2}) ≤
      ENNReal.ofReal (4*Real.exp (-(Real.log (k:ℝ))^2)) := by
  let T := onScaleTime k
  let a := -4*T
  let b := 4*T
  let z := physicalTime a b t
  let r := Real.sqrt ((i:ℝ)+1)
  let u := Real.log (k:ℝ)
  let M := 192*B^3
  let R := 16*(r+u)
  have hT : 0 < T := onScaleTime_pos hk
  have hab : a < b := by dsimp [a,b]; linarith only [hT]
  have hu : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hk)
  have hr : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have hR : 0 < R := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hr hu)
  have hCh := gibbs_chordCentered_snapshot_tail hG i hab t ht hR
  have hSize : Real.sqrt (b-a) ≤ 3*Real.sqrt T := by
    rw [show b-a=8*T by dsimp [a,b]; ring,Real.sqrt_mul (by norm_num),
      show 3*Real.sqrt T = (3:ℝ)*Real.sqrt T from rfl]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num : 0 ≤ (3:ℝ) ∧ (8:ℝ) ≤ 3^2))
      (Real.sqrt_nonneg _)
  have hSig : Real.sqrt (b-a)*bridgePointDeviation t*R ≤
      24*(onScaleRankHeight i+2*T^2) := by
    have hD := bridgePointDeviation_le_half t
    have hD0 : 0 ≤ bridgePointDeviation t := Real.sqrt_nonneg _
    have h₁ := mul_le_mul hSize hD hD0 (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hR.le
    have hRnk := scale_sqrt_rank_le k i
    have hL := mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg T)
    change Real.sqrt T*u ≤ Real.sqrt T*Real.sqrt (k:ℝ) at hL
    rw [scale_sqrt_mul_sqrt] at hL
    change Real.sqrt T*r ≤ onScaleRankHeight i+T^2 at hRnk
    dsimp only [R] at h₂
    nlinarith only [h₂,hRnk,hL]
  have hBR : B+48 ≤ M := by
    have hBC : B ≤ B^3 := le_self_pow₀ hB (by decide)
    have hC : 1 ≤ B^3 := one_le_pow₀ hB
    dsimp [M]
    linarith only [hBC,hC]
  have hExp : 5*((i+1:ℕ):ℝ)-(9/200)*R^2 ≤ -u^2 := by
    have hS := Real.sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity)
    change r^2 = (i:ℝ)+1 at hS
    rw [Nat.cast_add,Nat.cast_one,← hS]
    dsimp only [R]
    nlinarith only [sq_nonneg r,sq_nonneg u,mul_nonneg hr.le hu]
  refine (measure_mono ?_).trans (hCh.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num))))
  intro X hX
  have hA : X i a ∈ tallRectangleLocation k i B := hX.1.1 i hi a (by change a ∈ ({a,b} : Set ℝ); simp)
  have hB' : X i b ∈ tallRectangleLocation k i B := hX.1.1 i hi b (by change b ∈ ({a,b} : Set ℝ); simp)
  have hcenter := chordCentered_apply i hab X z
  have htime : (z-a)/(b-a) = (t:ℝ) := by simp only [z,physicalTime_apply,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne']
  rw [htime] at hcenter
  have hLower : -B*onScaleRankHeight i-B*T^2 ≤
      (1-(t:ℝ))*X i a+(t:ℝ)*X i b := by
    have h1 := mul_le_mul_of_nonneg_left hA.1 (sub_nonneg.mpr t.2.2)
    have h2 := mul_le_mul_of_nonneg_left hB'.1 t.2.1
    change (1-(t:ℝ))*(-B*onScaleRankHeight i-B*T^2) ≤ _ at h1
    change (t:ℝ)*(-B*onScaleRankHeight i-B*T^2) ≤ _ at h2
    nlinarith only [h1,h2]
  have hFail : X i z < -M*onScaleRankHeight i-M*T^2 := hX.2
  change chordCentered i a b X i z < -Real.sqrt (b-a)*bridgePointDeviation t*R
  rw [hcenter]
  have hi0 : 0 ≤ onScaleRankHeight i := by unfold onScaleRankHeight; positivity
  have hM₁ := mul_le_mul_of_nonneg_right hBR hi0
  have hM₂ := mul_le_mul_of_nonneg_right hBR (sq_nonneg T)
  nlinarith only [hFail,hLower,hSig,hM₁,hM₂,hi0]

/-- The lower half of the inner endpoint location event. -/
def tallInnerLowerLocationEvent (k n : ℕ) (B : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ t ∈ onScaleEndpoints k 2,
    -B*onScaleRankHeight i-B*onScaleTime k^2 ≤ X i t}

private theorem eventually_innerLower_error {P : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      2*((P*k:ℕ):ℝ)*(4*Real.exp (-(Real.log (k:ℝ))^2)) ≤ δ := by
  have hInv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSmall : Tendsto (fun k : ℕ => (8*(P:ℝ))*((k:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (hInv.pow 2).const_mul (8*(P:ℝ))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hSmall.eventually_le_const hδ,hLog.eventually_ge_atTop (3:ℝ),
    eventually_gt_atTop (0:ℕ)] with k hk hLog hk₀
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hLog' : 3 ≤ Real.log (k:ℝ) := hLog
  have hLog0 : 0 ≤ Real.log (k:ℝ) := by linarith only [hLog']
  have hCut : -(Real.log (k:ℝ))^2 ≤ -(3*Real.log (k:ℝ)) := by
    nlinarith only [mul_nonneg hLog0 (show 0 ≤ Real.log (k:ℝ)-3 by linarith only [hLog'])]
  have hExp := Real.exp_le_exp.mpr hCut
  have hExpEq : Real.exp (-(3*Real.log (k:ℝ))) = ((k:ℝ)^3)⁻¹ := by
    rw [Real.exp_neg,show (3:ℝ)*Real.log (k:ℝ) = (3:ℕ)*Real.log (k:ℝ) from rfl,
      Real.exp_nat_mul,Real.exp_log hk']
  rw [hExpEq] at hExp
  have hOther : 2*((P*k:ℕ):ℝ)*(4*((k:ℝ)^3)⁻¹) = (8*(P:ℝ))*((k:ℝ)⁻¹)^2 := by
    push_cast
    field_simp
    ring
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num))
    (by positivity)).trans (hOther.trans_le hk)

/-- The lower location bound needed by Lemma 12.6 at the two inner
endpoints, derived from the arbitrary-endpoint Gibbs snapshot bound. -/
theorem eventually_tallInnerLowerLocationEstimate
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {P : ℕ} {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ,
      μ (boundaryTallRectangleEvent (P*k) k 4 B L \
        tallInnerLowerLocationEvent k (P*k) (192*B^3)) ≤ ENNReal.ofReal δ := by
  filter_upwards [eventually_innerLower_error (P := P) hδ,
    eventually_log_nat_le_sqrt,eventually_gt_atTop (0:ℕ)] with k hE hLog hk L
  let T := onScaleTime k
  let a := -4*T
  let b := 4*T
  let E := boundaryTallRectangleEvent (P*k) k 4 B L
  let Z (i : Fin (P*k)) (t : ℝ) := E ∩
    {X | X i.val t < -(192*B^3)*onScaleRankHeight i.val-(192*B^3)*T^2}
  let a' := -2*T
  let b' := 2*T
  let v : UnitTime := ⟨1/4,by norm_num⟩
  let w : UnitTime := ⟨3/4,by norm_num⟩
  have hv : physicalTime a b v = a' := by simp [a,b,v,a']; ring
  have hw : physicalTime a b w = b' := by simp [a,b,w,b']; ring
  have hV (i : Fin (P*k)) : μ (Z i a') ≤ ENNReal.ofReal (4*Real.exp (-(Real.log (k:ℝ))^2)) := by
    have h := lowerLocation_snapshot hG hk i.isLt (L := L) hB hLog v (by norm_num [v])
    change μ (Z i (physicalTime a b v)) ≤ _ at h
    rwa [hv] at h
  have hW (i : Fin (P*k)) : μ (Z i b') ≤ ENNReal.ofReal (4*Real.exp (-(Real.log (k:ℝ))^2)) := by
    have h := lowerLocation_snapshot hG hk i.isLt (L := L) hB hLog w (by norm_num [w])
    change μ (Z i (physicalTime a b w)) ≤ _ at h
    rwa [hw] at h
  have hSub : E \ tallInnerLowerLocationEvent k (P*k) (192*B^3) ⊆
      (⋃ i, Z i a') ∪ ⋃ i, Z i b' := by
    intro X h
    obtain ⟨hX,hBad⟩ := h
    change ¬ ∀ i < P*k, ∀ t ∈ onScaleEndpoints k 2,
      -(192*B^3)*onScaleRankHeight i-(192*B^3)*T^2 ≤ X i t at hBad
    push_neg at hBad
    obtain ⟨i,hi,t,ht,hX'⟩ := hBad
    have ht' : t = a' ∨ t = b' := by simpa only [onScaleEndpoints,mem_insert_iff,mem_singleton_iff] using ht
    rcases ht' with rfl | rfl
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hi⟩,hX,hX'⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hX,hX'⟩)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun i _ => hV i))
    ((measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun i _ => hW i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert hE using 1
  ring

/-- The lower location bound along the complete outer resampling interval. -/
def tallPathLowerLocationEvent (k n : ℕ) (B : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ t ∈ onScaleInterval k 4,
    -B*onScaleRankHeight i-B*onScaleTime k^2 ≤ X i t}

private theorem lowerLocation_path {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {N k i : ℕ} {B L ε : ℝ} (hk : 0 < k) (hi : i < N)
    (hB : 1 ≤ B) (hLog : Real.log (k:ℝ) ≤ Real.sqrt (k:ℝ)) (hε : 0 < ε) (hε' : ε < 1/4)
    (hTail : hermitianBridgeEigenMeasure (i+1)
      {p | 3*Real.sqrt ((i+1:ℕ):ℝ)+Real.log (k:ℝ) < ‖p‖} ≤ ENNReal.ofReal ε) :
    μ (boundaryTallRectangleEvent N k 4 B L ∩ {X | ∃ t ∈ onScaleInterval k 4,
      X i t < -(192*B^3)*onScaleRankHeight i-(192*B^3)*onScaleTime k^2}) ≤
        ENNReal.ofReal (2*ε) := by
  let T := onScaleTime k
  let a := -4*T
  let b := 4*T
  let σ := Real.sqrt (b-a)
  let H := onScaleRankHeight i+T^2
  let M := B*H/σ
  let r := 3*Real.sqrt ((i+1:ℕ):ℝ)+Real.log (k:ℝ)
  let R := r+1
  let E := boundaryTallRectangleEvent N k 4 B L
  let F : Set (Block i) := {p | ∃ t : UnitTime, p (Fin.last i) t < -σ*(M+1+R)}
  have hT : 0 < T := onScaleTime_pos hk
  have hab : a < b := by dsimp only [a,b]; linarith only [hT]
  have hσ : 0 < σ := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  have hH : 0 ≤ H := add_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg T)
  have hEM : MeasurableSet[exteriorSigma 0 i a b] E := by
    have hN : (N-1)+1=N := Nat.sub_add_cancel (by omega)
    have he := measurableSet_boundaryTallRectangle_exterior (N-1) k (A := 4) (B := B) (L := L)
      (by norm_num)
    rw [hN] at he
    apply (show exteriorSigma 0 (N-1) a b ≤ exteriorSigma 0 i a b from ?_) _ he
    unfold exteriorSigma
    exact iSup_le fun j => iSup_le fun t => iSup_le fun hn =>
      le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le (fun hm =>
        hn ⟨⟨hm.1.1,by have h := hm.1.2; omega⟩,hm.2⟩) le_rfl))
  have hF : MeasurableSet F := by
    apply IsOpen.measurableSet
    have hEq : F = ⋃ t : UnitTime, {p : Block i | p (Fin.last i) t < -σ*(M+1+R)} := by
      ext p
      simp only [F,mem_setOf_eq,mem_iUnion]
    rw [hEq]
    exact isOpen_iUnion fun t =>
      isOpen_lt ((continuous_eval_const t).comp (continuous_apply (Fin.last i))) continuous_const
  have hU : σ ≤ 3*Real.sqrt T := by
    dsimp only [σ]
    rw [show b-a=8*T by dsimp only [a,b]; ring,Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
      (by norm_num : 0 ≤ (3:ℝ) ∧ (8:ℝ) ≤ 3^2)) (Real.sqrt_nonneg _)
  have hSig : σ*(M+1+R) ≤ 192*B^3*H := by
    have hSM : σ*M = B*H := by dsimp only [M]; exact mul_div_cancel₀ _ hσ.ne'
    have hc := scale_sqrt_rank_le k i
    rw [← Nat.cast_succ i] at hc
    have hR₁ : σ*(3*Real.sqrt ((i+1:ℕ):ℝ)) ≤ 9*H := by
      have h₁ := mul_le_mul_of_nonneg_right hU (show 0 ≤ 3*Real.sqrt ((i+1:ℕ):ℝ) by positivity)
      nlinarith only [h₁,hc]
    have hL : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    have hScale : Real.sqrt T*Real.sqrt (k:ℝ) = T^2 := scale_sqrt_mul_sqrt k
    have hR₂ : σ*Real.log (k:ℝ) ≤ 3*T^2 := by
      have h₁ := mul_le_mul_of_nonneg_right hU hL
      have h₂ := mul_le_mul_of_nonneg_left hLog (show 0 ≤ 3*Real.sqrt T by positivity)
      exact h₁.trans (by simpa only [mul_assoc,hScale] using h₂)
    have hk₁ : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hR₃ : σ*2 ≤ 6*T^2 := by
      have h₁ := mul_le_mul_of_nonneg_right hU (show 0 ≤ (2:ℝ) by norm_num)
      have h₂ : Real.sqrt T ≤ T^2 := by
        have hK := Real.sqrt_le_sqrt hk₁
        rw [Real.sqrt_one] at hK
        have h := mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg T)
        rw [mul_one,hScale] at h
        exact h
      linarith only [h₁,h₂]
    have hC : B+18 ≤ 192*B^3 := by
      have h₁ := le_self_pow₀ hB (by decide : (3:ℕ) ≠ 0)
      have h₂ := one_le_pow₀ (n := 3) hB
      linarith only [h₁,h₂]
    have hHH : T^2 ≤ H := le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
    have hE : σ*(M+1+R) = σ*M+σ*(3*Real.sqrt ((i+1:ℕ):ℝ))+
        σ*Real.log (k:ℝ)+σ*2 := by dsimp only [R,r]; ring
    rw [hE,hSM]
    exact (show B*H+σ*(3*Real.sqrt ((i+1:ℕ):ℝ))+σ*Real.log (k:ℝ)+σ*2 ≤ (B+18)*H
      by linarith only [hR₁,hR₂,hR₃,hHH]).trans (mul_le_mul_of_nonneg_right hC hH)
  have hSub : E ∩ {X | ∃ t ∈ onScaleInterval k 4,
      X i t < -(192*B^3)*onScaleRankHeight i-(192*B^3)*T^2} ⊆
      E ∩ extractBlock a b 0 i ⁻¹' F := by
    rintro X ⟨hX,s,hs,hZ⟩
    let u := unitTimeOfInterval a b hab ⟨s,hs⟩
    have hTime : physicalTime a b u = s := by
      rw [physicalTime_apply,unitTimeOfInterval_val,div_eq_mul_inv,
        ← mul_assoc,mul_comm (b-a) (s-a),mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'),mul_one,
        add_sub_cancel]
    refine ⟨hX,⟨u,?_⟩⟩
    simp only [extractBlock,zero_add,Fin.val_last,ContinuousMap.comp_apply,hTime]
    linarith only [hSig,hZ,show 192*B^3*H = 192*B^3*onScaleRankHeight i+192*B^3*T^2 by dsimp only [H]; ring]
  refine (measure_mono hSub).trans ?_
  rw [((hG.2.2 a b 0 i hab).2 F hF).2 E hEM]
  have hBound : ∀ᵐ X ∂μ.restrict E, avoidanceBlockMeasure 1 a b 0 i X F ≤ ENNReal.ofReal (2*ε) := by
    filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hEM),
      ae_restrict_of_ae hG.2.1,ae_restrict_of_ae (hG.2.2 a b 0 i hab).1] with X hX hO hP
    have hEnd (t : ℝ) (ht : t ∈ onScaleEndpoints k 4) (j : Fin (i+1)) :
        -M ≤ X j.val t/σ := by
      have hBtr := (hX.1 i hi t ht).1
      have hh : StrictAnti (fun j : Fin (i+1) => X j.val t) :=
        Fin.strictAnti_iff_succ_lt.mpr fun j => hO j.val t
      have hV : X i t ≤ X j.val t := hh.antitone (Fin.le_last j)
      have hA : -(B*H) ≤ X j.val t := by
        dsimp only [H]
        linarith only [hBtr,hV]
      dsimp only [M]
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hA hσ.le
    exact avoidanceBlockMeasure_bottom_pathLowerTail hab i hO hP
      (hEnd a (by simp [onScaleEndpoints,a,T])) (hEnd b (by simp [onScaleEndpoints,b,T]))
      (lt_add_one r) hε hε' hTail
  refine (lintegral_mono_ae hBound).trans ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

theorem eventually_tallPathLowerLocationEstimate
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    ∃ C > 0, ∀ (P : ℕ), 0 < P → ∀ B ≥ 1,
      ∀ᶠ k : ℕ in atTop, ∀ L : ℝ,
        μ (boundaryTallRectangleEvent (P*k) k 4 B L \
          tallPathLowerLocationEvent k (P*k) (192*B^3)) ≤
            ENNReal.ofReal (C*Real.exp (-(1/4)*(Real.log (k:ℝ))^2)) := by
  obtain ⟨C,hC,hSpec⟩ := exists_hermitianBridgeEigenMeasure_spectrumExcessTail
  refine ⟨2*C,by positivity,?_⟩
  intro P hP B hB
  have hLog : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSq := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hLog
  have hRate : Tendsto (fun k : ℕ => C*Real.exp (-(1/2)*(Real.log (k:ℝ))^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_atBot.comp (hSq.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))).const_mul C
  filter_upwards [hLog.eventually_ge_atTop (max (Real.log (P:ℝ)) 8),
    hRate.eventually_lt_const (by norm_num : (0:ℝ)<1/4),eventually_log_nat_le_sqrt,
    eventually_gt_atTop (0:ℕ)] with k hCut hBudget hL hk L
  let N := P*k
  let u := Real.log (k:ℝ)
  let ε := C*Real.exp (-u^2/2)
  let E := boundaryTallRectangleEvent N k 4 B L
  let I (i : Fin N) := E ∩ {X | ∃ t ∈ onScaleInterval k 4,
    X i.val t < -(192*B^3)*onScaleRankHeight i.val-(192*B^3)*onScaleTime k^2}
  have hR : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hk)
  have hε : 0 < ε := mul_pos hC (Real.exp_pos _)
  have hε' : ε < 1/4 := by
    dsimp only [ε,u]
    rw [show -(Real.log (k:ℝ))^2/2 = -(1/2)*(Real.log (k:ℝ))^2 by ring]
    exact hBudget
  have hEach (i : Fin N) : μ (I i) ≤ ENNReal.ofReal (2*ε) := by
    apply lowerLocation_path hG hk i.isLt hB hL hε hε'
    refine (hSpec (i.val+1) u hR).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have hn := Nat.cast_nonneg (α := ℝ) (i.val+1); dsimp only [u]; linarith only [hn])) hC.le
  have hSub : E \ tallPathLowerLocationEvent k N (192*B^3) ⊆ ⋃ i : Fin N, I i := by
    rintro X ⟨hX,hBad⟩
    change ¬ ∀ i < N, ∀ t ∈ onScaleInterval k 4,
      -(192*B^3)*onScaleRankHeight i-(192*B^3)*onScaleTime k^2 ≤ X i t at hBad
    push_neg at hBad
    obtain ⟨i,hi,t,ht,hZ⟩ := hBad
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hX,t,ht,hZ⟩
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ I).trans
    ((Finset.sum_le_sum fun i _ => hEach i).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ : 0 < (k:ℝ) := by exact_mod_cast hk
  have h₂ : 0 < (P:ℝ) := by exact_mod_cast hP
  have hCut' : max (Real.log (P:ℝ)) 8 ≤ u := hCut
  have hExp : (N:ℝ) ≤ Real.exp (u^2/4) := by
    have hP' : Real.log (P:ℝ) ≤ u := (le_max_left _ _).trans hCut'
    have h8 : 8 ≤ u := (le_max_right _ _).trans hCut'
    have h := Real.exp_le_exp.mpr (show Real.log (P:ℝ)+u ≤ u^2/4 by
      nlinarith only [hP',mul_nonneg hR (sub_nonneg.mpr h8)])
    rw [Real.exp_add,Real.exp_log h₂,show Real.exp u = (k:ℝ) from Real.exp_log h₁] at h
    simpa only [N,Nat.cast_mul] using h
  calc
    _ ≤ Real.exp (u^2/4)*(2*ε) := mul_le_mul_of_nonneg_right hExp (by positivity)
    _ = 2*C*Real.exp (-(1/4)*u^2) := by
      dsimp only [ε]
      rw [show Real.exp (u^2/4)*(2*(C*Real.exp (-u^2/2))) =
        2*C*(Real.exp (u^2/4)*Real.exp (-u^2/2)) by ring,← Real.exp_add]
      congr 2
      ring

end

end AggarwalHuang

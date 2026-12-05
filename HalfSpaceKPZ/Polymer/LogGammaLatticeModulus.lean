module

public import HalfSpaceKPZ.Polymer.LogGammaLatticeMoments
public import HalfSpaceKPZ.Polymer.WalkTerminalSpatialMoment
public import HalfSpaceKPZ.Polymer.WalkTerminalTimeMoment
public import HalfSpaceKPZ.Probability.LpIncrementTails
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Moment bounds for increments of the actual lattice partitions -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem lpNorm_le_of_lpNorm_square_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℕ} (hr : r ≠ 0) {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (h : lpNorm (fun ω ↦ f ω^2) (r:ℝ≥0∞) μ ≤ M^2) :
    lpNorm f ((2*r:ℕ):ℝ≥0∞) μ ≤ M := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hM
  rw [lpNorm_sq_eq_lpNorm_square hr hf]
  exact h

private theorem eventually_log_nat_le_sqrt_sqrt :
    ∀ᶠ N : ℕ in atTop, log (N:ℝ) ≤ sqrt (sqrt (N:ℝ)) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).bound (c := 1) zero_lt_one
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with N h
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- On a positive duration window, the difference between the actual
normalized lattice partition and its bulk-driven prefix is uniformly small
in the fixed even norm. -/
theorem normalizedLogGammaPartition_sub_walkModelPrefix_lpNorm_uniform (α : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (kind : WalkKind) (p q : EvenSite), time p ≤ time q →
      τ*N ≤ (stepCount p q:ℝ) → (stepCount p q:ℝ) ≤ T*N →
      (kind = .full ∨ (0 ≤ position p ∧ 0 ≤ position q)) →
      let m := sqrt (N:ℝ)/(sqrt N+(α-1/2))
      lpNorm (fun ω ↦ normalizedLogGammaPartition N kind α p q ω-walkModelPrefix N kind m p q ω)
        ((2*r:ℕ):ℝ≥0∞) (environmentLaw (latticeTheta N)) ≤ H/sqrt (sqrt (sqrt (N:ℝ))) := by
  let A := α-1/2
  obtain ⟨C₀,hC₀,hBulk⟩ := bulkLogGamma_terminal_lpNorm_sq_uniform A hτ hT r hr
  obtain ⟨C₁,hC₁,hTerminal⟩ := robinLogGamma_terminal_lpNorm_sq_uniform α hτ hT r hr
  obtain ⟨C₂,hC₂,hWall⟩ := robinLogGammaPrefix_lpNorm_sq_uniform α hτ hT r hr
  have hr₀ : r ≠ 0 := by omega
  let H := sqrt C₀+sqrt C₁+sqrt (2*C₂)
  refine ⟨H,by unfold H; positivity,?_⟩
  have hsN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBulk,hTerminal,hWall,eventually_memLp_normalizedLogGammaPartition_and_prefix α r hr₀,
    eventually_gt_atTop 0,hsN.eventually_ge_atTop (2*(|A|+1)),eventually_log_nat_le_sqrt_sqrt]
    with N hBulk hTerminal hWall hLp hN hLarge hLog
  change 2*(|A|+1) ≤ sqrt (N:ℝ) at hLarge
  intro kind p q hpq hlow hhigh hpos m
  let μ := environmentLaw (latticeTheta N)
  let G := normalizedLogGammaPartition N kind α p q
  let P := walkModelPrefix N kind m p q
  let s := sqrt (N:ℝ)
  let t := sqrt s
  let z := sqrt t
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hs : 0 < s := sqrt_pos.mpr hN₀
  have hs₁ : 1 ≤ s := one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)
  have ht : 0 < t := sqrt_pos.mpr hs
  have ht₁ : 1 ≤ t := one_le_sqrt.mpr hs₁
  have hts : t ≤ s := (sqrt_le_left hs.le).mpr (by
    simpa only [pow_two] using le_mul_of_one_le_right hs.le hs₁)
  have hz : 0 < z := sqrt_pos.mpr ht
  have htsq : t^2 = s := sq_sqrt hs.le
  have hlarge : 2* |A| ≤ s := by change 2*(|A|+1) ≤ s at hLarge; linarith
  have mG := measurable_normalizedLogGammaPartition N kind α p q
  have mP := measurable_walkModelPrefix N kind m p q
  change lpNorm (fun ω ↦ G ω-P ω) ((2*r:ℕ):ℝ≥0∞) μ ≤ H/z
  have hBulkCase (hKind : kind ≠ .reflected)
      (hEq : ∀ ω, G ω-P ω = P ω*(bulkLogGammaWalkWeight N q ω-1))
      (hP : P = bulkLogGammaPrefix kind N p q) :
      lpNorm (fun ω ↦ G ω-P ω) ((2*r:ℕ):ℝ≥0∞) μ ≤ H/z := by
    have h := hBulk hlarge kind p q hKind hpq hlow hhigh
    change lpNorm (fun ω ↦ (bulkLogGammaPrefix kind N p q ω*(bulkLogGammaWalkWeight N q ω-1))^2)
      (r:ℝ≥0∞) μ ≤ C₀/s at h
    rw [← hP] at h
    simp_rw [← hEq] at h
    have h' : lpNorm (fun ω ↦ (G ω-P ω)^2) (r:ℝ≥0∞) μ ≤ (sqrt C₀/z)^2 := by
      rw [div_pow,sq_sqrt hC₀,show z^2 = t from sq_sqrt ht.le]
      exact h.trans (div_le_div_of_nonneg_left hC₀ ht hts)
    exact (lpNorm_le_of_lpNorm_square_le hr₀ (mG.sub mP) (by positivity) h').trans
      (div_le_div_of_nonneg_right (by unfold H; linarith [sqrt_nonneg C₁,sqrt_nonneg (2*C₂)]) hz.le)
  cases kind with
  | full =>
    have he : P = bulkLogGammaPrefix .full N p q := funext (walkModelPrefix_full_eq N hN m p q)
    refine hBulkCase (by intro hh; cases hh) (fun ω ↦ ?_) he
    rw [he]
    change normalizedLogGammaPartition N .full α p q ω-bulkLogGammaPrefix .full N p q ω = _
    rw [normalizedLogGammaPartition,normalized_fullLogGammaPartition_eq N hN₀.le p q hpq]
    ring
  | killed =>
    have he : P = bulkLogGammaPrefix .killed N p q := funext (walkModelPrefix_killed_eq N hN m p q)
    refine hBulkCase (by intro hh; cases hh) (fun ω ↦ ?_) he
    rw [he]
    change normalizedLogGammaPartition N .killed α p q ω-bulkLogGammaPrefix .killed N p q ω = _
    rw [normalizedLogGammaPartition,normalized_dirichletLogGammaPartition_eq N hN₀.le p q hpq]
    ring
  | reflected =>
    obtain ⟨hp,hq⟩ := hpos.resolve_left (by intro hh; cases hh)
    let R := robinLogGammaPrefix N α p q
    have he : P = robinLogGammaMeanWallPrefix N α p q := funext (walkModelPrefix_reflected_eq N hN α p q)
    have hR (ω : Environment) : G ω-R ω = R ω*(robinLogGammaWalkWeight N α q ω-1) := by
      change normalizedLogGammaPartition N .reflected α p q ω-R ω = _
      rw [normalizedLogGammaPartition,normalized_robinLogGammaPartition_eq N α hN₀.le p q hpq]
      unfold R
      ring
    have hDen : 0 < (s+A) := by linarith [neg_abs_le A]
    have mR : Measurable R := by
      apply (measurable_walkPrefix (robinLogGammaWalkWeight N α) (fun v ↦ ?_) .reflected p q).const_mul
      rw [show robinLogGammaWalkWeight N α v =
        (fun ω ↦ (if position v = 0 then s/(s+A) else 1)*robinMeanOneWeight N α v ω) from
        funext (robinLogGammaWalkWeight_eq_mean_mul hDen v)]
      exact (measurable_robinMeanOneWeight N α v).const_mul _
    have hGt := hTerminal p q hpq hlow hhigh hp hq
    change lpNorm (fun ω ↦ (R ω*(robinLogGammaWalkWeight N α q ω-1))^2) (r:ℝ≥0∞) μ ≤ C₁/s at hGt
    simp_rw [← hR] at hGt
    have hGt' : lpNorm (fun ω ↦ (G ω-R ω)^2) (r:ℝ≥0∞) μ ≤ (sqrt C₁/z)^2 := by
      rw [div_pow,sq_sqrt hC₁,show z^2 = t from sq_sqrt ht.le]
      exact hGt.trans (div_le_div_of_nonneg_left hC₁ ht hts)
    have hWall' := (hWall p q hpq hlow hhigh hp hq).2
    change lpNorm (fun ω ↦ (R ω-robinLogGammaMeanWallPrefix N α p q ω)^2) (r:ℝ≥0∞) μ ≤
      C₂*((1+log (N:ℝ))/s) at hWall'
    rw [← he] at hWall'
    have hLogRate : (1+log (N:ℝ))/s ≤ 2/t := by
      have hNear : 1+log (N:ℝ) ≤ 2*t := by change log (N:ℝ) ≤ t at hLog; linarith only [hLog,ht₁]
      refine (div_le_div_of_nonneg_right hNear hs.le).trans_eq ?_
      rw [← htsq]
      field_simp [ht.ne']
    have hRt' : lpNorm (fun ω ↦ (R ω-P ω)^2) (r:ℝ≥0∞) μ ≤ (sqrt (2*C₂)/z)^2 := by
      rw [div_pow,sq_sqrt (by positivity : 0 ≤ 2*C₂),show z^2 = t from sq_sqrt ht.le]
      exact hWall'.trans ((mul_le_mul_of_nonneg_left hLogRate hC₂).trans_eq (by ring))
    have hGR := lpNorm_le_of_lpNorm_square_le hr₀ (mG.sub mR) (by positivity) hGt'
    have hRP := lpNorm_le_of_lpNorm_square_le hr₀ (mR.sub mP) (by positivity) hRt'
    obtain ⟨hGmem,hRmem⟩ := hLp .reflected p q hpq
    have hSplit : (fun ω ↦ G ω-P ω) = (G-R)+(R-P) := by
      funext ω
      change G ω-P ω = (G ω-R ω)+(R ω-P ω)
      ring
    rw [hSplit]
    refine (lpNorm_add_le (hGmem.sub hRmem) (by exact_mod_cast (show 1 ≤ 2*r by omega))).trans ?_
    refine (add_le_add hGR hRP).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by unfold H; linarith [sqrt_nonneg C₀]) hz.le

private theorem norm_to_hasLpIncrement {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {U V : Ω → ℝ} {B : ℝ} (h : MemLp (U-V) p μ)
    (hB : lpNorm (U-V) p μ ≤ B) : HasLpIncrement μ p U V B := by
  refine ⟨h.toLp (U-V),h.coeFn_toLp,?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae h.coeFn_toLp,toReal_eLpNorm]
  exact hB

/-- On a compact positive duration window, changing either terminal
coordinate of a lattice partition has a uniform Hölder moment bound. -/
theorem eventually_normalizedLogGammaPartition_terminal_hasLpIncrement (α : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (p q q' : EvenSite),
      time p ≤ time q → time p ≤ time q' →
      τ*N ≤ (stepCount p q:ℝ) → τ*N ≤ (stepCount p q':ℝ) →
      (stepCount p q:ℝ) ≤ T*N → (stepCount p q':ℝ) ≤ T*N →
      (kind = .full ∨ (0 ≤ position p ∧ 0 ≤ position q ∧ 0 ≤ position q')) →
      let μ := environmentLaw (latticeTheta N)
      let X := normalizedLogGammaPartition N kind α p q
      let Y := normalizedLogGammaPartition N kind α p q'
      (∀ u : ℕ, (u:ℝ) ≤ sqrt N → time q = time q' → position q' = position q+2*(u:ℤ) →
        HasLpIncrement μ ((2*r:ℕ):ℝ≥0∞) Y X (H*((u:ℝ)/sqrt N)^(1/8:ℝ))) ∧
      (∀ u : ℕ, u ≤ N → position q' = position q → time q' = time q+2*(u:ℤ) →
        HasLpIncrement μ ((2*r:ℕ):ℝ≥0∞) Y X (H*((u:ℝ)/N)^(1/8:ℝ))) := by
  let A := α-1/2
  obtain ⟨C,hC,hErr⟩ := normalizedLogGammaPartition_sub_walkModelPrefix_lpNorm_uniform α hτ hT r hr
  obtain ⟨C₁,hC₁,hSpace⟩ := walkModelPrefix_terminal_spatial_lpNorm_sq_le A hτ hT r hr
  obtain ⟨C₂,hC₂,hTime⟩ := walkModelPrefix_terminal_time_lpNorm_sq_le A hτ hT r hr
  have hr₀ : r ≠ 0 := by omega
  let H := 2*C+sqrt C₁+sqrt C₂
  refine ⟨H,by unfold H; positivity,?_⟩
  have hsN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hErr,hSpace,hTime,eventually_memLp_normalizedLogGammaPartition_and_prefix α r hr₀,
    eventually_memLp_walkModelPrefix r hr₀,eventually_gt_atTop 0,
    hsN.eventually_ge_atTop (2*|A|)] with N hErr hSpace hTime hActual hMem hN hA
  change 2*|A| ≤ sqrt (N:ℝ) at hA
  intro kind p q q' hpq hpq' hLo hLo' hHi hHi' hpos μ X Y
  let m := sqrt (N:ℝ)/(sqrt N+A)
  let P := walkModelPrefix N kind m p q
  let Q := walkModelPrefix N kind m p q'
  let s := sqrt (N:ℝ)
  let z := sqrt (sqrt s)
  let pwr : ℝ≥0∞ := ((2*r:ℕ):ℝ≥0∞)
  have hpwr : 1 ≤ pwr := by
    change 1 ≤ ((2*r:ℕ):ℝ≥0∞)
    exact_mod_cast (show 1 ≤ 2*r by omega)
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hs : 0 < s := sqrt_pos.mpr hN₀
  have hz : 0 < z := by unfold z; positivity
  have hp : kind = .full ∨ (0 ≤ position p ∧ 0 ≤ position q) := hpos.imp_right (fun ⟨h₁,h₂,_⟩ ↦ ⟨h₁,h₂⟩)
  have hp' : kind = .full ∨ (0 ≤ position p ∧ 0 ≤ position q') := hpos.imp_right (fun ⟨h₁,_,h₃⟩ ↦ ⟨h₁,h₃⟩)
  have hX : MemLp X pwr μ := (hActual kind p q hpq).1
  have hY : MemLp Y pwr μ := (hActual kind p q' hpq').1
  have hP : MemLp P pwr μ := hMem kind m p q
  have hQ : MemLp Q pwr μ := hMem kind m p q'
  have hXerr : lpNorm (X-P) pwr μ ≤ C/z := hErr kind p q hpq hLo hHi hp
  have hYerr : lpNorm (Y-Q) pwr μ ≤ C/z := hErr kind p q' hpq' hLo' hHi' hp'
  have hCore {w : ℝ} (hw : 0 ≤ w) (hRate : 1/z ≤ w)
      (hBound : lpNorm (Q-P) pwr μ ≤ (sqrt C₁+sqrt C₂)*w) :
      HasLpIncrement μ pwr Y X (H*w) := by
    apply norm_to_hasLpIncrement (hY.sub hX)
    have hSplit : Y-X = ((Y-Q)+(Q-P))+(P-X) := by abel
    rw [hSplit]
    refine (lpNorm_add_le ((hY.sub hQ).add (hQ.sub hP)) hpwr).trans ?_
    have hPX : lpNorm (P-X) pwr μ ≤ C/z := (lpNorm_sub_comm P X pwr μ).trans_le hXerr
    refine (add_le_add ((lpNorm_add_le (hY.sub hQ) hpwr).trans (add_le_add hYerr hBound)) hPX).trans ?_
    have hRate' : C/z ≤ C*w := by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hRate hC
    unfold H
    nlinarith only [hRate']
  have hZero (he : q' = q) : HasLpIncrement μ pwr Y X (H*(0:ℝ)^(1/8:ℝ)) := by
    have hEq : Y = X := by dsimp [Y,X]; rw [he]
    refine norm_to_hasLpIncrement (hY.sub hX) ?_
    rw [hEq,sub_self,lpNorm_zero]
    positivity
  have hRpow (w : ℝ) (hw : 0 ≤ w) : sqrt (sqrt (sqrt w)) = w^(1/8:ℝ) := by
    simp only [sqrt_eq_rpow,← rpow_mul hw]
    norm_num
  have hz_le (u : ℕ) (hu₀ : 0 < u) : 1/z ≤ ((u:ℝ)/N)^(1/8:ℝ) := by
    have hEq : 1/z = (1/(N:ℝ))^(1/8:ℝ) := by
      rw [← hRpow _ (by positivity),sqrt_div zero_le_one,sqrt_one,
        sqrt_div zero_le_one,sqrt_one,sqrt_div zero_le_one,sqrt_one]
    rw [hEq]
    exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hu₀) hN₀.le) (by norm_num)
  refine ⟨?_,?_⟩
  · intro u hu ht hx
    by_cases hu₀ : u = 0
    · have hqEq : position q' = position q := by simpa [hu₀] using hx
      have he : q' = q := by
        apply Subtype.ext
        rw [← time_position_coordinates q',← time_position_coordinates q,hqEq,ht]
      simpa only [hu₀,Nat.cast_zero,zero_div] using hZero he
    let w := ((u:ℝ)/s)^(1/8:ℝ)
    have hw : 0 ≤ w := by unfold w; positivity
    have hsN₀ : s ≤ N := (sqrt_le_left hN₀.le).mpr
      (by rw [pow_two]; exact le_mul_of_one_le_right hN₀.le (Nat.one_le_cast.mpr hN))
    have hw' := (hz_le u (Nat.pos_of_ne_zero hu₀)).trans
      (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (Nat.cast_nonneg u) hs hsN₀) (by norm_num : 0 ≤ (1:ℝ)/8))
    refine hCore hw hw' ?_
    have hSpace' := hSpace hA kind p q q' hpq ht hLo hHi
      (hpos.imp_right (fun ⟨_,h,_⟩ ↦ h)) u hu hx
    have hBound : lpNorm (Q-P) pwr μ ≤ sqrt C₁ * sqrt (sqrt ((u:ℝ)/s)) := by
      have hh : lpNorm (fun ω ↦ (Q ω-P ω)^2) (r:ℝ≥0∞) μ ≤ (sqrt C₁*sqrt (sqrt ((u:ℝ)/s)))^2 := by
        rw [mul_pow,sq_sqrt hC₁,sq_sqrt (sqrt_nonneg _)]
        exact hSpace'
      exact lpNorm_le_of_lpNorm_square_le hr₀
        ((measurable_walkModelPrefix N kind m p q').sub (measurable_walkModelPrefix N kind m p q)) (by positivity) hh
    have hsmall : sqrt (sqrt ((u:ℝ)/s)) ≤ w := by
      unfold w
      rw [← hRpow _ (by positivity)]
      have h := sqrt_nonneg (sqrt ((u:ℝ)/s))
      have h' := sqrt_le_one.mpr (sqrt_le_one.mpr ((div_le_one hs).mpr hu))
      exact (le_sqrt h h).mpr (by nlinarith only [mul_nonneg h (sub_nonneg.mpr h')])
    exact hBound.trans (mul_le_mul (by linarith [sqrt_nonneg C₂]) hsmall (sqrt_nonneg _) (by positivity))
  · intro u hu hx ht
    by_cases hu₀ : u = 0
    · have hqEq : time q' = time q := by simpa [hu₀] using ht
      have he : q' = q := by
        apply Subtype.ext
        rw [← time_position_coordinates q',← time_position_coordinates q,hx,hqEq]
      simpa only [hu₀,Nat.cast_zero,zero_div] using hZero he
    let w := ((u:ℝ)/N)^(1/8:ℝ)
    have hw : 0 ≤ w := by unfold w; positivity
    refine hCore hw (hz_le u (Nat.pos_of_ne_zero hu₀)) ?_
    have hTime' := hTime hA kind p q q' hpq hLo hHi'
      (hpos.imp_right (fun ⟨_,h,_⟩ ↦ h)) hx u hu ht
    have hBound : lpNorm (Q-P) pwr μ ≤ sqrt C₂*w := by
      have hh : lpNorm (fun ω ↦ (Q ω-P ω)^2) (r:ℝ≥0∞) μ ≤ (sqrt C₂*w)^2 := by
        unfold w
        rw [← hRpow _ (by positivity),mul_pow,sq_sqrt hC₂,sq_sqrt (sqrt_nonneg _)]
        exact hTime'
      exact lpNorm_le_of_lpNorm_square_le hr₀
        ((measurable_walkModelPrefix N kind m p q').sub (measurable_walkModelPrefix N kind m p q)) (by positivity) hh
    exact hBound.trans (mul_le_mul_of_nonneg_right (by linarith [sqrt_nonneg C₁]) hw)

private theorem hasLpIncrement_comp_preserving {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} {U V : Ω → ℝ} {B : ℝ} {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) (h : HasLpIncrement μ p U V B) :
    HasLpIncrement μ p (U ∘ f) (V ∘ f) B := by
  obtain ⟨F,hF,hB⟩ := h
  have hFp := (Lp.memLp F).comp_measurePreserving hf
  refine ⟨hFp.toLp (F ∘ f),hFp.coeFn_toLp.trans (hf.quasiMeasurePreserving.ae_eq_comp hF),?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae hFp.coeFn_toLp,
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F) hf,← Lp.norm_def]
  exact hB

/-- Exact time reversal gives the two initial-coordinate estimates with the
same constants as the terminal-coordinate estimates. -/
theorem eventually_normalizedLogGammaPartition_initial_hasLpIncrement (α : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, ∀ (kind : WalkKind) (p p' q : EvenSite),
      time p ≤ time q → time p' ≤ time q →
      τ*N ≤ (stepCount p q:ℝ) → τ*N ≤ (stepCount p' q:ℝ) →
      (stepCount p q:ℝ) ≤ T*N → (stepCount p' q:ℝ) ≤ T*N →
      (kind = .full ∨ (0 ≤ position p ∧ 0 ≤ position p' ∧ 0 ≤ position q)) →
      let μ := environmentLaw (latticeTheta N)
      let X := normalizedLogGammaPartition N kind α p q
      let Y := normalizedLogGammaPartition N kind α p' q
      (∀ u : ℕ, (u:ℝ) ≤ sqrt N → time p = time p' → position p' = position p+2*(u:ℤ) →
        HasLpIncrement μ ((2*r:ℕ):ℝ≥0∞) Y X (H*((u:ℝ)/sqrt N)^(1/8:ℝ))) ∧
      (∀ u : ℕ, u ≤ N → position p' = position p → time p' = time p+2*(u:ℤ) →
        HasLpIncrement μ ((2*r:ℕ):ℝ≥0∞) Y X (H*((u:ℝ)/N)^(1/8:ℝ))) := by
  obtain ⟨C,hC,hTerm⟩ := eventually_normalizedLogGammaPartition_terminal_hasLpIncrement α hτ hT r hr
  refine ⟨C,hC,?_⟩
  filter_upwards [hTerm] with N hTerm
  intro kind p p' q hpq hpq' hlo hlo' hhi hhi' hpos μ X Y
  let rev := reversePolymerEvenSite
  have htime (v : EvenSite) : time (rev v) = -time v := time_reversePolymerSite _
  have hposition (v : EvenSite) : position (rev v) = position v := position_reversePolymerSite _
  have hstep (u v : EvenSite) : stepCount (rev v) (rev u) = stepCount u v := by
    simp only [stepCount,htime,neg_sub_neg]
  have htime₁ : time (rev q) ≤ time (rev p) := by simpa only [htime,neg_le_neg_iff] using hpq
  have htime₂ : time (rev q) ≤ time (rev p') := by simpa only [htime,neg_le_neg_iff] using hpq'
  have hpos₁ : kind = .full ∨ (0 ≤ position (rev q) ∧ 0 ≤ position (rev p) ∧ 0 ≤ position (rev p')) := by
    simp only [hposition]
    exact hpos.imp_right fun ⟨hp,hp',hq⟩ ↦ ⟨hq,hp,hp'⟩
  have hpos₂ : kind = .full ∨ (0 ≤ position (rev q) ∧ 0 ≤ position (rev p') ∧ 0 ≤ position (rev p)) := by
    simp only [hposition]
    exact hpos.imp_right fun ⟨hp,hp',hq⟩ ↦ ⟨hq,hp',hp⟩
  let X' := normalizedLogGammaPartition N kind α (rev q) (rev p)
  let Y' := normalizedLogGammaPartition N kind α (rev q) (rev p')
  have hf : MeasurePreserving reversePolymerEnvironment μ μ :=
    measurePreserving_reversePolymerEnvironment (by unfold latticeTheta; positivity)
  have hX : X' ∘ reversePolymerEnvironment = X :=
    funext (normalizedLogGammaPartition_reverse_time N kind α p q)
  have hY : Y' ∘ reversePolymerEnvironment = Y :=
    funext (normalizedLogGammaPartition_reverse_time N kind α p' q)
  have hTransport {B : ℝ} (h : HasLpIncrement μ ((2*r:ℕ):ℝ≥0∞) Y' X' B) :
      HasLpIncrement μ ((2*r:ℕ):ℝ≥0∞) Y X B := by
    rw [← hY,← hX]
    exact hasLpIncrement_comp_preserving hf h
  refine ⟨?_,?_⟩
  · intro u hu ht hx
    apply hTransport
    exact (hTerm kind (rev q) (rev p) (rev p') htime₁ htime₂
      (by simpa only [hstep] using hlo) (by simpa only [hstep] using hlo')
      (by simpa only [hstep] using hhi) (by simpa only [hstep] using hhi') hpos₁).1 u hu
      (by simp only [htime,ht]) (by simpa only [hposition] using hx)
  · intro u hu hx ht
    let : Fact (1 ≤ ((2*r:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*r by omega)⟩
    apply hTransport
    refine ((hTerm kind (rev q) (rev p') (rev p) htime₂ htime₁
      (by simpa only [hstep] using hlo') (by simpa only [hstep] using hlo)
      (by simpa only [hstep] using hhi') (by simpa only [hstep] using hhi) hpos₂).2 u hu
      (by simpa only [hposition] using hx.symm) ?_).symm
    simp only [htime,ht]
    ring

end HalfSpaceKPZ.Polymer

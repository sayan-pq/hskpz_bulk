module

public import HalfSpaceKPZ.Polymer.AiryBridgeTube
public import HalfSpaceKPZ.Polymer.AiryBridgeHybridMarginal
import HalfSpaceKPZ.Polymer.AiryBridgeBoundaryLift
import HalfSpaceKPZ.Polymer.AiryBridgeClosePairs
import HalfSpaceKPZ.Probability.BrownianBridgePathMonotonicity

/-! # Tube bounds for the conditioned bridges in DV Theorem 7.2 -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def bridgePinBarrier (T : ℝ≥0) (a b c : ℝ) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ bridgePinLine T a b t+c,
    (continuous_const.add ((NNReal.continuous_coe.div_const _).mul_const _)).add continuous_const⟩

/-- The separated-family clearance bound transfers to the original pins
and wall when both lie below the comparison data. -/
theorem measure_avoidingBridge_clearance_failure_le_of_raised_pins (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeBandParameters (m+1) 1 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1)
    (hpw₀ : p.2.2.1 0 0 < p.1 (Fin.last m)) (hpw₁ : p.2.2.1 0 T < p.2.1 (Fin.last m))
    (hle₀ : p.1 ≤ q.1) (hle₁ : p.2.1 ≤ q.2.1)
    (hleWall : ∀ s ≤ T, p.2.2.1 0 s ≤ q.2.2.1 0 s)
    {w : ℝ} (hw : 0 < w) (i : Fin (m+1)) (a b clearance : ℝ)
    (h₀ : ∀ i j : Fin (m+1), i < j → 2*w ≤ q.1 i-q.1 j)
    (h₁ : ∀ i j : Fin (m+1), i < j → 2*w ≤ q.2.1 i-q.2.1 j)
    (hWall : ∀ (i : Fin (m+1)) (j : Fin 1) s, s ≤ T →
      q.2.2.1 j s ≤ bridgePinLine T (q.1 i) (q.2.1 i) s-w)
    (ha : clearance+w ≤ a-q.1 i) (hb : clearance+w ≤ b-q.2.1 i) :
    brownianAvoidingBridgeFamilyKernel σ hT p
      {f | ¬ ∀ s ≤ T, f i s ≤ bridgePinLine T a b s-clearance} ≤
        ((m+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))) := by
  have hq₀ : StrictAnti q.1 := fun i j hij ↦ by linarith only [h₀ i j hij,hw]
  have hq₁ : StrictAnti q.2.1 := fun i j hij ↦ by linarith only [h₁ i j hij,hw]
  have hz (u v : ℝ) : bridgePinLine T u v 0 = u := by simp [bridgePinLine]
  have hEnd (u v : ℝ) : bridgePinLine T u v T = v := by
    rw [bridgePinLine,div_self (NNReal.coe_pos.mpr hT).ne',one_mul]
    ring
  have hqw₀ : q.2.2.1 0 0 < q.1 (Fin.last m) := by
    have h := hWall (Fin.last m) 0 0 zero_le
    rw [hz] at h
    linarith only [h,hw]
  have hqw₁ : q.2.2.1 0 T < q.2.1 (Fin.last m) := by
    have h := hWall (Fin.last m) 0 T le_rfl
    rw [hEnd] at h
    linarith only [h,hw]
  have h := measure_brownianAvoidingBridgeFamily_lowerWall_crossing_le m hσ hT p q hp₀ hp₁
    hq₀ hq₁ hle₀ hle₁ hleWall hpw₀ hpw₁ hqw₀ hqw₁ i (bridgePinBarrier T a b (-clearance))
  have he : {f : BrownianBridgeFamily (m+1) | ¬ ∀ s ≤ T, f i s ≤ bridgePinLine T a b s-clearance} =
      {f | ∃ s ≤ T, bridgePinBarrier T a b (-clearance) s < f i s} := by
    ext f
    change (¬ ∀ s ≤ T, f i s ≤ bridgePinLine T a b s-clearance) ↔
      ∃ s ≤ T, bridgePinLine T a b s+(-clearance) < f i s
    simp only [not_forall,not_le,sub_eq_add_neg,exists_prop]
  rw [← he] at h
  exact h.trans (measure_avoidingBridge_clearance_failure_le hσ hT q hw i a b clearance h₀ h₁ hWall ha hb)

/-- The bottom-up lift gives the clearance bound for the top curve of
the lower block on the deterministic good event in DV Lemma 7.3. The
input lists are indexed upward from the wall at depth zero. -/
theorem measure_avoidingBridge_clearance_failure_le_of_lift (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters (m+1) 1 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1)
    (hpw₀ : p.2.2.1 0 0 < p.1 (Fin.last m)) (hpw₁ : p.2.2.1 0 T < p.2.1 (Fin.last m))
    (pins₀ pins₁ : ℕ → ℝ) (hMono₀ : Monotone pins₀) (hMono₁ : Monotone pins₁)
    (hPin₀ : ∀ i : Fin (m+1), p.1 i = pins₀ (m+1-i.val))
    (hPin₁ : ∀ i : Fin (m+1), p.2.1 i = pins₁ (m+1-i.val))
    (floor₀ floor₁ : ℝ) (wall : C(ℝ≥0,ℝ))
    (hRaiseWall : ∀ s ≤ T, p.2.2.1 0 s ≤ wall s)
    (hWallCeil : ∀ s ≤ T, wall s ≤ bridgePinLine T floor₀ floor₁ s)
    {w δ : ℝ} (hw : 0 < w) {k anchor : ℕ} (hk : 0 < k)
    (ha : 0 < anchor) (ha' : anchor ≤ m+1) (hScale : (k:ℝ)*(2*w) ≤ δ)
    (hAnchor₀ : floor₀+(anchor:ℝ)*(2*w) ≤ pins₀ anchor)
    (hAnchor₁ : floor₁+(anchor:ℝ)*(2*w) ≤ pins₁ anchor)
    (hNoRun₀ : ∀ j, 0 < j → j+k ≤ m+1 →
      ∃ r, j ≤ r ∧ r < j+k ∧ δ < pins₀ (r+1)-pins₀ r)
    (hNoRun₁ : ∀ j, 0 < j → j+k ≤ m+1 →
      ∃ r, j ≤ r ∧ r < j+k ∧ δ < pins₁ (r+1)-pins₁ r)
    (hCut₀ : 4*δ ≤ pins₀ (m+2)-pins₀ (m+1))
    (hCut₁ : 4*δ ≤ pins₁ (m+2)-pins₁ (m+1)) :
    brownianAvoidingBridgeFamilyKernel σ hT p
      {f | ¬ ∀ s ≤ T, f 0 s ≤ bridgePinLine T (pins₀ (m+2)) (pins₁ (m+2)) s-δ} ≤
        ((m+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))) := by
  let depth (i : Fin (m+1)) := m+1-i.val
  let q : BrownianBridgeBandParameters (m+1) 1 0 :=
    (fun i ↦ bridgeLiftEndpoints floor₀ (2*w) pins₀ (depth i),
      fun i ↦ bridgeLiftEndpoints floor₁ (2*w) pins₁ (depth i),fun _ ↦ wall,Fin.elim0)
  have hd (i : Fin (m+1)) : 0 < depth i := by dsimp [depth]; have := i.isLt; omega
  have hUp₀ : p.1 ≤ q.1 := fun i ↦ (hPin₀ i).trans_le (le_bridgeLiftEndpoints (hd i))
  have hUp₁ : p.2.1 ≤ q.2.1 := fun i ↦ (hPin₁ i).trans_le (le_bridgeLiftEndpoints (hd i))
  have hSep (floor : ℝ) (pins : ℕ → ℝ) (i j : Fin (m+1)) (hij : i < j) :
      2*w ≤ bridgeLiftEndpoints floor (2*w) pins (depth i)-
        bridgeLiftEndpoints floor (2*w) pins (depth j) := by
    have hDepth : depth j < depth i := by
      dsimp [depth]
      have hi := i.isLt
      have hj := j.isLt
      have hab : i.val < j.val := hij
      omega
    have hOne : (1:ℝ) ≤ ((depth i-depth j:ℕ):ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hDepth
    have hh := bridgeLiftEndpoints_add_mul_le floor (2*w) pins (depth j) (depth i-depth j)
    rw [Nat.add_sub_of_le hDepth.le] at hh
    have hMul := mul_le_mul_of_nonneg_right hOne (show 0 ≤ 2*w by positivity)
    linarith only [hh,hMul]
  have hFloor (floor : ℝ) (pins : ℕ → ℝ) (i : Fin (m+1)) :
      w ≤ bridgeLiftEndpoints floor (2*w) pins (depth i)-floor := by
    have hh := bridgeLiftEndpoints_add_mul_le floor (2*w) pins 0 (depth i)
    simp only [Nat.zero_add,bridgeLiftEndpoints] at hh
    have hOne : (1:ℝ) ≤ (depth i:ℝ) := by exact_mod_cast hd i
    have hMul := mul_le_mul_of_nonneg_right hOne (show 0 ≤ 2*w by positivity)
    linarith only [hh,hMul,hw]
  have hWall (i : Fin (m+1)) (j : Fin 1) s (hs : s ≤ T) :
      q.2.2.1 j s ≤ bridgePinLine T (q.1 i) (q.2.1 i) s-w := by
    have h := le_sub_bridgePinLine hT hs
      (show w ≤ q.1 i-floor₀ from hFloor floor₀ pins₀ i)
      (show w ≤ q.2.1 i-floor₁ from hFloor floor₁ pins₁ i)
    change wall s ≤ _
    linarith only [hWallCeil s hs,h]
  have hK : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hW : w ≤ 2*δ := by
    have h := mul_le_mul_of_nonneg_right hK (show 0 ≤ 2*w by positivity)
    linarith only [h,hScale,hw]
  have ht₀ := bridgeLiftEndpoints_le_cut_sub_three ha ha' (show 0 ≤ 2*w by positivity)
    hMono₀ hAnchor₀ hScale hNoRun₀ hCut₀
  have ht₁ := bridgeLiftEndpoints_le_cut_sub_three ha ha' (show 0 ≤ 2*w by positivity)
    hMono₁ hAnchor₁ hScale hNoRun₁ hCut₁
  have hq₀ : q.1 0 ≤ pins₀ (m+2)-3*δ := by simpa [q,depth] using ht₀
  have hq₁ : q.2.1 0 ≤ pins₁ (m+2)-3*δ := by simpa [q,depth] using ht₁
  exact measure_avoidingBridge_clearance_failure_le_of_raised_pins m hσ hT p q hp₀ hp₁
    hpw₀ hpw₁ hUp₀ hUp₁ hRaiseWall hw 0 (pins₀ (m+2)) (pins₁ (m+2)) δ
    (hSep floor₀ pins₀) (hSep floor₁ pins₁) hWall
    (by linarith only [hq₀,hW]) (by linarith only [hq₁,hW])

/-- Raising and lowering the pins separates the comparison families by
twice the free tube width. Both ordered comparison laws then have the
free-bridge reflection bound outside those tubes. -/
theorem measure_orderedBridge_leaving_tube_le (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters (m+1) 0 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1)
    {w : ℝ} (hw : 0 < w) (i : Fin (m+1)) :
    brownianAvoidingBridgeFamilyKernel σ hT p
      {f | ¬ bridgeStaysInTube T (p.1 i) (p.2.1 i) ((2*(m:ℝ)+2)*w) (f i)} ≤
        ((m+1:ℕ):ℝ≥0∞)*(4*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))) := by
  let u (j : Fin (m+1)) := 2*w*((m:ℝ)-(j.val:ℝ))
  let d (j : Fin (m+1)) := 2*w*(j.val:ℝ)
  let q : BrownianBridgeBandParameters (m+1) 0 0 :=
    (fun j ↦ p.1 j+u j,fun j ↦ p.2.1 j+u j,Fin.elim0,Fin.elim0)
  let r : BrownianBridgeBandParameters (m+1) 0 0 :=
    (fun j ↦ p.1 j-d j,fun j ↦ p.2.1 j-d j,Fin.elim0,Fin.elim0)
  have idx (j : Fin (m+1)) : (j.val:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have up₀ (j : Fin (m+1)) : 0 ≤ u j := mul_nonneg (by positivity) (sub_nonneg.mpr (idx j))
  have down₀ (j : Fin (m+1)) : 0 ≤ d j := by unfold d; positivity
  have upM (j : Fin (m+1)) : u j ≤ 2*w*(m:ℝ) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
  have downM (j : Fin (m+1)) : d j ≤ 2*w*(m:ℝ) :=
    mul_le_mul_of_nonneg_left (idx j) (by positivity)
  have sep (x : Fin (m+1) → ℝ) (hx : StrictAnti x) (j k : Fin (m+1)) (hjk : j < k) :
      2*w ≤ x j+u j-(x k+u k) ∧ 2*w ≤ x j-d j-(x k-d k) := by
    have hGap : (j.val:ℝ)+1 ≤ (k.val:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (show j.val < k.val from hjk))
    have hMul := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 2*w by positivity)
    dsimp [u,d]
    constructor <;> linarith only [hMul,hx hjk]
  have hq₀ : StrictAnti q.1 := fun j k hjk ↦ by
    linarith only [show 2*w ≤ q.1 j-q.1 k from (sep p.1 hp₀ j k hjk).1,hw]
  have hq₁ : StrictAnti q.2.1 := fun j k hjk ↦ by
    linarith only [show 2*w ≤ q.2.1 j-q.2.1 k from (sep p.2.1 hp₁ j k hjk).1,hw]
  have hr₀ : StrictAnti r.1 := fun j k hjk ↦ by
    linarith only [show 2*w ≤ r.1 j-r.1 k from (sep p.1 hp₀ j k hjk).2,hw]
  have hr₁ : StrictAnti r.2.1 := fun j k hjk ↦ by
    linarith only [show 2*w ≤ r.2.1 j-r.2.1 k from (sep p.2.1 hp₁ j k hjk).2,hw]
  let c := (2*(m:ℝ)+1)*w
  let up := bridgePinBarrier T (p.1 i) (p.2.1 i) c
  let lo := bridgePinBarrier T (p.1 i) (p.2.1 i) (-c)
  let U : Set (BrownianBridgeFamily (m+1)) := {f | ∃ s ≤ T, up s < f i s}
  let L : Set (BrownianBridgeFamily (m+1)) := {f | ∃ s ≤ T, f i s < lo s}
  have hUp : brownianAvoidingBridgeFamilyKernel σ hT p U ≤ brownianAvoidingBridgeFamilyKernel σ hT q U :=
    (measure_brownianAvoidingBridgeFamily_noWall_crossings m hσ hT p q hp₀ hp₁ hq₀ hq₁
      (fun j ↦ le_add_of_nonneg_right (up₀ j)) (fun j ↦ le_add_of_nonneg_right (up₀ j)) i up).1
  have hLo : brownianAvoidingBridgeFamilyKernel σ hT p L ≤ brownianAvoidingBridgeFamilyKernel σ hT r L :=
    (measure_brownianAvoidingBridgeFamily_noWall_crossings m hσ hT r p hr₀ hr₁ hp₀ hp₁
      (fun j ↦ sub_le_self _ (down₀ j)) (fun j ↦ sub_le_self _ (down₀ j)) i lo).2
  let e := ((m+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ)))))
  have hSepUp : brownianAvoidingBridgeFamilyKernel σ hT q U ≤ e := by
    refine le_trans (measure_mono ?_) (measure_avoidingBridge_leaving_tubes_le hσ hT q hw
      (fun j k h ↦ (sep p.1 hp₀ j k h).1) (fun j k h ↦ (sep p.2.1 hp₁ j k h).1)
      (fun _ j ↦ j.elim0))
    rintro f ⟨s,hs,hCross⟩ hAll
    have hDiff := le_sub_bridgePinLine hT hs
      (show -(2*w*(m:ℝ)) ≤ p.1 i-q.1 i by change _ ≤ p.1 i-(p.1 i+u i); linarith only [upM i])
      (show -(2*w*(m:ℝ)) ≤ p.2.1 i-q.2.1 i by change _ ≤ p.2.1 i-(p.2.1 i+u i); linarith only [upM i])
    change bridgePinLine T (p.1 i) (p.2.1 i) s+c < f i s at hCross
    dsimp [c] at hCross
    linarith only [(abs_lt.mp (hAll i s hs)).2,hDiff,hCross]
  have hSepLo : brownianAvoidingBridgeFamilyKernel σ hT r L ≤ e := by
    refine le_trans (measure_mono ?_) (measure_avoidingBridge_leaving_tubes_le hσ hT r hw
      (fun j k h ↦ (sep p.1 hp₀ j k h).2) (fun j k h ↦ (sep p.2.1 hp₁ j k h).2)
      (fun _ j ↦ j.elim0))
    rintro f ⟨s,hs,hCross⟩ hAll
    have hDiff := le_sub_bridgePinLine hT hs
      (show -(2*w*(m:ℝ)) ≤ r.1 i-p.1 i by change _ ≤ p.1 i-d i-p.1 i; linarith only [downM i])
      (show -(2*w*(m:ℝ)) ≤ r.2.1 i-p.2.1 i by change _ ≤ p.2.1 i-d i-p.2.1 i; linarith only [downM i])
    change f i s < bridgePinLine T (p.1 i) (p.2.1 i) s-c at hCross
    dsimp [c] at hCross
    linarith only [(abs_lt.mp (hAll i s hs)).1,hDiff,hCross]
  calc
    _ ≤ brownianAvoidingBridgeFamilyKernel σ hT p (U ∪ L) := by
      apply measure_mono
      intro f hf
      by_contra hn
      apply hf
      intro s hs
      have hu : f i s ≤ up s := le_of_not_gt (fun h ↦ hn (Or.inl ⟨s,hs,h⟩))
      have hl : lo s ≤ f i s := le_of_not_gt (fun h ↦ hn (Or.inr ⟨s,hs,h⟩))
      change f i s ≤ bridgePinLine T (p.1 i) (p.2.1 i) s+c at hu
      change bridgePinLine T (p.1 i) (p.2.1 i) s-c ≤ f i s at hl
      dsimp [c] at hu hl
      exact abs_lt.mpr ⟨by linarith only [hl,hw],by linarith only [hu,hw]⟩
    _ ≤ _ := (measure_union_le _ _).trans
      ((add_le_add (hUp.trans hSepUp) (hLo.trans hSepLo)).trans_eq (by unfold e; ring))

/-- For the mesh and gap threshold in DV Theorem 7.2, a component
of at most the prescribed size contributes a stretched-exponential
tube error per bridge. -/
theorem measure_orderedBridge_leaving_dv_tube_le (m : ℕ)
    {k : ℝ} (hk : 0 < k) (γ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hMesh : (T:ℝ) ≤ k^(-(2/3:ℝ)-γ))
    (hSize : ((m+1:ℕ):ℝ) ≤ k^(γ/12))
    (p : BrownianBridgeBandParameters (m+1) 0 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1) (i : Fin (m+1)) :
    brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT p
      {f | ¬ bridgeStaysInTube T (p.1 i) (p.2.1 i) (k^(-(1/3:ℝ)-γ/4)/2) (f i)} ≤
        ((m+1:ℕ):ℝ≥0∞)*(4*ENNReal.ofReal (Real.exp (-(k^(γ/3))/64))) := by
  let N : ℝ := (m+1:ℕ)
  let δ : ℝ := k^(-(1/3:ℝ)-γ/4)
  let w := δ/(4*N)
  have hN : 0 < N := by dsimp [N]; positivity
  have hT' : (0:ℝ) < T := NNReal.coe_pos.mpr hT
  have hδ : 0 < δ := Real.rpow_pos_of_pos hk _
  have hw : 0 < w := div_pos hδ (by positivity)
  have hWidth : (2*(m:ℝ)+2)*w = δ/2 := by
    dsimp [w,N]
    push_cast
    field_simp
    ring
  have hPow (a : ℝ) : (k^a)^2 = k^(a+a) := by rw [sq,← Real.rpow_add hk]
  have hN₂ : N^2 ≤ k^(γ/6) := by
    calc
      _ ≤ (k^(γ/12))^2 := pow_le_pow_left₀ hN.le hSize _
      _ = _ := by rw [hPow,show γ/12+γ/12 = γ/6 by ring]
  have hδ' : δ^2 = k^(-(2/3:ℝ)-γ/2) := by
    dsimp only [δ]
    rw [hPow]
    congr 1
    ring
  have hRatio : k^(γ/3) ≤ δ^2/(N^2*(T:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      k^(γ/3)*(N^2*(T:ℝ)) ≤ k^(γ/3)*(k^(γ/6)*k^(-(2/3:ℝ)-γ)) := by gcongr
      _ = δ^2 := by
        rw [hδ',← Real.rpow_add hk,← Real.rpow_add hk]
        congr 1
        ring
  have hExp : -(w^2)/(2*(Real.sqrt 2)^2*(T:ℝ)) ≤ -(k^(γ/3))/64 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have he : w^2/(2*2*(T:ℝ)) = (δ^2/(N^2*(T:ℝ)))/64 := by
      dsimp [w]
      field_simp
      ring
    rw [neg_div,he,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hRatio (by norm_num : (0:ℝ) ≤ 64))
  have hσ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hBound := measure_orderedBridge_leaving_tube_le m hσ hT p hp₀ hp₁ hw i
  rw [hWidth] at hBound
  exact hBound.trans (by gcongr)

/-- On small-component pin data, a bridge from the actual close-edge
kernel has the quantitative tube bound on its slab. -/
theorem measure_airyCloseBridgeKernel_dv_tube_le {n m : ℕ}
    {k : ℝ} (hk : 0 < k) (γ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hMesh : (T:ℝ) ≤ k^(-(2/3:ℝ)-γ))
    (z : AiryBridgeExterior n m) (r : Fin m) (i : Fin (n+1))
    (hp₀ : StrictAnti (z.1 r.castSucc)) (hp₁ : StrictAnti (z.1 r.succ))
    (hClose : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n m T (k^(-(1/3:ℝ)-γ/4))) ≠ 0)
    (hSize : ∀ l u : Fin (n+1), airyBridgeSameComponent (k^(-(1/3:ℝ)-γ/4)) z.1 r l u →
      ((u.val-l.val+1:ℕ):ℝ) ≤ k^(γ/12)) :
    airyCloseBridgeKernel n m hT (k^(-(1/3:ℝ)-γ/4)) z
      {f | ¬ bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (k^(-(1/3:ℝ)-γ/4)/2) (f r i)} ≤
        ENNReal.ofReal (k^(γ/12))*(4*ENNReal.ofReal (Real.exp (-(k^(γ/3))/64))) := by
  let δ := k^(-(1/3:ℝ)-γ/4)
  obtain ⟨d,e,⟨j,hj⟩,⟨l,u,hdu,hlu⟩,hAdj,hSep⟩ :=
    exists_airyBridgeComponent_enumeration δ z.1 r i
  have he := map_airyCloseBridgeKernel_component_eq_ordered hT δ z r e hAdj hSep hClose
  have hD : ((d+1:ℕ):ℝ) ≤ k^(γ/12) := by
    have hEq : u.val-l.val+1 = d+1 := by omega
    simpa only [hEq] using hSize l u hlu
  let A : Set (BrownianBridgeFamily (d+1)) :=
    {f | ¬ bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (δ/2) (f j)}
  have mA : MeasurableSet A := by
    change MeasurableSet ((fun f : BrownianBridgeFamily (d+1) ↦ f j) ⁻¹'
      {v | ¬ bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (δ/2) v})
    exact measurable_pi_apply j (isOpen_bridgeStaysInTube T _ _ _).measurableSet.compl
  have mF : Measurable (fun (f : AiryBridgeSlabs n m) j ↦ f r (e j)) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply (e j)).comp (measurable_pi_apply r)
  have hMeasure := congrArg (fun (μ : Measure (BrownianBridgeFamily (d+1))) ↦ μ A) he
  rw [Measure.map_apply mF mA] at hMeasure
  let p : BrownianBridgeBandParameters (d+1) 0 0 :=
    (z.1 r.castSucc ∘ e,z.1 r.succ ∘ e,Fin.elim0,Fin.elim0)
  have hBound := measure_orderedBridge_leaving_dv_tube_le d hk γ hT hMesh hD p
    (hp₀.comp_strictMono e.strictMono) (hp₁.comp_strictMono e.strictMono) j
  change (airyCloseBridgeKernel n m hT δ z)
    {f | ¬ bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (δ/2) (f r i)} ≤ _
  have hA : (fun (f : AiryBridgeSlabs n m) j ↦ f r (e j)) ⁻¹' A =
      {f | ¬ bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (δ/2) (f r i)} := by
    ext f
    simp [A,hj]
  rw [hA] at hMeasure
  rw [hMeasure]
  have hA' : A = {f | ¬ bridgeStaysInTube T (p.1 j) (p.2.1 j) (δ/2) (f j)} := by
    simp [A,p,hj]
  rw [hA']
  have hCast : ((d+1:ℕ):ℝ≥0∞) ≤ ENNReal.ofReal (k^(γ/12)) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hD
  exact hBound.trans (by gcongr)

/-- Conditional on pins with small components and valid cuts, the upper
part of the hybrid has the tube bound jointly on every slab. -/
theorem measure_airyHybridBridgeKernel_upper_dv_tube_le {n m : ℕ}
    {k : ℝ} (hk : 0 < k) (γ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hMesh : (T:ℝ) ≤ k^(-(2/3:ℝ)-γ))
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (z : AiryBridgeExterior n m) (hPins : ∀ j, StrictAnti (z.1 j))
    (hCut : ∀ (r : Fin m) (a : Fin n), a.succ = cut z r → ¬ airyBridgeCloseEdge (k^(-(1/3:ℝ)-γ/4)) z.1 r a)
    (hPos : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0)
    (hSize : ∀ r (l u : Fin (n+1)), airyBridgeSameComponent (k^(-(1/3:ℝ)-γ/4)) z.1 r l u →
      ((u.val-l.val+1:ℕ):ℝ) ≤ k^(γ/12)) :
    airyHybridBridgeKernel hT (k^(-(1/3:ℝ)-γ/4)) mc z
      {f | ¬ ∀ r i, i < cut z r →
        bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (k^(-(1/3:ℝ)-γ/4)/2) (f r i)} ≤
        ((m*(n+1):ℕ):ℝ≥0∞)*(ENNReal.ofReal (k^(γ/12))*
          (4*ENNReal.ofReal (Real.exp (-(k^(γ/3))/64)))) := by
  let δ := k^(-(1/3:ℝ)-γ/4)
  let μ := airyHybridBridgeKernel hT δ mc z
  let Q := ENNReal.ofReal (k^(γ/12))*(4*ENNReal.ofReal (Real.exp (-(k^(γ/3))/64)))
  have hClose : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ) ≠ 0 :=
    (measure_pos_of_superset (preimage_mono (airyBridgeFullEvent_subset_close n m T δ)) hPos).ne'
  have hHybrid : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0 :=
    (measure_pos_of_superset (preimage_mono (airyBridgeFullEvent_subset_hybrid T δ cut)) hPos).ne'
  have hRead := map_airyHybridBridgeKernel_upper_eq_close hT δ mc z hCut hClose hHybrid
  let E (j : Fin m × Fin (n+1)) : Set (AiryBridgeSlabs n m) :=
    {f | j.2 < cut z j.1 ∧ ¬ bridgeStaysInTube T (z.1 j.1.castSucc j.2)
      (z.1 j.1.succ j.2) (δ/2) (f j.1 j.2)}
  have he (j : Fin m × Fin (n+1)) : μ (E j) ≤ Q := by
    obtain ⟨r,i⟩ := j
    by_cases hi : i < cut z r
    · let i' : Fin (cut z r).val := ⟨i.val,hi⟩
      let A : Set (∀ s : Fin m, Fin (cut z s).val → C(ℝ≥0,ℝ)) :=
        {f | ¬ bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (δ/2) (f r i')}
      have mA : MeasurableSet A := by
        change MeasurableSet ((fun (f : ∀ s : Fin m, Fin (cut z s).val → C(ℝ≥0,ℝ)) ↦ f r i') ⁻¹'
          {v | ¬ bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (δ/2) v})
        exact ((measurable_pi_apply i').comp (measurable_pi_apply r))
          (isOpen_bridgeStaysInTube T _ _ _).measurableSet.compl
      have hr := congrArg (fun (ρ : Measure (∀ s : Fin m, Fin (cut z s).val → C(ℝ≥0,ℝ))) ↦ ρ A) hRead
      rw [Measure.map_apply (measurable_airyBridgeUpperReadout _) mA,
        Measure.map_apply (measurable_airyBridgeUpperReadout _) mA] at hr
      have he' : airyBridgeUpperReadout (cut z) ⁻¹' A = E (r,i) := by
        ext p
        have hIndex : Fin.castLE (Nat.le_of_lt (cut z r).isLt) i' = i := Fin.ext rfl
        simp only [A,E,mem_preimage,mem_ofPred_eq,airyBridgeUpperReadout,hIndex,hi,true_and]
      rw [he'] at hr
      change (airyHybridBridgeKernel hT δ mc z) (E (r,i)) ≤ Q
      rw [hr]
      simpa only [E,hi,true_and,mem_ofPred_eq] using
        measure_airyCloseBridgeKernel_dv_tube_le hk γ hT hMesh z r i
          (hPins _) (hPins _) hClose (hSize r)
    · rw [show E (r,i) = ∅ from by ext p; simp [E,hi],measure_empty]
      exact zero_le
  have hUnion : {f : AiryBridgeSlabs n m | ¬ ∀ r i, i < cut z r →
      bridgeStaysInTube T (z.1 r.castSucc i) (z.1 r.succ i) (δ/2) (f r i)} = ⋃ j, E j := by
    ext f
    simp only [mem_iUnion,mem_ofPred_eq,E,not_forall,Prod.exists,exists_prop]
  change μ _ ≤ ((m*(n+1):ℕ):ℝ≥0∞)*Q
  rw [hUnion]
  calc
    _ ≤ ∑ j, μ (E j) := measure_iUnion_fintype_le μ E
    _ ≤ ∑ _ : Fin m × Fin (n+1), Q := Finset.sum_le_sum (fun j _ ↦ he j)
    _ = _ := by simp

/-- An upper tube fails somewhere above the cut. -/
@[expose] def airyBridgeUpperTubeFailure {n m : ℕ} (T : ℝ≥0) (w : ℝ)
    (cut : AiryBridgeExterior n m → Fin m → Fin (n+1)) : Set (AiryBridgeJoint n m) :=
  {p | ¬ ∀ r i, i < cut p.1 r →
    bridgeStaysInTube T (p.1.1 r.castSucc i) (p.1.1 r.succ i) w (p.2 r i)}

theorem measurableSet_airyBridgeUpperTubeFailure {n m : ℕ} (T : ℝ≥0) (w : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut) :
    MeasurableSet (airyBridgeUpperTubeFailure T w cut) := by
  have hK : IsCompact (Iic T) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  let slope : C(ℝ≥0,ℝ) := ⟨fun s ↦ (s:ℝ)/(T:ℝ),NNReal.continuous_coe.div_const _⟩
  let E (r : Fin m) (i : Fin (n+1)) : Set (AiryBridgeJoint n m) :=
    {p | i < cut p.1 r ∧ ¬ bridgeStaysInTube T (p.1.1 r.castSucc i) (p.1.1 r.succ i) w (p.2 r i)}
  have he : airyBridgeUpperTubeFailure T w cut = ⋃ r, ⋃ i, E r i := by
    ext p
    simp only [airyBridgeUpperTubeFailure,E,mem_ofPred_eq,mem_iUnion,not_forall,exists_prop]
  rw [he]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun i ↦ ?_
  let x (p : AiryBridgeJoint n m) := p.1.1 r.castSucc i
  let y (p : AiryBridgeJoint n m) := p.1.1 r.succ i
  let Z (p : AiryBridgeJoint n m) := p.2 r i-(ContinuousMap.const _ (x p)+(y p-x p) • slope)
  have cx : Continuous x := (continuous_apply i).comp ((continuous_apply r.castSucc).comp continuous_fst.fst)
  have cy : Continuous y := (continuous_apply i).comp ((continuous_apply r.succ).comp continuous_fst.fst)
  have cf : Continuous (fun p : AiryBridgeJoint n m ↦ p.2 r i) :=
    (continuous_apply i).comp ((continuous_apply r).comp continuous_snd)
  have cP : Continuous (fun p ↦ ContinuousMap.const ℝ≥0 (x p)+(y p-x p) • slope) :=
    (ContinuousMap.continuous_const'.comp cx).add ((cy.sub cx).smul continuous_const)
  have cZ : Continuous Z := cf.sub cP
  have hZ : {p : AiryBridgeJoint n m |
      bridgeStaysInTube T (x p) (y p) w (p.2 r i)} =
      Z ⁻¹' {f : C(ℝ≥0,ℝ) | MapsTo f (Iic T) (Ioo (-w) w)} := by
    ext p
    change (∀ s ≤ T, |p.2 r i s-bridgePinLine T (x p) (y p) s| < w) ↔
      ∀ s ∈ Iic T, Z p s ∈ Ioo (-w) w
    have hLine (s : ℝ≥0) : Z p s = p.2 r i s-bridgePinLine T (x p) (y p) s := by
      simp only [Z,bridgePinLine,sub_apply,add_apply,ContinuousMap.const_apply,smul_apply,smul_eq_mul,
        slope,ContinuousMap.coe_mk]
      ring
    simp only [hLine,mem_Iic,mem_Ioo,abs_lt]
  have mTube : MeasurableSet {p : AiryBridgeJoint n m |
      bridgeStaysInTube T (x p) (y p) w (p.2 r i)} := by
    rw [hZ]
    exact ((ContinuousMap.isOpen_setOfPred_mapsTo (Y := ℝ) hK (isOpen_Ioo (a := -w) (b := w))).preimage
      cZ).measurableSet
  exact (measurableSet_lt measurable_const (((measurable_pi_apply r).comp mc).comp measurable_fst)).inter
    mTube.compl

/-- Averaging over the exterior charges its exceptional event separately
from the conditional upper bridge error. -/
theorem measure_airyHybridBridgeKernel_upper_dv_tube_average_le {n m : ℕ}
    {k : ℝ} (hk : 0 < k) (γ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hMesh : (T:ℝ) ≤ k^(-(2/3:ℝ)-γ))
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (ν : Measure (AiryBridgeExterior n m)) [IsProbabilityMeasure ν]
    (hPins : ∀ᵐ z ∂ν, ∀ j, StrictAnti (z.1 j))
    (hPos : ∀ᵐ z ∂ν, airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0)
    {B : Set (AiryBridgeExterior n m)} (mB : MeasurableSet B)
    (hCut : ∀ᵐ z ∂ν, z ∉ B → ∀ (r : Fin m) (a : Fin n), a.succ = cut z r →
      ¬ airyBridgeCloseEdge (k^(-(1/3:ℝ)-γ/4)) z.1 r a)
    (hSize : ∀ᵐ z ∂ν, z ∉ B → ∀ r (l u : Fin (n+1)),
      airyBridgeSameComponent (k^(-(1/3:ℝ)-γ/4)) z.1 r l u → ((u.val-l.val+1:ℕ):ℝ) ≤ k^(γ/12)) :
    (ν ⊗ₘ airyHybridBridgeKernel hT (k^(-(1/3:ℝ)-γ/4)) mc)
        (airyBridgeUpperTubeFailure T (k^(-(1/3:ℝ)-γ/4)/2) cut) ≤
      ν B + ((m*(n+1):ℕ):ℝ≥0∞)*(ENNReal.ofReal (k^(γ/12))*
        (4*ENNReal.ofReal (Real.exp (-(k^(γ/3))/64)))) := by
  let δ := k^(-(1/3:ℝ)-γ/4)
  let K := airyHybridBridgeKernel hT δ mc
  let A := airyBridgeUpperTubeFailure T (δ/2) cut
  let q := ((m*(n+1):ℕ):ℝ≥0∞)*(ENNReal.ofReal (k^(γ/12))*(4*ENNReal.ofReal (Real.exp (-(k^(γ/3))/64))))
  have hPoint : ∀ᵐ z ∂ν, K z (Prod.mk z ⁻¹' A) ≤ B.indicator 1 z + q := by
    filter_upwards [hPins,hPos,hCut,hSize] with z hPins hPos hCut hSize
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz,Pi.one_apply]
      exact (prob_le_one : K z (Prod.mk z ⁻¹' A) ≤ 1).trans le_self_add
    · rw [indicator_of_notMem hz,zero_add]
      exact measure_airyHybridBridgeKernel_upper_dv_tube_le hk γ hT hMesh mc z hPins (hCut hz) hPos (hSize hz)
  change (ν ⊗ₘ K) A ≤ ν B+q
  rw [Measure.compProd_apply (measurableSet_airyBridgeUpperTubeFailure T (δ/2) mc)]
  refine (lintegral_mono_ae hPoint).trans_eq ?_
  rw [lintegral_add_right _ measurable_const]
  simp [lintegral_indicator_one mB]

end HalfSpaceKPZ.Polymer

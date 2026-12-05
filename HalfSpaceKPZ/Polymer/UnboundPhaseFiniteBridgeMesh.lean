module

public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteBridgeLimit
public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteGridParameters

/-! # The free bridge on the rounded unbound mesh -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private noncomputable def unboundBridgeCommonShift (N : ℕ) (t : ℝ) : ℝ :=
  (⌊t*N/2⌋₊+1:ℕ)*log N+log 2+t/24

private noncomputable def unboundBridgeGridAffine (N : ℕ) (t x y : ℝ) : ℝ :=
  x^2/2+x*unboundEvenMeshCoordinate N t x y

private theorem unboundLatticeHeightAffine_at_evenMesh (N : ℕ) (t x y u : ℝ) :
    unboundLatticeHeightAffine N t x (unboundEvenMeshOffset N t x y) u =
      (u+unboundBridgeCommonShift N t)/(t^(1/3:ℝ))+unboundBridgeGridAffine N t x y := by
  rw [unboundLatticeHeightAffine_even _ _ _ _ _ (unboundEvenMeshOffset_mod_two _ _ _ _)]
  unfold unboundBridgeCommonShift unboundBridgeGridAffine unboundEvenMeshCoordinate unboundEvenMeshOffset
  ring

private theorem tendsto_freeLogGammaMesh_mul_unboundEvenMeshOffset {t : ℝ} (ht : 0 < t)
    {x y : ℝ} (hxy : 0 ≤ x+y) :
    Tendsto (fun N ↦ freeLogGammaMesh N*(unboundEvenMeshOffset N t x y:ℝ)) atTop
      (𝓝 ((t^(1/3:ℝ))^2*(x+y))) := by
  let p := t^(1/3:ℝ)
  have hp : p ≠ 0 := (rpow_pos_of_pos ht _).ne'
  have h := ((tendsto_unboundEvenMeshCoordinate ht hxy).const_add x).const_mul (p^2)
  have hN : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  refine h.congr' ?_
  filter_upwards [hN] with N hN
  have hS : (1:ℝ) ≤ √(N:ℝ) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by exact_mod_cast hN)
  change p^2*(x+((sqrt (N:ℝ))⁻¹*(unboundEvenMeshOffset N t x y:ℝ)/p^2-x)) = _
  rw [add_comm x,sub_add_cancel,mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hp),freeLogGammaMesh,max_eq_right hS]

private theorem eventually_freeLogGammaShape_eq_latticeTheta :
    ∀ᶠ N : ℕ in atTop, freeLogGammaShape N = latticeTheta N := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hS : (1:ℝ) ≤ √(N:ℝ) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by exact_mod_cast hN)
  exact max_eq_right (by linarith)

/-- Moving normalized endpoints and the rounded mesh produce the Brownian
bridge with the stated normalized endpoints at the original grid labels. -/
theorem exists_tendsto_unboundFreeBridgeGrid {t x r y : ℝ}
    (ht : 1 ≤ t) (hx : 0 < x) (hr : r ≤ 1/6) (hy : 1 ≤ y)
    {m : ℕ} (left : Fin m → ℝ) (hLeft : ∀ i, 0 < left i ∧ left i ≤ r) :
    ∃ P : ℕ → ℝ × ℝ → ProbabilityMeasure (Fin m → ℝ),
      (∀ (U : ℕ → ℝ × ℝ) (A B : ℝ), Tendsto U atTop (𝓝 (A,B)) →
        Tendsto (fun N ↦ P N (U N)) atTop (𝓝 (brownianPathLaw.toProbabilityMeasure.map
          (fun f i ↦ brownianBridgePath y.toNNReal A B f (left i).toNNReal)))) ∧
      ∀ᶠ N : ℕ in atTop,
        let a := unboundEvenMeshOffset N t x 0
        let b := unboundEvenMeshOffset N t x y
        let L (i : Fin m) := unboundEvenMeshOffset N t x (left i)
        let F := unboundLatticeHeightAffine N t x
        ∀ (hL : ∀ i, a < L i ∧ L i < b) (u v K : ℝ),
          (P N (F a u,F b v) : Measure (Fin m → ℝ)) {z | ∀ i, K < z i} ≤
            zigzagPinnedPrefixLaw (latticeTheta N) u v a (b-a-1) 0 (halfSpacePinnedGridEvent a b L hL F K) := by
  let p := (t^(1/3:ℝ)).toNNReal
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hp' : 0 < t^(1/3:ℝ) := rpow_pos_of_pos ht' _
  have hpR : (p:ℝ) = t^(1/3:ℝ) := Real.coe_toNNReal _ hp'.le
  have hp : 0 < p := by exact_mod_cast hpR.symm ▸ hp'
  have hy' : 0 < y := zero_lt_one.trans_le hy
  let a (N : ℕ) := unboundEvenMeshOffset N t x 0
  let b (N : ℕ) := unboundEvenMeshOffset N t x y
  let L (N : ℕ) (i : Fin m) := unboundEvenMeshOffset N t x (left i)
  let q (N : ℕ) := max 1 (b N-a N-1)
  have hq (N : ℕ) : 0 < q N := zero_lt_one.trans_le (le_max_left _ _)
  let j (N : ℕ) (i : Fin m) : Fin (q N+2) :=
    if hj : L N i-a N < q N+2 then ⟨L N i-a N,hj⟩ else 0
  let D (N : ℕ) := unboundBridgeGridAffine N t x
  let H (N : ℕ) (y U : ℝ) := (p:ℝ)*(U-D N y)
  let P (N : ℕ) (U : ℝ × ℝ) : ProbabilityMeasure (Fin m → ℝ) :=
    (pinnedFreeGammaPathLaw N (q N) (hq N) true (H N 0 U.1) (H N y U.2)).map
      (fun f i ↦ f (freeGammaBridgeVertexFraction (q N) (j N i))/(p:ℝ)+D N (left i))
  have hLlt (i : Fin m) : left i < y := by linarith [(hLeft i).2]
  have hGeo : ∀ᶠ N : ℕ in atTop, a N < b N ∧ q N = b N-a N-1 ∧ a N+q N+1 = b N ∧
      (q N+1)%2=0 ∧ ∀ i, a N < L N i ∧ L N i < b N ∧ (j N i).val = L N i-a N := by
    have h₁ := eventually_unboundEvenMeshOffset_lt ht' (by simpa using hx.le) (by linarith) hy'
    have h₂ (i : Fin m) : ∀ᶠ N : ℕ in atTop, a N < L N i ∧ L N i < b N :=
      (eventually_unboundEvenMeshOffset_lt ht' (by simpa using hx.le) (by linarith [(hLeft i).1]) (hLeft i).1).and
        (eventually_unboundEvenMeshOffset_lt ht' (by linarith [(hLeft i).1]) (by linarith) (hLlt i))
    filter_upwards [h₁,eventually_all.mpr h₂] with N h₁ h₂
    change a N < b N at h₁
    have ha := unboundEvenMeshOffset_mod_two N t x 0
    have hb := unboundEvenMeshOffset_mod_two N t x y
    change a N%2=0 at ha
    change b N%2=0 at hb
    have hQ : q N = b N-a N-1 := max_eq_right (by omega)
    have he : a N+q N+1=b N := by omega
    refine ⟨h₁,hQ,he,by omega,fun i ↦ ⟨(h₂ i).1,(h₂ i).2,?_⟩⟩
    simp only [j,dite_eq_left (show L N i-a N < q N+2 by have := (h₂ i).2; omega)]
  have hA := tendsto_freeLogGammaMesh_mul_unboundEvenMeshOffset ht' (x := x) (y := 0) (by simpa using hx.le)
  have hB := tendsto_freeLogGammaMesh_mul_unboundEvenMeshOffset ht' (x := x) (y := y) (by linarith)
  have hLen : Tendsto (fun N ↦ freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 (↑(p^2*y.toNNReal):ℝ)) := by
    have h := hB.sub hA
    change Tendsto (fun N ↦ freeLogGammaMesh N*(b N:ℝ)-freeLogGammaMesh N*(a N:ℝ)) atTop _ at h
    rw [NNReal.coe_mul,NNReal.coe_pow,hpR,Real.coe_toNNReal _ hy'.le,
      show (t^(1/3:ℝ))^2*y = (t^(1/3:ℝ))^2*(x+y)-(t^(1/3:ℝ))^2*(x+0) by ring]
    refine h.congr' ?_
    filter_upwards [hGeo] with N hN
    have he : q N+1=b N-a N := by omega
    rw [he,Nat.cast_sub hN.1.le]
    ring
  have hJ (i : Fin m) : Tendsto (fun N ↦ freeLogGammaMesh N*(j N i).val) atTop
      (𝓝 (↑(p^2*(left i).toNNReal):ℝ)) := by
    have hL := tendsto_freeLogGammaMesh_mul_unboundEvenMeshOffset ht' (x := x) (y := left i) (by linarith [(hLeft i).1])
    have h := hL.sub hA
    change Tendsto (fun N ↦ freeLogGammaMesh N*(L N i:ℝ)-freeLogGammaMesh N*(a N:ℝ)) atTop _ at h
    rw [NNReal.coe_mul,NNReal.coe_pow,hpR,Real.coe_toNNReal _ (hLeft i).1.le,
      show (t^(1/3:ℝ))^2*left i = (t^(1/3:ℝ))^2*(x+left i)-(t^(1/3:ℝ))^2*(x+0) by ring]
    refine h.congr' ?_
    filter_upwards [hGeo] with N hN
    rw [(hN.2.2.2.2 i).2.2,Nat.cast_sub (hN.2.2.2.2 i).1.le]
    ring
  have hD (z : ℝ) (hz : 0 ≤ x+z) : Tendsto (fun N ↦ D N z) atTop (𝓝 (x^2/2+x*z)) :=
    ((tendsto_unboundEvenMeshCoordinate ht' hz).const_mul x).const_add _
  refine ⟨P,?_,?_⟩
  · intro U A B hU
    have hα := ((continuous_fst.tendsto (A,B)).comp hU).sub (hD 0 (by simpa using hx.le)) |>.const_mul (p:ℝ)
    have hβ := ((continuous_snd.tendsto (A,B)).comp hU).sub (hD y (by linarith)) |>.const_mul (p:ℝ)
    have h := tendsto_pinnedFreeGammaPathLaw_scaledVertices p y.toNNReal hp
      (Real.toNNReal_pos.mpr hy') q hq hLen (fun N ↦ H N 0 (U N).1) (fun N ↦ H N y (U N).2)
      _ _ (x^2/2) x hα hβ j (fun i ↦ (left i).toNNReal)
      (fun i ↦ (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hLeft i).1.le).2 (hLlt i)) hJ
      (fun N i ↦ D N (left i))
      (fun i ↦ by rw [Real.coe_toNNReal _ (hLeft i).1.le]; exact hD _ (by linarith [(hLeft i).1]))
    have hp₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hAeq : (p:ℝ)*(A-(x^2/2+x*0))/(p:ℝ)+x^2/2 = A := by
      rw [mul_div_cancel_left₀ _ hp₀]
      ring
    have hBeq : (p:ℝ)*(B-(x^2/2+x*y))/(p:ℝ)+x^2/2+x*(y.toNNReal:ℝ) = B := by
      rw [mul_div_cancel_left₀ _ hp₀,Real.coe_toNNReal _ hy'.le]
      ring
    simpa only [P,hAeq,hBeq] using h
  · filter_upwards [hGeo,eventually_freeLogGammaShape_eq_latticeTheta] with N hN hθ
    intro _ _ _ _ hL u v K
    let F := unboundLatticeHeightAffine N t x
    let q₀ := b N-a N-1
    have hq₀ : 0 < q₀ := by simpa only [hN.2.1] using hq N
    let k (i : Fin m) := halfSpacePinnedGridIndex (a N) (b N) (L N) hL i
    let j₀ (i : Fin m) : Fin (q₀+2) := (k i).succ.castSucc
    let C := unboundBridgeCommonShift N t
    have hF₀ (s w : ℝ) : H N s (F (unboundEvenMeshOffset N t x s) w) = w+C := by
      dsimp only [F]
      rw [unboundLatticeHeightAffine_at_evenMesh]
      change (p:ℝ)*((w+C)/(t^(1/3:ℝ))+D N s-D N s) = w+C
      rw [add_sub_cancel_right,hpR,mul_div_cancel₀ _ hp'.ne']
    let g (w : Fin m → ℝ) (i : Fin m) := w i/(p:ℝ)+D N (left i)
    let G : Set (Fin m → ℝ) := {w | ∀ i, K < w i}
    have mG : MeasurableSet G := by
      rw [show G = ⋂ i, {w : Fin m → ℝ | K < w i} by ext w; simp [G]]
      exact MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const (measurable_pi_apply _)
    have hg : Measurable g := Measurable.of_eval fun _ ↦ ((measurable_pi_apply _).div_const _).add_const _
    have hVertex (i : Fin m) :
        (j N i).val = (j₀ i).val := by
      rw [(hN.2.2.2.2 i).2.2]
      change L N i-a N = L N i-a N-1+1
      have hh : a N < L N i := (hL i).1
      omega
    have hPq :
        P N (F (a N) u,F (b N) v) =
          ((pinnedFreeGammaPathLaw N q₀ hq₀ true (u+C) (v+C)).map
            (fun f i ↦ f (freeGammaBridgeVertexFraction q₀ (j₀ i)))).map g := by
      have hf (n : ℕ) (v : Fin m → Fin (n+2)) :
          Measurable (fun (f : UnitIntervalRealPath) i ↦ f (freeGammaBridgeVertexFraction n (v i))) :=
        Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
      have hEnd₁ : H N 0 (F (a N) u) = u+C := hF₀ 0 u
      have hEnd₂ : H N y (F (b N) v) = v+C := hF₀ y v
      have hEqQ : q N = q₀ := hN.2.1
      change (pinnedFreeGammaPathLaw N (q N) (hq N) true (H N 0 (F (a N) u)) (H N y (F (b N) v))).map
        (fun f i ↦ f (freeGammaBridgeVertexFraction (q N) (j N i))/(p:ℝ)+D N (left i)) = _
      rw [hEnd₁,hEnd₂]
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hg (hf q₀ j₀)]
      have hjEq (i : Fin m) : freeGammaBridgeVertexFraction (q N) (j N i) = freeGammaBridgeVertexFraction q₀ (j₀ i) := by
        apply Subtype.ext
        change ((j N i).val:ℝ)/(q N+1:ℕ) = ((j₀ i).val:ℝ)/(q₀+1:ℕ)
        rw [hVertex,hEqQ]
      have eqPath := congrArg (fun z : ProbabilityMeasure UnitIntervalRealPath ↦ (z : Measure UnitIntervalRealPath))
        (show pinnedFreeGammaPathLaw N (q N) (hq N) true (u+C) (v+C) =
          pinnedFreeGammaPathLaw N q₀ hq₀ true (u+C) (v+C) by simp only [hEqQ])
      rw [eqPath]
      simp only [Function.comp_def,g,hjEq]
    rw [hPq,ProbabilityMeasure.toMeasure_map,coe_map_pinnedFreeGammaPathLaw_vertices,hθ]
    have hm2 : (q₀+1)%2=0 := by simpa only [hN.2.1] using hN.2.2.2.1
    have hShift := map_zigzagCenterPositions_zigzagPinnedPrefixLaw
      (show 0 < latticeTheta N by unfold latticeTheta; positivity) u v C (a N) q₀
      (unboundEvenMeshOffset_mod_two N t x 0) hm2
    rw [show (v+C)-(u+C)=v-u by ring,←hShift]
    let V (z : Fin q₀ → ℝ) (i : Fin m) :=
      freeGammaBridgeVertices (u+C) (v+C) z (j₀ i)
    have hV (z : Fin q₀ → ℝ) (i : Fin m) : V z i = z (k i) := by
      change freeGammaBridgeVertices (u+C) (v+C) z (k i).succ.castSucc = _
      rw [freeGammaBridgeVertices_castSucc,Fin.cons_succ]
    have mV : Measurable V := Measurable.of_eval fun i ↦ by
      simpa only [hV] using (measurable_pi_apply (k i) : Measurable (fun z : Fin q₀ → ℝ ↦ z (k i)))
    change (((zigzagPinnedPrefixLaw (latticeTheta N) u v (a N) q₀ 0).map
      (zigzagCenterPositions (latticeTheta N) C q₀)).map V).map g G ≤ _
    have mZ := (measurePreserving_zigzagCenterPositions (latticeTheta N) C q₀).measurable
    rw [Measure.map_map hg mV,Measure.map_map (hg.comp mV) mZ,Measure.map_apply ((hg.comp mV).comp mZ) mG]
    apply measure_mono
    intro z hz i
    have hEven : ((k i).val+1)%2=0 := by
      have hA₂ := unboundEvenMeshOffset_mod_two N t x 0
      have hL₂ := unboundEvenMeshOffset_mod_two N t x (left i)
      change a N%2=0 at hA₂
      change L N i%2=0 at hL₂
      change (L N i-a N-1+1)%2=0
      have hh : a N < L N i := (hL i).1
      omega
    have hi : K < g (V (zigzagCenterPositions (latticeTheta N) C q₀ z)) i := hz i
    change K ≤ unboundLatticeHeightAffine N t x (unboundEvenMeshOffset N t x (left i)) (z (k i))
    rw [unboundLatticeHeightAffine_at_evenMesh]
    simpa only [g,hV,zigzagCenterPositions_apply,hEven,ite_true,sub_zero,hpR,D] using hi.le

/-- The exact uniform half-probability input for exterior endpoints
in the finite Gibbs comparison. -/
theorem unboundEvenMeshFreeBridgeComparison : UnboundEvenMeshFreeBridgeComparison := by
  intro t x r K ht hx hr₀ hr hK M m left hLeft y hy
  obtain ⟨P,hLim,hEvent⟩ := exists_tendsto_unboundFreeBridgeGrid ht hx hr hy.1 left hLeft
  let Q (u : ℝ × ℝ) := brownianPathLaw.toProbabilityMeasure.map
    (fun f i ↦ brownianBridgePath y.toNNReal u.1 u.2 f (left i).toNNReal)
  let S := Icc (2*K) M ×ˢ Icc (-K) M
  let G : Set (Fin m → ℝ) := {z | ∀ i, K < z i}
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hG : IsOpen G := by
    rw [show G = ⋂ i, {z : Fin m → ℝ | K < z i} by ext z; simp [G]]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (continuous_apply _)
  have hYY : 0 ≤ y := zero_le_one.trans hy.1
  have hR : r.toNNReal ≤ 1/6 := by
    change (r.toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ hr₀]
    exact hr
  have hY₁ : 1 ≤ y.toNNReal := by
    change (1:ℝ) ≤ (y.toNNReal:ℝ)
    rw [Real.coe_toNNReal _ hYY]
    exact hy.1
  have hY₂ : y.toNNReal ≤ 1+r.toNNReal := by
    change (y.toNNReal:ℝ) ≤ 1+(r.toNNReal:ℝ)
    rw [Real.coe_toNNReal _ hYY,Real.coe_toNNReal _ hr₀]
    exact hy.2
  have hL (i : Fin m) : (left i).toNNReal ≤ r.toNNReal := Real.toNNReal_mono (hLeft i).2
  have hBrown (u : ℝ × ℝ) (hu : u ∈ S) : (3/5:ℝ≥0∞) ≤ (Q u : Measure _) G := by
    let f (v : C(ℝ≥0,ℝ)) (i : Fin m) := brownianBridgePath y.toNNReal u.1 u.2 v (left i).toNNReal
    have mf : Measurable f := Measurable.of_eval fun _ ↦
      (ContinuousMap.measurable_eval _).comp (measurable_brownianBridgePath _ _ _)
    change (3/5:ℝ≥0∞) ≤ (brownianPathLaw.map f) G
    rw [Measure.map_apply mf hG.measurableSet]
    exact three_fifths_le_measure_brownianBridgePath_strict_grid hR hY₁ hY₂ hK
      ((show 2*K-1/16 ≤ 2*K by linarith).trans hu.1.1) hu.2.1 _ hL
  have hc : (1/2:ℝ≥0∞) < 3/5 := by
    have h₁ : ENNReal.ofReal (1/2) = 1/2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    have h₂ : ENNReal.ofReal (3/5) = 3/5 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<5)]
      norm_num
    rw [← h₁,← h₂]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<3/5)).2 (by norm_num)
  have hUniform := eventually_uniform_open_probability_le_of_subseq hS P Q hG hc hBrown (by
    intro s hs U _ u _ hU
    obtain ⟨V,hV,hVlim⟩ := exists_tendsto_extension_of_strictMono hs hU
    have h := (hLim V u.1 u.2 (by simpa using hVlim)).comp hs.tendsto_atTop
    change Tendsto (fun n ↦ P (s n) ((V ∘ s) n)) atTop (𝓝 (Q u)) at h
    simpa only [hV] using h)
  filter_upwards [hEvent,hUniform] with N hEvent hUniform
  intro a b L F hL₀ u v hu hMu hv hMv
  exact (hUniform (F a u,F b v) ⟨⟨hu.le,hMu.le⟩,⟨hv.le,hMv.le⟩⟩).trans (hEvent hL₀ u v K)

end HalfSpaceKPZ.Polymer

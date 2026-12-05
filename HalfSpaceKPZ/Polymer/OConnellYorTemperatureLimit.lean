module

public import HalfSpaceKPZ.Polymer.OConnellYorPartition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The finite zero-temperature limit of an O'Connell–Yor partition -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyJumpSimplex_nonempty (k : ℕ) {s t : ℝ} (hst : s < t) :
    (oyJumpSimplex k s t).Nonempty := by
  let a := (t-s)/((k:ℝ)+1)
  let u (i : Fin k) := s+a*((i.val:ℝ)+1)
  have ha : 0 < a := div_pos (sub_pos.mpr hst) (by positivity)
  have he : a*((k:ℝ)+1) = t-s := div_mul_cancel₀ _ (by positivity)
  refine ⟨u,?_,?_⟩
  · intro i j hij
    have hij' : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast hij
    exact add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hij' le_rfl) ha)
  · intro i
    have hi : (i.val:ℝ) < (k:ℝ) := by exact_mod_cast i.isLt
    change s < s+a*((i.val:ℝ)+1) ∧ s+a*((i.val:ℝ)+1) < t
    constructor
    · linarith [mul_pos ha (show 0 < (i.val:ℝ)+1 by positivity)]
    · linarith [mul_lt_mul_of_pos_left (add_lt_add_right hi 1) ha]

/-- The strict internal simplex approximates the closed paths that may
have several jumps at the same time. -/
theorem lineEnsembleJumpTimes_mem_closure_oyPathTimes {k : ℕ} {s t : ℝ} (hst : s < t)
    {p : Fin (k+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes k s t) :
    p ∈ closure (oyPathTimes s t '' oyJumpSimplex k s t) := by
  let v (i : Fin k) := p i.castSucc.succ
  have hReconstruct : oyPathTimes s t v = p := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hp.2.1.symm
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · change (Fin.snoc (α := fun _ ↦ ℝ) v t) (Fin.last k) = p (Fin.last k).succ
        rw [Fin.snoc_last,Fin.succ_last]
        exact hp.2.2.symm
      · change (Fin.snoc (α := fun _ ↦ ℝ) v t) j.castSucc = p j.castSucc.succ
        rw [Fin.snoc_castSucc]
  have hv : Monotone v := hp.1.comp ((Fin.strictMono_succ.monotone).comp Fin.strictMono_castSucc.monotone)
  have hvt (i : Fin k) : v i ∈ Icc s t :=
    ⟨hp.2.1 ▸ hp.1 (Fin.zero_le _),hp.2.2 ▸ hp.1 (Fin.le_last _)⟩
  obtain ⟨u,hu⟩ := oyJumpSimplex_nonempty k hst
  let g (θ : ℝ) (i : Fin k) := (1-θ)*v i+θ*u i
  have hg : Continuous g := continuous_pi fun i ↦ by unfold g; fun_prop
  have hmid {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) : g θ ∈ oyJumpSimplex k s t := by
    have hθ₁ : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2.le
    refine ⟨?_,?_⟩
    · intro i j hij
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hv hij.le) hθ₁)
        (mul_lt_mul_of_pos_left (hu.1 hij) hθ.1)
    · intro i
      have hlo₀ := mul_le_mul_of_nonneg_left (hvt i).1 hθ₁
      have hlo₁ := mul_lt_mul_of_pos_left (hu.2 i).1 hθ.1
      have hhi₀ := mul_le_mul_of_nonneg_left (hvt i).2 hθ₁
      have hhi₁ := mul_lt_mul_of_pos_left (hu.2 i).2 hθ.1
      change s < (1-θ)*v i+θ*u i ∧ (1-θ)*v i+θ*u i < t
      constructor <;> linarith
  let G (θ : ℝ) := oyPathTimes s t (g θ)
  have hG : Continuous G := (continuous_oyPathTimes s t).comp hg
  have h0 : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have hG0 : G 0 = p := by
    have hh : g 0 = v := by funext i; simp [g]
    unfold G
    rw [hh,hReconstruct]
  rw [← hG0]
  exact map_mem_closure hG h0 (fun θ hθ ↦ ⟨g θ,hmid hθ,rfl⟩)

private theorem exists_near_max_oyPath {k : ℕ} (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {s t ε : ℝ} (hst : s < t) (hε : 0 < ε) :
    ∃ u ∈ oyJumpSimplex k s t,
      lineEnsembleLastPassage f base k s t-ε < lineEnsemblePathWeight f base k (oyPathTimes s t u) := by
  obtain ⟨p,hp,hP,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst.le
  have hc : Continuous (lineEnsemblePathWeight f base k) :=
    (continuous_lineEnsemblePathWeight base k).comp (continuous_const.prodMk continuous_id)
  let O := {v | lineEnsembleLastPassage f base k s t-ε < lineEnsemblePathWeight f base k v}
  have hO : IsOpen O := isOpen_lt continuous_const hc
  have hpO : p ∈ O := by change _ < _; linarith
  have hcl := lineEnsembleJumpTimes_mem_closure_oyPathTimes hst hp
  obtain ⟨v,hvO,hv⟩ := (mem_closure_iff.mp hcl) O hO hpO
  obtain ⟨u,hu,rfl⟩ := hv
  exact ⟨u,hu,hvO⟩

theorem exists_lower_oyPartition {k : ℕ} (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {s t ε : ℝ} (hst : s < t) (hε : 0 < ε) :
    ∃ V > 0, ∀ β : ℝ, 0 ≤ β →
      V*exp (β*(lineEnsembleLastPassage f base k s t-ε)) ≤ oyPartition β f base k s t := by
  let W (u : Fin k → ℝ) := lineEnsemblePathWeight f base k (oyPathTimes s t u)
  let L := lineEnsembleLastPassage f base k s t-ε
  let U := oyJumpSimplex k s t ∩ {u | L < W u}
  have mW : Continuous W := (continuous_lineEnsemblePathWeight base k).comp
    (continuous_const.prodMk (continuous_oyPathTimes s t))
  have mU : IsOpen U := (isOpen_oyJumpSimplex k s t).inter (isOpen_lt continuous_const mW)
  obtain ⟨u,hu,hW⟩ := exists_near_max_oyPath f base hst hε
  have hU₀ : 0 < volume U := mU.measure_pos volume ⟨u,hu,hW⟩
  have hK := isCompact_univ_pi (fun _ : Fin k ↦ isCompact_Icc (a := s) (b := t))
  have hSub : U ⊆ pi univ (fun _ ↦ Icc s t) :=
    fun v hv i _ ↦ Ioo_subset_Icc_self (hv.1.2 i)
  have hUfin : volume U < ⊤ := (measure_mono hSub).trans_lt hK.measure_lt_top
  refine ⟨volume.real U,ENNReal.toReal_pos hU₀.ne' hUfin.ne,fun β hβ ↦ ?_⟩
  have hI := integrableOn_oyPartition β f base k s t
  calc
    _ = ∫ _ in U, exp (β*L) := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ v in U, exp (β*W v) := by
      exact setIntegral_mono_on (integrableOn_const hUfin.ne)
        (hI.mono_set inter_subset_left) mU.measurableSet
        (fun v hv ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2.le hβ))
    _ ≤ _ := setIntegral_mono_set hI (ae_of_all _ fun _ ↦ exp_nonneg _)
      (Eventually.of_forall inter_subset_left)

/-- For a fixed continuous line environment and strictly ordered time
endpoints, the scaled log partition tends to the last-passage value. -/
theorem tendsto_oyPartition_zeroTemperature {k : ℕ} (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {s t : ℝ} (hst : s < t) :
    Tendsto (fun β : ℝ ↦ log (oyPartition β f base k s t)/β) atTop
      (𝓝 (lineEnsembleLastPassage f base k s t)) := by
  let M := lineEnsembleLastPassage f base k s t
  let V := (t-s)^k/(k.factorial:ℝ)
  have hV : 0 < V := div_pos (pow_pos (sub_pos.mpr hst) k) (by exact_mod_cast Nat.factorial_pos k)
  have hCorr (c : ℝ) : Tendsto (fun β : ℝ ↦ c/β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul c
  change Tendsto _ atTop (𝓝 M)
  rw [tendsto_order]
  constructor
  · intro a ha
    let ε := (M-a)/2
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨C,hC,hLow⟩ := exists_lower_oyPartition f base hst hε
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_order.mp (hCorr (log C))).1 _ (show a-(M-ε) < 0 by unfold ε; linarith)] with β hβ hβC
    have hL := log_le_log (mul_pos hC (exp_pos _)) (hLow β hβ.le)
    rw [log_mul hC.ne' (exp_ne_zero _),log_exp] at hL
    apply (lt_div_iff₀ hβ).mpr
    apply lt_of_lt_of_le _ hL
    have hh := (lt_div_iff₀ hβ).mp hβC
    change (a-(M-ε))*β < log C at hh
    change a*β < log C+β*(M-ε)
    linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_order.mp (hCorr (log V))).2 _ (show 0 < b-M by linarith)] with β hβ hβV
    have hU := log_le_log (oyPartition_pos β f base k hst) (oyPartition_le_lastPassage hβ.le f base k hst)
    change log (oyPartition β f base k s t) ≤ log (V*exp (β*M)) at hU
    rw [log_mul hV.ne' (exp_ne_zero _),log_exp] at hU
    apply (div_lt_iff₀ hβ).mpr
    apply hU.trans_lt
    have hh := (div_lt_iff₀ hβ).mp hβV
    linarith

end HalfSpaceKPZ.Polymer

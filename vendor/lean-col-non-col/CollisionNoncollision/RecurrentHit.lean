module

public import CollisionNoncollision.RecurrentHitInvariant
public import CollisionNoncollision.RecurrentHitPast
public import CollisionNoncollision.ConditionalPathRestart

/-! Irreducible recurrent hitting for closed configuration targets. -/

@[expose] public section
namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

theorem ae_hitsAfterTime_eq_hits {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t)
    {K : Set Configuration} (hK : MeasurableSet (hits K)) :
    ∀ᵐ θ ∂(μ : Measure Configuration), hitsAfterTime K t =ᵐ[X.laws θ] hits K := by
  let : IsMarkovKernel X.laws := X.markov
  filter_upwards [ae_of_quasiEverywhere
    (quasiEverywhere_conditional_hitAfterTime_eq_integral hcl X t ht hK),
    ae_transition_hitProbability_toReal_eq hcl X t ht hK] with θ hθ hf
  have he := hθ univ MeasurableSet.univ
  simp only [univ_inter, Measure.restrict_univ] at he
  change (X.laws θ (hitsAfterTime K t)).toReal =
    transition X.laws t (fun γ => (hitProbability X K γ).toReal) θ at he
  rw [hf] at he
  have hm : X.laws θ (hitsAfterTime K t) = X.laws θ (hits K) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he
  have hAfter : MeasurableSet (hitsAfterTime K t) := by
    rw [← pathShift_preimage_hits K t]
    exact measurable_pathShift t hK
  exact ae_eq_of_subset_of_measure_ge
    (fun ω ⟨s, _, γ, hγ, he⟩ => (mem_hits_iff K ω).mpr ⟨s, γ, hγ, he.symm⟩)
    hm.ge hAfter.nullMeasurableSet (measure_ne_top _ _)

private theorem constant_eq_one_of_positive_hits {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (θ : Configuration) {K : Set Configuration}
    (hK : IsClosed K) (c : ℝ)
    (hAlive : ∀ᵐ ω ∂X.laws θ, ∀ t, ω.val t ≠ cemetery)
    (hValue : ∀ n : ℕ, ∀ᵐ ω ∂X.laws θ,
      onState (fun γ => (hitProbability X K γ).toReal) (ω.val (n + 1)) = c)
    (hFuture : ∀ n : ℕ, hitsAfterTime K (n + 1) =ᵐ[X.laws θ] hits K)
    (hCond : ∀ n : ℕ, ∀ (A : Set Path), MeasurableSet[pathFiltration (n + 1)] A →
      (X.laws θ (A ∩ hitsAfterTime K (n + 1))).toReal =
        ∫ ω in A, onState (fun γ => (hitProbability X K γ).toReal) (ω.val (n + 1)) ∂X.laws θ)
    (hPos : 0 < X.laws θ (hits K)) : c = 1 := by
  let : IsMarkovKernel X.laws := X.markov
  let E (n : ℕ) := livesThroughTime (n + 1) ∩ hitsByTime K (n + 1)
  have hE (n : ℕ) : MeasurableSet[pathFiltration (n + 1)] (E n) :=
    measurableSet_alive_hitsByTime_closed_past hK (n + 1)
  have hUnion : hits K =ᵐ[X.laws θ] ⋃ n, E n := by
    filter_upwards [hAlive] with ω hω
    apply propext
    constructor
    · intro hh
      obtain ⟨t, γ, hγ, he⟩ := (mem_hits_iff K ω).mp hh
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨n, hω _, t, hn.trans (le_add_of_nonneg_right zero_le_one), γ, hγ, he.symm⟩
    · intro hh
      obtain ⟨n, _, hh⟩ := mem_iUnion.mp hh
      exact hitsByTime_subset_hits K (n + 1) hh
  have hSome : ∃ n, X.laws θ (E n) ≠ 0 := by
    by_contra! hz
    have hu : X.laws θ (⋃ n, E n) = 0 := measure_iUnion_null hz
    exact hPos.ne' ((measure_congr hUnion).trans hu)
  obtain ⟨n, hn⟩ := hSome
  have hSub : E n ⊆ hits K := fun ω hω => hitsByTime_subset_hits K (n + 1) hω.2
  have hInter : E n ∩ hitsAfterTime K (n + 1) =ᵐ[X.laws θ] E n := by
    filter_upwards [hFuture n] with ω hω
    simp only [mem_inter_iff, hω]
    exact propext ⟨And.left, fun h => ⟨h, hSub h⟩⟩
  have he := hCond n (E n) (hE n)
  rw [measure_congr hInter] at he
  have hi : (∫ ω in E n,
      onState (fun γ => (hitProbability X K γ).toReal) (ω.val (n + 1)) ∂X.laws θ) =
      c * (X.laws θ (E n)).toReal := by
    rw [integral_congr_ae (ae_restrict_of_ae (hValue n)), integral_const]
    simp [Measure.real, smul_eq_mul, mul_comm]
  rw [hi] at he
  have hnReal : (X.laws θ (E n)).toReal ≠ 0 :=
    (ENNReal.toReal_ne_zero).mpr ⟨hn, measure_ne_top _ _⟩
  exact (mul_eq_right₀ hnReal).mp he.symm

/-- Irreducibility and the actual conditional restart give the recurrent
zero-one alternative for every closed target, including time zero. -/
theorem ae_hitProbability_zero_or_one_of_irreducible {μ : Law} (hcl : Closable μ)
    (hIrr : Irreducible μ) (X : ProperlyAssociatedDiffusion μ)
    {K : Set Configuration} (hK : IsClosed K) :
    (∀ᵐ θ ∂(μ : Measure Configuration), hitProbability X K θ = 0) ∨
      (∀ᵐ θ ∂(μ : Measure Configuration), hitProbability X K θ = 1) := by
  let : IsMarkovKernel X.laws := X.markov
  have hHits := measurableSet_hits_of_isClosed hK
  obtain ⟨c, hc⟩ := ae_const_hitProbability_of_irreducible hcl hIrr X hHits
  by_cases hz : c = 0
  · left
    exact hc.mono fun θ hθ => ((ENNReal.toReal_eq_zero_iff _).mp (hθ.trans hz)).resolve_right
      (measure_ne_top _ _)
  right
  let f (γ : Configuration) := (hitProbability X K γ).toReal
  let N := {γ : Configuration | f γ ≠ c}
  have hf : Measurable f := (X.laws.measurable_coe hHits).ennreal_toReal
  have hN : MeasurableSet N := (measurableSet_eq_fun hf measurable_const).compl
  have hN0 : (μ : Measure Configuration) N = 0 := ae_iff.mp hc
  have hAlive := ae_of_quasiEverywhere (X.quasiEverywhere_ae_path_forall_ne_cemetery hcl)
  have hValue (n : ℕ) : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ᵐ ω ∂X.laws θ,
      onState f (ω.val (n + 1)) = c := by
    filter_upwards [hAlive, ae_of_quasiEverywhere
      (X.quasiEverywhere_ae_pathEval_not_mem_null hcl (n + 1) (by positivity) hN hN0)] with θ ha hn
    filter_upwards [ha, hn] with ω hω hnω
    cases he : ω.val (n + 1) with
    | inl γ =>
      have hnγ : γ ∉ N := fun hγ => hnω ⟨γ, hγ, he.symm⟩
      exact (not_ne_iff.mp hnγ : f γ = c)
    | inr u => cases u; exact (hω (n + 1) he).elim
  have hFut (n : ℕ) := ae_hitsAfterTime_eq_hits hcl X (n + 1) (by positivity) hHits
  have hCond (n : ℕ) := ae_of_quasiEverywhere
    (quasiEverywhere_conditional_hitAfterTime_eq_integral hcl X (n + 1) (by positivity) hHits)
  have hg : ∀ᵐ θ ∂(μ : Measure Configuration),
      (hitProbability X K θ).toReal = c ∧
      (∀ᵐ ω ∂X.laws θ, ∀ t, ω.val t ≠ cemetery) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂X.laws θ, onState f (ω.val (n + 1)) = c) ∧
      (∀ n : ℕ, hitsAfterTime K (n + 1) =ᵐ[X.laws θ] hits K) ∧
      (∀ n : ℕ, ∀ (A : Set Path), MeasurableSet[pathFiltration (n + 1)] A →
        (X.laws θ (A ∩ hitsAfterTime K (n + 1))).toReal =
          ∫ ω in A, onState f (ω.val (n + 1)) ∂X.laws θ) := by
    filter_upwards [hc, hAlive, ae_all_iff.mpr hValue, ae_all_iff.mpr hFut,
      ae_all_iff.mpr hCond] with θ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨θ, hθ, ha, hv, hfuture, hcond⟩ := hg.exists
  have hpos : 0 < X.laws θ (hits K) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hh
    exact hz (hθ.symm.trans (by simp [hitProbability, hh]))
  have hc1 := constant_eq_one_of_positive_hits X θ hK c ha hv hfuture hcond hpos
  exact hc.mono fun γ hγ =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
      (by simpa only [ENNReal.toReal_one, hitProbability] using hγ.trans hc1)

/-- Probability-one hitting transfers from almost every start to quasi every
start using positive-time restart and avoidance of measurable law-null sets. -/
theorem quasiEverywhere_hitProbability_eq_one_of_ae {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {K : Set Configuration}
    (hK : MeasurableSet (hits K))
    (hone : ∀ᵐ θ ∂(μ : Measure Configuration), hitProbability X K θ = 1) :
    QuasiEverywhere μ (fun θ => hitProbability X K θ = 1) := by
  let : IsMarkovKernel X.laws := X.markov
  let N := {γ : Configuration | hitProbability X K γ ≠ 1}
  have hN : MeasurableSet N :=
    (measurableSet_eq_fun (X.laws.measurable_coe hK) measurable_const).compl
  have hN0 : (μ : Measure Configuration) N = 0 := ae_iff.mp hone
  have hAlive := X.quasiEverywhere_ae_path_forall_ne_cemetery hcl
  have hAvoid := X.quasiEverywhere_ae_pathEval_not_mem_null hcl 1 zero_lt_one hN hN0
  have hCond := quasiEverywhere_conditional_hitAfterTime_eq_integral hcl X 1 zero_lt_one hK
  refine (QuasiEverywhere.and hcl hAlive (QuasiEverywhere.and hcl hAvoid hCond)).mono ?_
  intro θ ⟨ha, hn, hc⟩
  have hv : (fun ω : Path => onState (fun γ => (hitProbability X K γ).toReal) (ω.val 1)) =ᵐ[X.laws θ]
      fun _ => 1 := by
    filter_upwards [ha, hn] with ω hω hnω
    cases he : ω.val 1 with
    | inl γ =>
      have hnγ : γ ∉ N := fun hγ => hnω ⟨γ, hγ, he.symm⟩
      simp only [onState, Sum.elim_inl, not_ne_iff.mp hnγ, ENNReal.toReal_one]
    | inr u => cases u; exact (hω 1 he).elim
  have he := hc univ MeasurableSet.univ
  simp only [univ_inter, Measure.restrict_univ] at he
  rw [integral_congr_ae hv] at he
  have hAfter : X.laws θ (hitsAfterTime K 1) = 1 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp (by simpa using he)
  apply le_antisymm prob_le_one
  rw [← hAfter]
  exact measure_mono (fun ω ⟨s, _, γ, hγ, he⟩ => (mem_hits_iff K ω).mpr ⟨s, γ, hγ, he.symm⟩)

/-- Every closed target with positive stationary hitting probability is hit
with probability one from quasi every configuration. -/
theorem quasiEverywhere_hitProbability_eq_one_of_irreducible_of_mixed_pos
    {μ : Law} (hcl : Closable μ) (hIrr : Irreducible μ)
    (X : ProperlyAssociatedDiffusion μ) {K : Set Configuration} (hK : IsClosed K)
    (hpos : 0 < mixedHitProbability X K) :
    QuasiEverywhere μ (fun θ => hitProbability X K θ = 1) := by
  have hHits := measurableSet_hits_of_isClosed hK
  rcases ae_hitProbability_zero_or_one_of_irreducible hcl hIrr X hK with hz | ho
  · have hm : mixedHitProbability X K = 0 := by
      rw [mixedHitProbability, Measure.bind_apply hHits X.laws.aemeasurable]
      exact (lintegral_congr_ae hz).trans (by simp)
    exact (hpos.ne' hm).elim
  · exact quasiEverywhere_hitProbability_eq_one_of_ae hcl X hHits ho

/-- The same recurrent conclusion holds for a countable union of closed
targets, by selecting one closed target of positive mixed hitting mass. -/
theorem quasiEverywhere_hitProbability_eq_one_of_irreducible_of_iUnion_closed
    {μ : Law} (hcl : Closable μ) (hIrr : Irreducible μ)
    (X : ProperlyAssociatedDiffusion μ) {A : Set Configuration}
    (K : ℕ → Set Configuration) (hK : ∀ n, IsClosed (K n))
    (hA : A = ⋃ n, K n) (hpos : 0 < mixedHitProbability X A) :
    QuasiEverywhere μ (fun θ => hitProbability X A θ = 1) := by
  let : IsMarkovKernel X.laws := X.markov
  have hHits : hits A = ⋃ n, hits (K n) := by
    ext ω
    simp only [mem_iUnion, mem_hits_iff, hA]
    constructor
    · rintro ⟨t, θ, ⟨n, h⟩, he⟩
      exact ⟨n, t, θ, h, he⟩
    · rintro ⟨n, t, θ, h, he⟩
      exact ⟨t, θ, ⟨n, h⟩, he⟩
  obtain ⟨n, hn⟩ : ∃ n, 0 < mixedHitProbability X (K n) := by
    by_contra! hz
    have hz' : ∀ n, mixedHitProbability X (K n) = 0 :=
      fun n => le_antisymm (hz n) bot_le
    have hzero : mixedHitProbability X A = 0 := by
      unfold mixedHitProbability
      rw [hHits]
      exact measure_iUnion_null hz'
    exact hpos.ne' hzero
  refine (quasiEverywhere_hitProbability_eq_one_of_irreducible_of_mixed_pos
    hcl hIrr X (hK n) hn).mono ?_
  intro θ hθ
  have hSub : K n ⊆ A := hA ▸ subset_iUnion K n
  apply le_antisymm prob_le_one
  rw [← hθ]
  exact measure_mono (fun ω hh => by
    obtain ⟨t, γ, hγ, he⟩ := (mem_hits_iff (K n) ω).mp hh
    exact (mem_hits_iff A ω).mpr ⟨t, γ, hSub hγ, he⟩)

/-- Positive mixed collision hitting implies probability-one collision hitting
quasi everywhere under irreducibility; recurrence is derived internally. -/
theorem quasiEverywhere_collision_hitProbability_eq_one_of_irreducible
    {μ : Law} (hcl : Closable μ) (hIrr : Irreducible μ)
    (X : ProperlyAssociatedDiffusion μ) (hpos : 0 < mixedHitProbability X collision) :
    QuasiEverywhere μ (fun θ => hitProbability X collision θ = 1) := by
  exact quasiEverywhere_hitProbability_eq_one_of_irreducible_of_iUnion_closed hcl hIrr X
    (fun n => {θ : Configuration | ∃ x ∈ Icc (-(n : ℝ)) n, 2 ≤ θ.measure {x}})
    (fun _ => isClosed_collision_in_compact isCompact_Icc) collision_eq_iUnion_closed hpos

end
end CollisionNoncollision
end

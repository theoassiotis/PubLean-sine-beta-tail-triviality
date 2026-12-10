module

public import SineBetaDLR.ExteriorConditional
public import SineBetaDLR.ConfigurationVague
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

local instance : TopologicalSpace Configuration := Configuration.vagueTopology

/-- A finite exterior restriction has a continuous log potential on the
window, because each of its atoms is outside the window. -/
theorem continuousOn_finiteExteriorPotential (Λ : Window) (p : ℕ)
    (ξ : Configuration) :
    ContinuousOn (fun x => ∫ y, logKernel (x - y) ∂(ξ.measure.restrict (cutoff p \ Λ.carrier)))
      Λ.carrier := by
  let T := cutoff p \ Λ.carrier
  have hT : MeasurableSet T := measurableSet_Icc.diff Λ.measurable
  have hTb : Bornology.IsBounded T := (Metric.isBounded_Icc _ _).subset sdiff_subset
  let ζ := ξ.restrict T hT
  obtain ⟨X, hXs, hNat, hX⟩ := ζ.exists_finset_sum_smul_dirac_of_inside hT
    (ξ.restrict_inside hT) (ξ.restrict_fibre hT hTb).2
  change ContinuousOn (fun x => ∫ y, logKernel (x - y) ∂ζ.measure) Λ.carrier
  have hRep (x : ℝ) : (∫ y, logKernel (x - y) ∂ζ.measure) =
      ∑ y ∈ X, (ζ.measure {y}).toReal * logKernel (x - y) := by
    conv_lhs => rw [hX]
    rw [integral_finsetSum_measure]
    · simp [smul_eq_mul]
    · intro y hy
      obtain ⟨k, _, hk⟩ := hNat y hy
      rw [hk]
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  simp_rw [hRep]
  apply continuousOn_finsetSum
  intro y hy
  have hyOut : y ∉ Λ.carrier := (hXs hy).2
  apply ContinuousOn.const_mul
  unfold logKernel
  apply ContinuousOn.neg
  apply Real.continuousOn_log.comp (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
  intro x hx
  change |x - y| ≠ 0
  exact abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hyOut (h ▸ hx)))

private theorem cutoff_on_fibreTuple (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (p : ℕ) (ξ : Configuration)
    (hξ : ξ ∈ Configuration.Inside Λ.carrierᶜ)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hp : 1 ≤ p ∧ Λ.carrier ⊆ cutoff p)
    (x : Fin (n ξ) → Λ.carrier) :
    exteriorPotentialCutoff Λ r n p ξ (Configuration.ofTuple (fun i => x i)) =
      (∑ i, ∫ y, logKernel ((x i : ℝ) - y) ∂(ξ.measure.restrict (cutoff p \ Λ.carrier))) -
        ∫ z, ∫ y, logKernel (z - y) ∂(ξ.measure.restrict (cutoff p \ Λ.carrier))
          ∂((r (n ξ)).measure) := by
  have hext : ξ.restrict Λ.carrierᶜ Λ.measurable.compl = ξ :=
    Configuration.ext_measure (Measure.restrict_eq_self_of_ae_mem hξ)
  have hfibre := ofTuple_mem_fibre (fun i => (x i : ℝ))
    (fun i => (x i).property)
  have hRef := truncatedMove_glued_reference Λ p (Configuration.ofTuple (fun i => x i))
    ξ (r (n ξ)) hr.1
  rw [hext] at hRef
  rw [exteriorPotentialCutoff, ite_eq_left ⟨hp, hfibre⟩, hRef]
  have hZero : ξ.measure.restrict Λ.carrier = 0 :=
    Measure.restrict_eq_zero.mpr (by simpa only [Configuration.Inside, mem_ofPred_eq,
      compl_compl] using hξ)
  unfold truncatedMove
  rw [hZero, Measure.restrict_eq_self_of_ae_mem hfibre.1,
    Measure.restrict_eq_self_of_ae_mem hr.1]
  dsimp only
  simp [Configuration.integral_ofTuple]

/-- Continuity on the entire fixed-count fibre, with the vague topology. -/
theorem continuous_exteriorPotentialCutoff_fibre (Λ : Window) (hΛ : IsCompact Λ.carrier)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (p : ℕ) (ξ : Configuration)
    (hξ : ξ ∈ Configuration.Inside Λ.carrierᶜ)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ)) :
    Continuous (fun η : Configuration.fibre Λ.carrier (n ξ) =>
      exteriorPotentialCutoff Λ r n p ξ η) := by
  apply (Configuration.isQuotientMap_fibreTuple Λ.measurable hΛ _).continuous_iff.mpr
  by_cases hp : 1 ≤ p ∧ Λ.carrier ⊆ cutoff p
  · simp only [Function.comp_def, Configuration.fibreTuple, cutoff_on_fibreTuple Λ r n p ξ hξ hr hp]
    apply Continuous.sub
    · apply continuous_finsetSum
      intro i _
      exact (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_finiteExteriorPotential Λ p ξ)).comp (continuous_apply i)
    · exact continuous_const
  · have hzero (η : Configuration) : exteriorPotentialCutoff Λ r n p ξ η = 0 :=
      ite_eq_right (fun h => hp h.1)
    simp only [Function.comp_def, hzero]
    exact continuous_const

def exteriorDenseTuple (Λ : Window) (j : ℕ) : ℕ → Fin j → Λ.carrier :=
  haveI : Nonempty Λ.carrier := (nonempty_of_measure_ne_zero Λ.volume_pos.ne').to_subtype
  denseSeq (Fin j → Λ.carrier)

private theorem denseRange_exteriorDenseTuple (Λ : Window) (j : ℕ) :
    DenseRange (exteriorDenseTuple Λ j) := by
  have : Nonempty Λ.carrier := (nonempty_of_measure_ne_zero Λ.volume_pos.ne').to_subtype
  exact denseRange_denseSeq _

def exteriorDensePoint (Λ : Window) (j k : ℕ) : Configuration :=
  Configuration.fibreTuple (exteriorDenseTuple Λ j k)

private theorem measurable_exteriorDensePoint (Λ : Window) {n : Configuration → ℕ}
    (hn : Measurable n) (k : ℕ) : Measurable (fun ξ => exteriorDensePoint Λ (n ξ) k) :=
  (measurable_of_countable (fun j : ℕ => exteriorDensePoint Λ j k)).comp hn

/-- A countable description of the good exterior set in Lemma 4.1.
The Cauchy bounds are tested on a dense sequence in the prescribed fibre. -/
def exteriorUniformSet (Λ : Window) (r : ℕ → Configuration) (n : Configuration → ℕ) :
    Set Configuration :=
  Configuration.Inside Λ.carrierᶜ ∩
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ p : ℕ, ⋂ q : ℕ, ⋂ (_ : N ≤ p), ⋂ (_ : N ≤ q), ⋂ i : ℕ,
      {ξ | |exteriorPotentialCutoff Λ r n p ξ (exteriorDensePoint Λ (n ξ) i) -
          exteriorPotentialCutoff Λ r n q ξ (exteriorDensePoint Λ (n ξ) i)| ≤
            1 / ((k : ℝ) + 1)}

theorem measurableSet_exteriorUniformSet (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    MeasurableSet (exteriorUniformSet Λ r n) := by
  refine (Configuration.measurableSet_inside Λ.measurable.compl).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun p => MeasurableSet.iInter fun q =>
        MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun i => ?_)
  have hf (a : ℕ) := (measurable_exteriorPotentialCutoff Λ r hn a).comp
    (measurable_id.prodMk (measurable_exteriorDensePoint Λ hn i))
  exact measurableSet_le (continuous_abs.measurable.comp ((hf p).sub (hf q))) measurable_const

theorem mem_exteriorUniformSet_iff (Λ : Window) (hΛ : IsCompact Λ.carrier)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ)) :
    ξ ∈ exteriorUniformSet Λ r n ↔
      ξ ∈ Configuration.Inside Λ.carrierᶜ ∧
      UniformCauchySeqOn (fun p => exteriorPotentialCutoff Λ r n p ξ) atTop
        (Configuration.fibre Λ.carrier (n ξ)) := by
  simp only [exteriorUniformSet, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq,
    Metric.uniformCauchySeqOn_iff, Real.dist_eq]
  constructor
  · rintro ⟨hξ, hseq⟩
    refine ⟨hξ, fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hseq k
    refine ⟨N, fun p hp q hq η hη => ?_⟩
    let F : (Fin (n ξ) → Λ.carrier) → ℝ :=
      fun x => |exteriorPotentialCutoff Λ r n p ξ (Configuration.fibreTuple x) -
        exteriorPotentialCutoff Λ r n q ξ (Configuration.fibreTuple x)|
    have hF : Continuous F :=
      ((continuous_exteriorPotentialCutoff_fibre Λ hΛ r n p ξ hξ hr).comp
        (Configuration.continuous_fibreTuple Λ.carrier (n ξ))).sub
        ((continuous_exteriorPotentialCutoff_fibre Λ hΛ r n q ξ hξ hr).comp
          (Configuration.continuous_fibreTuple Λ.carrier (n ξ))) |>.abs
    have hClosed := isClosed_le hF (continuous_const (y := 1 / ((k : ℝ) + 1)))
    have hOnDense : range (exteriorDenseTuple Λ (n ξ)) ⊆
        {x | F x ≤ 1 / ((k : ℝ) + 1)} := by
      rintro _ ⟨i, rfl⟩
      exact hN p q hp hq i
    have hOnAll := closure_minimal hOnDense hClosed
    rw [(denseRange_exteriorDenseTuple Λ (n ξ)).closure_range] at hOnAll
    obtain ⟨x, hx⟩ := Configuration.surjective_fibreTuple Λ.measurable (n ξ) ⟨η, hη⟩
    have hx' : (Configuration.fibreTuple x : Configuration) = η := congrArg Subtype.val hx
    have hFx : F x ≤ 1 / ((k : ℝ) + 1) := hOnAll (mem_univ x)
    exact (show |exteriorPotentialCutoff Λ r n p ξ η -
      exteriorPotentialCutoff Λ r n q ξ η| ≤ 1 / ((k : ℝ) + 1) from hx' ▸ hFx).trans_lt hk
  · rintro ⟨hξ, hCauchy⟩
    refine ⟨hξ, fun k => ?_⟩
    obtain ⟨N, hN⟩ := hCauchy (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨N, fun p q hp hq i => ?_⟩
    exact (hN p hp q hq (exteriorDensePoint Λ (n ξ) i)
      (Configuration.fibreTuple (exteriorDenseTuple Λ (n ξ) i)).property).le

theorem CanonicalDLR.ae_mem_exteriorUniformSet {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) (hΛ : IsCompact Λ.carrier)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) :
    ∀ᵐ ξ ∂exteriorMarginal P Λ, ξ ∈ exteriorUniformSet Λ r n := by
  unfold exteriorMarginal
  apply (ae_map_iff (p := fun ξ => ξ ∈ exteriorUniformSet Λ r n)
    (Configuration.measurable_restrict Λ.measurable.compl).aemeasurable
    (measurableSet_exteriorUniformSet Λ r hn)).mpr
  rcases hP.2 Λ with ⟨A, K, _hA, hPA, _hK, _hKm, hKA, _hDLR⟩
  filter_upwards [hPA, hCount] with γ hγ hc
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  obtain ⟨M, hM, _hZ₀, _hZTop, _hKG⟩ := hKA γ hγ
  apply (mem_exteriorUniformSet_iff Λ hΛ r n ξ (hr _)).mpr
  refine ⟨γ.restrict_inside Λ.measurable.compl, ?_⟩
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.uniform_exteriorPotentialCutoff hr hc
    (ε / 2) (half_pos hε))
  refine ⟨N, fun p hp q hq η hη => ?_⟩
  have hη' : η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier) := hc ▸ hη
  let a := M η - M (r (γ.count Λ.carrier))
  calc
    dist (exteriorPotentialCutoff Λ r n p ξ η) (exteriorPotentialCutoff Λ r n q ξ η) ≤
        dist (exteriorPotentialCutoff Λ r n p ξ η) a +
          dist a (exteriorPotentialCutoff Λ r n q ξ η) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_comm a, Real.dist_eq, Real.dist_eq]
      exact add_lt_add (hN p hp η hη') (hN q hq η hη')
    _ = ε := add_halves ε

/-- On the good exterior set, the finite real limit is uniform and continuous
on the whole fibre, and agrees with the Borel limsup in (26). -/
theorem exteriorPotential_uniform_of_mem (Λ : Window) (hΛ : IsCompact Λ.carrier)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) :
    TendstoUniformlyOn (fun p => exteriorPotentialCutoff Λ r n p ξ)
      (fun η => (exteriorPotential Λ r n ξ η).toReal) atTop
      (Configuration.fibre Λ.carrier (n ξ)) ∧
      (∀ η ∈ Configuration.fibre Λ.carrier (n ξ),
        exteriorPotential Λ r n ξ η = ((exteriorPotential Λ r n ξ η).toReal : EReal)) ∧
      Continuous (fun η : Configuration.fibre Λ.carrier (n ξ) =>
        (exteriorPotential Λ r n ξ η).toReal) := by
  obtain ⟨hout, hCauchy⟩ := (mem_exteriorUniformSet_iff Λ hΛ r n ξ hr).mp hξ
  have hPoint (η : Configuration) (hη : η ∈ Configuration.fibre Λ.carrier (n ξ)) :
      Tendsto (fun p => exteriorPotentialCutoff Λ r n p ξ η) atTop
          (𝓝 (exteriorPotential Λ r n ξ η).toReal) ∧
        exteriorPotential Λ r n ξ η = ((exteriorPotential Λ r n ξ η).toReal : EReal) := by
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hη)
    have hLim : exteriorPotential Λ r n ξ η = (a : EReal) :=
      (continuous_coe_real_ereal.continuousAt.tendsto.comp ha).limsup_eq
    rw [hLim, EReal.toReal_coe]
    exact ⟨ha, rfl⟩
  have hUnif := hCauchy.tendstoUniformlyOn_of_tendsto (fun η hη => (hPoint η hη).1)
  refine ⟨hUnif, fun η hη => (hPoint η hη).2, ?_⟩
  apply (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hUnif).continuous
  exact (Eventually.of_forall (continuous_exteriorPotentialCutoff_fibre Λ hΛ r n · ξ hout hr)).frequently

theorem eventually_window_subset_cutoff (Λ : Window) :
    ∀ᶠ p : ℕ in atTop, 1 ≤ p ∧ Λ.carrier ⊆ cutoff p := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp Λ.bounded
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  refine eventually_atTop.mpr ⟨max 1 m, fun p hp => ⟨(le_max_left _ _).trans hp, ?_⟩⟩
  have hmp : (m : ℝ) ≤ p := Nat.cast_le.mpr ((le_max_right _ _).trans hp)
  intro x hx
  have hxC : |x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
  have hCp : C ≤ (p : ℝ) / 2 := by linarith
  simpa only [cutoff, mem_Icc, neg_div] using abs_le.mp (hxC.trans hCp)

theorem count_glue_of_exterior {Λ : Window} {X ξ : Configuration} {j : ℕ}
    (hX : X ∈ Configuration.fibre Λ.carrier j)
    (hξ : ξ ∈ Configuration.Inside Λ.carrierᶜ) :
    (X.add ξ).count Λ.carrier = j := by
  have hout : ξ.measure Λ.carrier = 0 := by
    simpa only [Configuration.Inside, mem_ofPred_eq, compl_compl] using hξ
  have hmass : (X.add ξ).measure Λ.carrier = (j : ℝ≥0∞) := by
    change (X.measure + ξ.measure) Λ.carrier = _
    rw [Measure.add_apply, hX.2, hout, add_zero]
  have hcount := (X.add ξ).measure_eq_count Λ.measurable Λ.bounded
  rw [hmass] at hcount
  exact_mod_cast hcount.symm

private theorem truncatedMove_eq_cutoff_sub (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (p : ℕ) (ξ X η : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ Configuration.Inside Λ.carrierᶜ)
    (hX : X ∈ Configuration.fibre Λ.carrier (n ξ))
    (hη : η ∈ Configuration.fibre Λ.carrier (n ξ))
    (hp : 1 ≤ p ∧ Λ.carrier ⊆ cutoff p) :
    truncatedMove Λ p η (X.add ξ) =
      exteriorPotentialCutoff Λ r n p ξ η - exteriorPotentialCutoff Λ r n p ξ X := by
  let γ := X.add ξ
  have hext : ξ.restrict Λ.carrierᶜ Λ.measurable.compl = ξ :=
    Configuration.ext_measure (Measure.restrict_eq_self_of_ae_mem hξ)
  have hγext : γ.restrict Λ.carrierᶜ Λ.measurable.compl = ξ := by
    conv_lhs => rw [show γ = X.add (ξ.restrict Λ.carrierᶜ Λ.measurable.compl) from by rw [hext]]
    rw [Configuration.restrict_compl_glue Λ.measurable X ξ hX.1, hext]
  have hXzero : truncatedMove Λ p X γ = 0 := by
    have h := congrArg Configuration.measure (Configuration.restrict_glue Λ.measurable X ξ hX.1)
    change (X.add (ξ.restrict Λ.carrierᶜ Λ.measurable.compl)).measure.restrict Λ.carrier = X.measure at h
    rw [hext] at h
    unfold truncatedMove
    dsimp only
    rw [h, Measure.restrict_eq_self_of_ae_mem hX.1, sub_self]
  have hMove (ζ : Configuration) (hζ : ζ ∈ Configuration.fibre Λ.carrier (n ξ)) :
      exteriorPotentialCutoff Λ r n p ξ ζ =
        truncatedMove Λ p ζ γ - truncatedMove Λ p (r (n ξ)) γ := by
    have h := truncatedMove_glued_reference Λ p ζ γ (r (n ξ)) hr.1
    rw [hγext] at h
    rw [exteriorPotentialCutoff, ite_eq_left ⟨hp, hζ⟩]
    exact h
  rw [hMove η hη, hMove X hX, hXzero]
  ring

/-- Equation (27), as an exact uniform move limit starting from any
configuration in the prescribed fibre. -/
theorem exteriorPotential_isMoveLimit (Λ : Window) (hΛ : IsCompact Λ.carrier)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (ξ X : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n)
    (hX : X ∈ Configuration.fibre Λ.carrier (n ξ)) :
    IsMoveLimit Λ (X.add ξ) (fun η =>
      (exteriorPotential Λ r n ξ η).toReal - (exteriorPotential Λ r n ξ X).toReal) := by
  have hout := ((mem_exteriorUniformSet_iff Λ hΛ r n ξ hr).mp hξ).1
  have hCount := count_glue_of_exterior hX hout
  have hU := Metric.tendstoUniformlyOn_iff.mp
    ((exteriorPotential_uniform_of_mem Λ hΛ r n ξ hr hξ).1)
  intro ε hε
  filter_upwards [eventually_window_subset_cutoff Λ, hU (ε / 2) (half_pos hε)] with p hp hC
  refine ⟨hp.1, hp.2, fun η hη => ?_⟩
  rw [hCount] at hη
  have hXest := hC X hX
  have hηest := hC η hη
  rw [Real.dist_eq] at hXest hηest
  rw [truncatedMove_eq_cutoff_sub Λ r n p ξ X η hr hout hX hη hp]
  set A := fun ζ => (exteriorPotential Λ r n ξ ζ).toReal
  set Ap := exteriorPotentialCutoff Λ r n p ξ
  calc
    |Ap η - Ap X - (A η - A X)| = |(Ap η - A η) + (A X - Ap X)| := by
      congr 1
      ring
    _ ≤ |Ap η - A η| + |A X - Ap X| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by
      rw [abs_sub_comm (Ap η)]
      exact add_lt_add hηest hXest
    _ = ε := add_halves ε

theorem IsMoveLimit.eqOn_fibre {Λ : Window} {γ : Configuration} {A B : Configuration → ℝ}
    (hA : IsMoveLimit Λ γ A) (hB : IsMoveLimit Λ γ B) :
    EqOn A B (Configuration.fibre Λ.carrier (γ.count Λ.carrier)) := by
  intro η hη
  have ht (F : Configuration → ℝ) (hF : IsMoveLimit Λ γ F) :
      Tendsto (fun p => truncatedMove Λ p η γ) atTop (𝓝 (F η)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hF ε hε] with p hp
    simpa only [Real.dist_eq] using hp.2.2 η hη
  exact tendsto_nhds_unique (ht A hA) (ht B hB)

private theorem exteriorUniformSet_change_reference {Λ : Window} (hΛ : IsCompact Λ.carrier)
    {r r' : ℕ → Configuration} {n : Configuration → ℕ} {ξ : Configuration}
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hr' : r' (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) :
    ξ ∈ exteriorUniformSet Λ r' n := by
  have hOut := ((mem_exteriorUniformSet_iff Λ hΛ r n ξ hr).mp hξ).1
  have hU := Metric.tendstoUniformlyOn_iff.mp
    (exteriorPotential_uniform_of_mem Λ hΛ r n ξ hr hξ).1
  apply (mem_exteriorUniformSet_iff Λ hΛ r' n ξ hr').mpr
  refine ⟨hOut, Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_window_subset_cutoff Λ).and (hU (ε / 4) (by positivity)))
  refine ⟨N, fun p hp q hq η hη => ?_⟩
  have hEq (i : ℕ) (hi : N ≤ i) :
      exteriorPotentialCutoff Λ r' n i ξ η =
        exteriorPotentialCutoff Λ r n i ξ η -
          exteriorPotentialCutoff Λ r n i ξ (r' (n ξ)) := by
    rw [exteriorPotentialCutoff, ite_eq_left ⟨(hN i hi).1, hη⟩]
    exact truncatedMove_eq_cutoff_sub Λ r n i ξ _ η hr hOut hr' hη (hN i hi).1
  let A := fun ζ => (exteriorPotential Λ r n ξ ζ).toReal
  let a := A η - A (r' (n ξ))
  have hE (i : ℕ) (hi : N ≤ i) : dist (exteriorPotentialCutoff Λ r' n i ξ η) a < ε / 2 := by
    have hη' := (hN i hi).2 η hη
    have hr₂ := (hN i hi).2 (r' (n ξ)) hr'
    rw [Real.dist_eq] at hη' hr₂
    rw [hEq i hi, Real.dist_eq]
    calc
      _ = |(exteriorPotentialCutoff Λ r n i ξ η - A η) +
          (A (r' (n ξ)) - exteriorPotentialCutoff Λ r n i ξ (r' (n ξ)))| := by
        dsimp [a]
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ < ε / 4 + ε / 4 := by
        rw [abs_sub_comm (exteriorPotentialCutoff Λ r n i ξ η)]
        exact add_lt_add hη' hr₂
      _ = ε / 2 := by ring
  calc
    _ ≤ dist (exteriorPotentialCutoff Λ r' n p ξ η) a +
        dist a (exteriorPotentialCutoff Λ r' n q ξ η) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_comm a]
      exact add_lt_add (hE p hp) (hE q hq)
    _ = ε := add_halves ε

/-- The good exterior set depends on the prescribed count and uniform
convergence, and is independent of which configuration anchors that fibre. -/
theorem exteriorUniformSet_eq_of_reference {Λ : Window} (hΛ : IsCompact Λ.carrier)
    {r r' : ℕ → Configuration} {n : Configuration → ℕ}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    (hr' : ∀ j, r' j ∈ Configuration.fibre Λ.carrier j) :
    exteriorUniformSet Λ r n = exteriorUniformSet Λ r' n :=
  le_antisymm (fun _ hξ => exteriorUniformSet_change_reference hΛ (hr _) (hr' _) hξ)
    (fun _ hξ => exteriorUniformSet_change_reference hΛ (hr' _) (hr _) hξ)

/-- Changing the deterministic reference preserves every exterior move
difference on the good fibre. -/
theorem exteriorPotential_sub_eq_of_reference {Λ : Window} (hΛ : IsCompact Λ.carrier)
    {r r' : ℕ → Configuration} {n : Configuration → ℕ} {ξ X η : Configuration}
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hr' : r' (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) (hξ' : ξ ∈ exteriorUniformSet Λ r' n)
    (hX : X ∈ Configuration.fibre Λ.carrier (n ξ))
    (hη : η ∈ Configuration.fibre Λ.carrier (n ξ)) :
    (exteriorPotential Λ r n ξ η).toReal - (exteriorPotential Λ r n ξ X).toReal =
      (exteriorPotential Λ r' n ξ η).toReal - (exteriorPotential Λ r' n ξ X).toReal := by
  have hOut := ((mem_exteriorUniformSet_iff Λ hΛ r n ξ hr).mp hξ).1
  have hCount := count_glue_of_exterior hX hOut
  have hη' : η ∈ Configuration.fibre Λ.carrier ((X.add ξ).count Λ.carrier) :=
    hCount.symm ▸ hη
  exact (exteriorPotential_isMoveLimit Λ hΛ r n ξ X hr hξ hX).eqOn_fibre
    (exteriorPotential_isMoveLimit Λ hΛ r' n ξ X hr' hξ' hX) hη'

theorem exteriorPotential_anchor_zero {Λ : Window}
    {r : ℕ → Configuration} {n : Configuration → ℕ} {ξ : Configuration}
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ Configuration.Inside Λ.carrierᶜ) :
    exteriorPotential Λ r n ξ (r (n ξ)) = 0 := by
  have hExt : ξ.restrict Λ.carrierᶜ Λ.measurable.compl = ξ :=
    Configuration.ext_measure (Measure.restrict_eq_self_of_ae_mem hξ)
  have hInt := congrArg Configuration.measure
    (Configuration.restrict_glue Λ.measurable (r (n ξ)) ξ hr.1)
  change ((r (n ξ)).add (ξ.restrict Λ.carrierᶜ Λ.measurable.compl)).measure.restrict
    Λ.carrier = (r (n ξ)).measure at hInt
  rw [hExt] at hInt
  have hCut (p : ℕ) : exteriorPotentialCutoff Λ r n p ξ (r (n ξ)) = 0 := by
    unfold exteriorPotentialCutoff
    split
    · unfold truncatedMove
      dsimp only
      rw [hInt, Measure.restrict_eq_self_of_ae_mem hr.1, sub_self]
    · rfl
  simp [exteriorPotential, hCut, Filter.limsup_const]

/-- The value after reanchoring on the original good set is the old value
minus the old value at the new reference. -/
theorem exteriorPotential_eq_of_reference {Λ : Window} (hΛ : IsCompact Λ.carrier)
    {r r' : ℕ → Configuration} {n : Configuration → ℕ} {ξ η : Configuration}
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hr' : r' (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n)
    (hη : η ∈ Configuration.fibre Λ.carrier (n ξ)) :
    (exteriorPotential Λ r' n ξ η).toReal =
      (exteriorPotential Λ r n ξ η).toReal -
        (exteriorPotential Λ r n ξ (r' (n ξ))).toReal := by
  have hξ' := exteriorUniformSet_change_reference hΛ hr hr' hξ
  have hOut := ((mem_exteriorUniformSet_iff Λ hΛ r n ξ hr).mp hξ).1
  have hEq := exteriorPotential_sub_eq_of_reference hΛ hr hr' hξ hξ' hr' hη
  rw [exteriorPotential_anchor_zero hr' hOut, EReal.toReal_zero, sub_zero] at hEq
  exact hEq.symm

end

end SineBetaDLR

end

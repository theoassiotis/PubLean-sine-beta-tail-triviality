module

public import CollisionNoncollision.OpenPenalty
public import CollisionNoncollision.EquilibriumMass
public import Mathlib.Topology.Order.MonotoneConvergence

                                                                     
                                                                            

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace
noncomputable section

def openPenaltyGraphSeq (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℕ) : ConfigurationL2 μ × EnergyHilbert μ :=
  (openPenalty μ hO (by positivity : 0 < (n : ℝ) + 1),
    openPenaltyGradient μ hO (by positivity : 0 < (n : ℝ) + 1))

def openPenaltyMinimum (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℕ) : ℝ :=
  openPenaltyObjective μ hO ((n : ℝ) + 1) (openPenaltyGraphSeq μ hO n)

theorem openPenaltyGraphSeq_mem (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℕ) : openPenaltyGraphSeq μ hO n ∈ closedEnergyHilbertGraph μ :=
  openPenaltyGradient_mem μ hO (by positivity)

theorem openPenaltyMinimum_nonneg (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℕ) : 0 ≤ openPenaltyMinimum μ hO n := by
  unfold openPenaltyMinimum openPenaltyObjective
  positivity

theorem openPenaltyMinimum_mono (μ : Law) {O : Set Configuration} (hO : MeasurableSet O) :
    Monotone (openPenaltyMinimum μ hO) := by
  intro n m hnm
  have hmin := openPenaltyObjective_min_le μ hO (by positivity : 0 < (n : ℝ) + 1)
    (openPenaltyGraphSeq_mem μ hO m)
  change openPenaltyMinimum μ hO n ≤
    openPenaltyObjective μ hO ((n : ℝ) + 1) (openPenaltyGraphSeq μ hO m) at hmin
  refine hmin.trans ?_
  unfold openPenaltyMinimum openPenaltyObjective
  have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hnm) 1
  nlinarith [sq_nonneg ‖indicatorL2 hO ((openPenaltyGraphSeq μ hO m).1 - constantL2 μ 1)‖]

theorem openPenaltyMinimum_le_const (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℕ) : openPenaltyMinimum μ hO n ≤ ‖constantL2 μ 1‖ ^ 2 := by
  have hmin := openPenaltyObjective_min_le μ hO (by positivity : 0 < (n : ℝ) + 1)
    (constantL2_mem_closedEnergyHilbertGraph μ 1)
  simpa [openPenaltyMinimum, openPenaltyGraphSeq, openPenaltyObjective] using hmin

theorem openPenaltyGraphSeq_gap (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    {n m : ℕ} (hnm : n ≤ m) :
    ‖(openPenaltyGraphSeq μ hO m).1 - (openPenaltyGraphSeq μ hO n).1‖ ^ 2 +
      ‖(openPenaltyGraphSeq μ hO m).2 - (openPenaltyGraphSeq μ hO n).2‖ ^ 2 ≤
      openPenaltyMinimum μ hO m - openPenaltyMinimum μ hO n := by
  have hgap := openPenalty_objective_gap μ hO (by positivity : 0 < (n : ℝ) + 1)
    (openPenaltyGradient_variational μ hO (by positivity))
    (openPenaltyGradient_mem μ hO (by positivity)) (openPenaltyGraphSeq_mem μ hO m)
  change openPenaltyObjective μ hO ((n : ℝ) + 1) (openPenaltyGraphSeq μ hO m) =
    openPenaltyMinimum μ hO n + _ + _ + _ at hgap
  have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hnm) 1
  have hobj : openPenaltyObjective μ hO ((n : ℝ) + 1) (openPenaltyGraphSeq μ hO m) ≤
      openPenaltyMinimum μ hO m := by
    unfold openPenaltyMinimum openPenaltyObjective
    nlinarith [sq_nonneg ‖indicatorL2 hO ((openPenaltyGraphSeq μ hO m).1 - constantL2 μ 1)‖]
  have hp : 0 ≤ ((n : ℝ) + 1) *
      ‖indicatorL2 hO ((openPenaltyGraphSeq μ hO m).1 - (openPenaltyGraphSeq μ hO n).1)‖ ^ 2 := by positivity
  change _ ≤ _
  dsimp only [openPenaltyGraphSeq] at hp ⊢
  linarith

theorem cauchySeq_openPenaltyGraphSeq (μ : Law) {O : Set Configuration} (hO : MeasurableSet O) :
    CauchySeq (openPenaltyGraphSeq μ hO) := by
  have hc : CauchySeq (openPenaltyMinimum μ hO) :=
    (tendsto_atTop_ciSup (openPenaltyMinimum_mono μ hO)
      ⟨‖constantL2 μ 1‖ ^ 2, fun _ ⟨n, hn⟩ => hn ▸ openPenaltyMinimum_le_const μ hO n⟩).cauchySeq
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hbound : ∀ i j : ℕ, N ≤ i → N ≤ j → i ≤ j →
      dist (openPenaltyGraphSeq μ hO j) (openPenaltyGraphSeq μ hO i) < ε := by
    intro i j hi hj hij
    have hg := openPenaltyGraphSeq_gap μ hO hij
    have hc' := hN j hj i hi
    rw [Real.dist_eq] at hc'
    have hlt := (le_abs_self (openPenaltyMinimum μ hO j - openPenaltyMinimum μ hO i)).trans_lt hc'
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    constructor <;> nlinarith [sq_nonneg ‖(openPenaltyGraphSeq μ hO j).1 - (openPenaltyGraphSeq μ hO i).1‖,
      sq_nonneg ‖(openPenaltyGraphSeq μ hO j).2 - (openPenaltyGraphSeq μ hO i).2‖,
      norm_nonneg ((openPenaltyGraphSeq μ hO j).1 - (openPenaltyGraphSeq μ hO i).1),
      norm_nonneg ((openPenaltyGraphSeq μ hO j).2 - (openPenaltyGraphSeq μ hO i).2)]
  rcases le_total n m with hnm | hmn
  · exact hbound n m hn hm hnm
  · rw [dist_comm]
    exact hbound m n hm hn hmn

theorem exists_openPenaltyGraphLimit (μ : Law) {O : Set Configuration} (hO : MeasurableSet O) :
    ∃ p : ConfigurationL2 μ × EnergyHilbert μ,
      p ∈ closedEnergyHilbertGraph μ ∧ Tendsto (openPenaltyGraphSeq μ hO) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_openPenaltyGraphSeq μ hO)
  exact ⟨p, (isClosed_closedEnergyHilbertGraph μ).mem_of_tendsto hp
    (Eventually.of_forall (openPenaltyGraphSeq_mem μ hO)), hp⟩

/-- The squared defect on the target has the explicit inverse-penalty bound. -/
theorem openPenaltyGraphSeq_defect_le (μ : Law) {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℕ) :
    ‖indicatorL2 hO ((openPenaltyGraphSeq μ hO n).1 - constantL2 μ 1)‖ ^ 2 ≤
      ‖constantL2 μ 1‖ ^ 2 / ((n : ℝ) + 1) := by
  have hb := openPenaltyMinimum_le_const μ hO n
  unfold openPenaltyMinimum openPenaltyObjective at hb
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  nlinarith [sq_nonneg ‖(openPenaltyGraphSeq μ hO n).1‖,
    sq_nonneg ‖(openPenaltyGraphSeq μ hO n).2‖]

theorem tendsto_openPenaltyGraphSeq_defect (μ : Law) {O : Set Configuration} (hO : MeasurableSet O) :
    Tendsto (fun n => ‖indicatorL2 hO ((openPenaltyGraphSeq μ hO n).1 - constantL2 μ 1)‖ ^ 2)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => sq_nonneg _) (openPenaltyGraphSeq_defect_le μ hO)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- Strong convergence to the exact graph minimizer with value one on the target.
This statement needs no closability: it lives in the actual closed graph. -/
theorem exists_openPenaltyGraphLimit_minimal (μ : Law) {O : Set Configuration} (hO : MeasurableSet O) :
    ∃ p : ConfigurationL2 μ × EnergyHilbert μ,
      p ∈ closedEnergyHilbertGraph μ ∧
      Tendsto (openPenaltyGraphSeq μ hO) atTop (𝓝 p) ∧
      indicatorL2 hO (p.1 - constantL2 μ 1) = 0 ∧
      ∀ q : ConfigurationL2 μ × EnergyHilbert μ,
        q ∈ closedEnergyHilbertGraph μ → indicatorL2 hO (q.1 - constantL2 μ 1) = 0 →
        ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  obtain ⟨p, hpG, hp⟩ := exists_openPenaltyGraphLimit μ hO
  have hres : indicatorL2 hO (p.1 - constantL2 μ 1) = 0 := by
    have hres := ((indicatorL2 hO).continuous.tendsto (p.1 - constantL2 μ 1)).comp
      (hp.fst_nhds.sub tendsto_const_nhds)
    have hz := tendsto_nhds_unique (hres.norm.pow 2) (tendsto_openPenaltyGraphSeq_defect μ hO)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  refine ⟨p, hpG, hp, hres, fun q hq hq0 => ?_⟩
  have hlim := (hp.fst_nhds.norm.pow 2).add (hp.snd_nhds.norm.pow 2)
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hmin := openPenaltyObjective_min_le μ hO (by positivity : 0 < (n : ℝ) + 1) hq
  change openPenaltyMinimum μ hO n ≤ _ at hmin
  have hqobj : openPenaltyObjective μ hO ((n : ℝ) + 1) q = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    simp [openPenaltyObjective, hq0]
  rw [hqobj] at hmin
  have hb : ‖(openPenaltyGraphSeq μ hO n).1‖ ^ 2 + ‖(openPenaltyGraphSeq μ hO n).2‖ ^ 2 ≤
      openPenaltyMinimum μ hO n := by
    unfold openPenaltyMinimum openPenaltyObjective
    have hh : 0 ≤ ((n : ℝ) + 1) *
        ‖indicatorL2 hO ((openPenaltyGraphSeq μ hO n).1 - constantL2 μ 1)‖ ^ 2 := by positivity
    linarith
  exact hb.trans hmin

/-- The indicator defect is precisely the original almost-everywhere boundary constraint. -/
theorem indicatorL2_sub_one_eq_zero_iff {μ : Law} {O : Set Configuration}
    (hO : MeasurableSet O) (f : ConfigurationL2 μ) :
    indicatorL2 hO (f - constantL2 μ 1) = 0 ↔
      ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, f θ = 1 := by
  have hc : (constantL2 μ 1 : Configuration → ℝ) =ᵐ[(μ : Measure Configuration)]
      (fun _ => 1) := (memLp_const (1 : ℝ)).coeFn_toLp
  constructor
  · intro hz
    have hz' : (indicatorL2 hO (f - constantL2 μ 1) : Configuration → ℝ) =ᵐ[
        (μ : Measure Configuration)] 0 := by
      rw [hz]
      exact Lp.coeFn_zero _ _ _
    apply (ae_restrict_iff' hO).mpr
    filter_upwards [hz', indicatorL2_apply_ae hO (f - constantL2 μ 1),
      Lp.coeFn_sub f (constantL2 μ 1), hc] with θ hzero hind hsub hconst hθ
    rw [indicator_of_mem hθ, hsub, Pi.sub_apply, hconst] at hind
    have hh := hind.symm.trans hzero
    simp only [Pi.zero_apply] at hh
    linarith
  · intro hone
    have hone' := (ae_restrict_iff' hO).mp hone
    apply Lp.ext
    filter_upwards [hone', indicatorL2_apply_ae hO (f - constantL2 μ 1),
      Lp.coeFn_sub f (constantL2 μ 1), hc, Lp.coeFn_zero ℝ 2 (μ : Measure Configuration)]
      with θ h1 hind hsub hconst hz
    rw [hind, hz, Pi.zero_apply]
    by_cases hθ : θ ∈ O
    · rw [indicator_of_mem hθ, hsub, Pi.sub_apply, hconst, h1 hθ, sub_self]
    · exact indicator_of_notMem hθ _

/-- Exact form norm in the original graph coordinates. -/
theorem formNormSq_eq_graph_coordinate_sum {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    {v : EnergyHilbert μ} (hv : (hf.toLp f, v) ∈ closedEnergyHilbertGraph μ) :
    formNormSq μ f = ENNReal.ofReal (‖hf.toLp f‖ ^ 2 + ‖v‖ ^ 2) := by
  have hmass : l2DistanceSq μ f 0 = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
    simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
    rw [← Lp.edist_toLp_zero f hf, edist_dist, dist_zero_right,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [formNormSq, closedEnergy_eq_energyHilbert_norm hcl hf hv, hmass,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact add_comm _ _

/-- The finite penalties converge strongly in both `L²` and energy to an
actual minimizer for the original open capacity. -/
theorem exists_openPenaltyGraphLimit_openCapacity {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} (hO : MeasurableSet O) :
    ∃ p : ConfigurationL2 μ × EnergyHilbert μ,
      p ∈ closedEnergyHilbertGraph μ ∧ Tendsto (openPenaltyGraphSeq μ hO) atTop (𝓝 p) ∧
      (∀ᵐ θ ∂(μ : Measure Configuration).restrict O, p.1 θ = 1) ∧
      ClosedDomain μ (p.1 : Configuration → ℝ) ∧
      formNormSq μ (p.1 : Configuration → ℝ) = openCapacity μ O := by
  obtain ⟨p, hpG, hp, hp0, hpmin⟩ := exists_openPenaltyGraphLimit_minimal μ hO
  have hpone := (indicatorL2_sub_one_eq_zero_iff hO p.1).mp hp0
  have hpG' : ((Lp.memLp p.1).toLp (p.1 : Configuration → ℝ), p.2) ∈ closedEnergyHilbertGraph μ := by
    simpa only [Lp.toLp_coeFn] using hpG
  have hpD : ClosedDomain μ (p.1 : Configuration → ℝ) :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (Lp.memLp p.1)).mpr ⟨p.2, hpG', rfl⟩⟩
  refine ⟨p, hpG, hp, hpone, hpD, le_antisymm ?_ ?_⟩
  · obtain ⟨e, _, heD, _, heone, hecap⟩ := exists_unit_openCapacity_minimizer hcl O
    obtain ⟨en, hen⟩ := heD
    obtain ⟨de, heG, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hen.1).mp hen
    have heone' : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, hen.1.toLp e θ = 1 := by
      filter_upwards [heone, hen.1.coeFn_toLp.restrict] with θ hθ hrep
      rwa [hrep]
    have hmin := hpmin (hen.1.toLp e, de) heG
      ((indicatorL2_sub_one_eq_zero_iff hO (hen.1.toLp e)).mpr heone')
    rw [formNormSq_eq_graph_coordinate_sum hcl (Lp.memLp p.1) hpG', ← hecap,
      formNormSq_eq_graph_coordinate_sum hcl hen.1 heG]
    simpa only [Lp.toLp_coeFn] using ENNReal.ofReal_le_ofReal hmin
  · exact iInf_le_of_le (p.1 : Configuration → ℝ)
      (iInf_le_of_le ⟨hpD, hpone.mono fun _ h => h.ge⟩ le_rfl)

/-- The masses of the finite penalty solutions converge to the original open capacity. -/
theorem tendsto_openPenalty_mass {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} (hO : MeasurableSet O) :
    Tendsto (fun n => ENNReal.ofReal (∫ θ, (openPenaltyGraphSeq μ hO n).1 θ ∂(μ : Measure Configuration)))
      atTop (𝓝 (openCapacity μ O)) := by
  obtain ⟨p, hpG, hp, hpone, hpD, hpcap⟩ := exists_openPenaltyGraphLimit_openCapacity hcl hO
  have hmass : openCapacity μ O = ENNReal.ofReal (∫ θ, p.1 θ ∂(μ : Measure Configuration)) := by
    apply openCapacity_eq_integral_equilibriumPotential hcl hpD hpone hpcap
    intro v hv hv0
    exact equilibrium_minimizer_orthogonal hcl hpD (hpone.mono fun _ h => h.ge) hpcap hv hv0
  have hlim : Tendsto (fun n => inner ℝ (openPenaltyGraphSeq μ hO n).1 (constantL2 μ 1)) atTop
      (𝓝 (inner ℝ p.1 (constantL2 μ 1))) := hp.fst_nhds.inner tendsto_const_nhds
  have hInt (f : ConfigurationL2 μ) : inner ℝ f (constantL2 μ 1) =
      ∫ θ, f θ ∂(μ : Measure Configuration) := by
    simpa only [Lp.toLp_coeFn, mul_one, constantL2] using
      (inner_toLp_eq_integral_mul (Lp.memLp f) (memLp_const (1 : ℝ)))
  simp_rw [hInt] at hlim
  rw [hmass]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim

end
end CollisionNoncollision

module

public import SineBetaDLR.CountingIntegrals
public import SineBetaDLR.DLRSimplicity
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

theorem exists_simple_fibre_reference (Λ : Window) :
    ∃ r : ℕ → Configuration, ∀ n,
      r n ∈ Configuration.fibre Λ.carrier n ∧ (r n).Simple := by
  have h (n : ℕ) : ∃ r : Configuration, r ∈ Configuration.fibre Λ.carrier n ∧ r.Simple := by
    let _ := binomial_probability Λ n
    exact ((ae_binomial_mem_fibre Λ n).and (ae_binomial_simple Λ n)).exists
  choose r hr using h
  exact ⟨r, hr⟩

theorem measurable_truncatedMove (Λ : Window) (p : ℕ) :
    Measurable (fun pair : Configuration × Configuration =>
      truncatedMove Λ p pair.1 pair.2) := by
  let T := cutoff p \ Λ.carrier
  have hT : MeasurableSet T := measurableSet_Icc.diff Λ.measurable
  have hbT : Bornology.IsBounded T := (Metric.isBounded_Icc _ _).subset sdiff_subset
  have h := measurable_restricted_logInteraction Λ.carrier T Λ.measurable hT Λ.bounded hbT
  exact h.sub (h.comp (measurable_snd.prodMk measurable_snd))

/-- Replace the interior reference point of the finite-cutoff move cost
by a fixed configuration on the same fibre. -/
theorem truncatedMove_glued_reference (Λ : Window) (p : ℕ) (η γ r : Configuration)
    (hr : r ∈ Configuration.Inside Λ.carrier) :
    truncatedMove Λ p η (r.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) =
      truncatedMove Λ p η γ - truncatedMove Λ p r γ := by
  let T := cutoff p \ Λ.carrier
  have hT : MeasurableSet T := measurableSet_Icc.diff Λ.measurable
  have ht : T ⊆ Λ.carrierᶜ := fun _ hx => hx.2
  have hrZero : r.measure.restrict T = 0 := Measure.restrict_eq_zero.mpr
    (le_antisymm ((measure_mono ht).trans_eq hr) (zero_le))
  have hext : (r.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)).measure.restrict T =
      γ.measure.restrict T := by
    change (r.measure + γ.measure.restrict Λ.carrierᶜ).restrict T = γ.measure.restrict T
    rw [Measure.restrict_add, hrZero, zero_add, Measure.restrict_restrict hT,
      inter_eq_left.mpr ht]
  have hint := congrArg Configuration.measure (Configuration.restrict_glue Λ.measurable r γ hr)
  change (r.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)).measure.restrict Λ.carrier =
    r.measure at hint
  have hrSelf : r.measure.restrict Λ.carrier = r.measure :=
    Measure.restrict_eq_self_of_ae_mem hr
  unfold truncatedMove
  rw [hext, hint, hrSelf]
  ring

/-- Equation (26) before taking the limsup. For an exterior configuration
the glued reference computes exactly the integral against `η - r_n`. -/
def exteriorPotentialCutoff (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (p : ℕ) (ξ η : Configuration) : ℝ :=
  if (1 ≤ p ∧ Λ.carrier ⊆ cutoff p) ∧
      η ∈ Configuration.fibre Λ.carrier (n ξ) then
    truncatedMove Λ p η ((r (n ξ)).add ξ)
  else 0

def exteriorPotential (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (ξ η : Configuration) : EReal :=
  Filter.limsup (fun p : ℕ => (exteriorPotentialCutoff Λ r n p ξ η : EReal)) atTop

theorem measurable_exteriorPotentialCutoff (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (p : ℕ) :
    Measurable (fun pair : Configuration × Configuration =>
      exteriorPotentialCutoff Λ r n p pair.1 pair.2) := by
  have hCount : Measurable (fun pair : Configuration × Configuration =>
      (n pair.1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp (hn.comp measurable_fst)
  have hFibre : MeasurableSet {pair : Configuration × Configuration |
      pair.2 ∈ Configuration.fibre Λ.carrier (n pair.1)} :=
    ((Configuration.measurableSet_inside Λ.measurable).preimage measurable_snd).inter
      (measurableSet_eq_fun ((Configuration.measurable_apply Λ.measurable).comp measurable_snd) hCount)
  have hRef : Measurable (fun ξ => r (n ξ)) := (measurable_of_countable r).comp hn
  have hGlue : Measurable (fun ξ => (r (n ξ)).add ξ) :=
    Configuration.measurable_add.comp (hRef.prodMk measurable_id)
  apply Measurable.ite ((MeasurableSet.const _).inter hFibre)
  · exact (measurable_truncatedMove Λ p).comp (measurable_snd.prodMk (hGlue.comp measurable_fst))
  · exact measurable_const

theorem measurable_exteriorPotential (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (fun pair : Configuration × Configuration =>
      exteriorPotential Λ r n pair.1 pair.2) :=
  Measurable.limsup fun p =>
    continuous_coe_real_ereal.measurable.comp (measurable_exteriorPotentialCutoff Λ r hn p)

/-- On an admissible configuration with its rigid exterior count, the
finite exterior costs converge uniformly on the observed fibre. -/
theorem IsMoveLimit.uniform_exteriorPotentialCutoff {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {r : ℕ → Configuration} {n : Configuration → ℕ}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    (hn : n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) :
    let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop,
      ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier),
        |exteriorPotentialCutoff Λ r n p ξ η -
          (M η - M (r (γ.count Λ.carrier)))| < ε := by
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  dsimp only
  intro ε hε
  filter_upwards [hM (ε / 2) (half_pos hε)] with p hp η hη
  have hpCond : (1 ≤ p ∧ Λ.carrier ⊆ cutoff p) ∧
      η ∈ Configuration.fibre Λ.carrier (n ξ) := ⟨⟨hp.1, hp.2.1⟩, hn.symm ▸ hη⟩
  have hrj := hr (γ.count Λ.carrier)
  rw [exteriorPotentialCutoff, ite_eq_left hpCond, hn,
    truncatedMove_glued_reference Λ p η γ _ hrj.1]
  calc
    _ = |(truncatedMove Λ p η γ - M η) +
        (M (r (γ.count Λ.carrier)) - truncatedMove Λ p (r (γ.count Λ.carrier)) γ)| := by
      congr 1
      ring
    _ ≤ |truncatedMove Λ p η γ - M η| +
        |M (r (γ.count Λ.carrier)) - truncatedMove Λ p (r (γ.count Λ.carrier)) γ| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := by
      rw [abs_sub_comm (M (r (γ.count Λ.carrier)))]
      exact add_lt_add (hp.2.2 η hη) (hp.2.2 _ hrj)
    _ = ε := add_halves ε

theorem IsMoveLimit.exteriorPotential_eq {Λ : Window} {γ η : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {r : ℕ → Configuration} {n : Configuration → ℕ}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    (hn : n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier)
    (hη : η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    exteriorPotential Λ r n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) η =
      ((M η - M (r (γ.count Λ.carrier)) : ℝ) : EReal) := by
  have ht : Tendsto (fun p : ℕ => exteriorPotentialCutoff Λ r n p
      (γ.restrict Λ.carrierᶜ Λ.measurable.compl) η) atTop
      (𝓝 (M η - M (r (γ.count Λ.carrier)))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hM.uniform_exteriorPotentialCutoff hr hn ε hε] with p hp
    simpa only [Real.dist_eq] using hp η hη
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp ht).limsup_eq

end

end SineBetaDLR

end

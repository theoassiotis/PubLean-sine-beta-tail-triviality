module

public import SineBetaDLR.CanonicalDLR
public import SineBetaDLR.ConfigurationLaws
public import SineBetaDLR.ConfigurationSimple
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

instance uniformOn_probability (Λ : Window) : IsProbabilityMeasure (uniformOn Λ.carrier) := by
  constructor
  simp only [uniformOn, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel Λ.volume_pos.ne' Λ.bounded.measure_lt_top.ne

instance uniformOn_nullSingletonClass (s : Set ℝ) : NullSingletonClass (uniformOn s) := by
  constructor
  intro x
  simp [uniformOn, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null inter_subset_left (measure_singleton x)]

theorem ae_uniformOn_mem (Λ : Window) : ∀ᵐ x ∂uniformOn Λ.carrier, x ∈ Λ.carrier := by
  change uniformOn Λ.carrier Λ.carrierᶜ = 0
  rw [uniformOn, Measure.smul_apply, Measure.restrict_apply Λ.measurable.compl]
  simp

instance independentCoordinates_probability (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (independentCoordinates n μ) := by
  unfold independentCoordinates
  infer_instance

instance binomial_probability (Λ : Window) (n : ℕ) : IsProbabilityMeasure (binomial Λ n) := by
  unfold binomial
  infer_instance

@[simp] theorem binomial_univ (Λ : Window) (n : ℕ) : binomial Λ n univ = 1 := measure_univ

/-- The zero-particle reference law is the point mass at the empty tuple. -/
theorem binomial_zero (Λ : Window) :
    binomial Λ 0 = Measure.dirac (Configuration.ofTuple (n := 0) Fin.elim0) := by
  have he : @Configuration.ofTuple 0 =
      fun _ : Fin 0 → ℝ => Configuration.ofTuple (n := 0) Fin.elim0 := by
    funext x
    congr 1
    exact Subsingleton.elim _ _
  rw [binomial, he, Measure.map_const, measure_univ, one_smul]

theorem ofTuple_mem_fibre {n : ℕ} (x : Fin n → ℝ) {s : Set ℝ}
    (hx : ∀ i, x i ∈ s) : Configuration.ofTuple x ∈ Configuration.fibre s n := by
  constructor
  · change (∑ i, Measure.dirac (x i)) sᶜ = 0
    simp [Measure.finsetSum_apply, hx]
  · change (∑ i, Measure.dirac (x i)) s = n
    simp [Measure.finsetSum_apply, hx]

theorem ae_independentCoordinates_mem (Λ : Window) (n : ℕ) :
    ∀ᵐ x ∂independentCoordinates n (uniformOn Λ.carrier), ∀ i, x i ∈ Λ.carrier := by
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (ae_uniformOn_mem Λ)

/-- The binomial reference law is concentrated on the exact fixed-count fibre,
including the zero-particle sector. -/
theorem ae_binomial_mem_fibre (Λ : Window) (n : ℕ) :
    ∀ᵐ η ∂binomial Λ n, η ∈ Configuration.fibre Λ.carrier n := by
  apply (ae_map_iff (Configuration.measurable_ofTuple n).aemeasurable
    (Configuration.measurableSet_fibre Λ.measurable n)).mpr
  exact (ae_independentCoordinates_mem Λ n).mono (fun x hx => ofTuple_mem_fibre x hx)

@[simp] theorem binomial_compl_fibre (Λ : Window) (n : ℕ) :
    binomial Λ n (Configuration.fibre Λ.carrier n)ᶜ = 0 :=
  ae_binomial_mem_fibre Λ n

@[simp] theorem binomial_fibre (Λ : Window) (n : ℕ) :
    binomial Λ n (Configuration.fibre Λ.carrier n) = 1 := by
  rw [← measure_univ (μ := binomial Λ n),
    ← measure_add_measure_compl (Configuration.measurableSet_fibre Λ.measurable n),
    binomial_compl_fibre, add_zero]

theorem ae_binomial_inside (Λ : Window) (n : ℕ) :
    ∀ᵐ η ∂binomial Λ n, η ∈ Configuration.Inside Λ.carrier :=
  (ae_binomial_mem_fibre Λ n).mono (fun _ hη => hη.1)

@[simp] theorem binomial_compl_inside (Λ : Window) (n : ℕ) :
    binomial Λ n (Configuration.Inside Λ.carrier)ᶜ = 0 :=
  ae_binomial_inside Λ n

/-- Independent coordinates from a diffuse law have no collisions. -/
theorem ae_independentCoordinates_ne (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (i j : Fin n) (hij : i ≠ j) :
    ∀ᵐ x ∂independentCoordinates n μ, x i ≠ x j := by
  have hind := (ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin n => μ) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  have hmap := hind.map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  rw [(measurePreserving_eval (fun _ : Fin n => μ) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => μ) j).map_eq] at hmap
  have hne : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact ae_of_all μ (fun x => by
      change μ {y | ¬x ≠ y} = 0
      simp)
  rw [← hmap] at hne
  exact ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable hne

theorem ae_independentCoordinates_injective (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂independentCoordinates n μ, Function.Injective x := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ (fun _ _ => hij)
  · exact (ae_independentCoordinates_ne n μ i j hij).mono (fun _ hne heq => (hne heq).elim)

theorem ofTuple_simple_of_injective {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) : (Configuration.ofTuple x).Simple := by
  intro y
  by_cases hy : ∃ i, x i = y
  · obtain ⟨i, rfl⟩ := hy
    simp [Configuration.ofTuple, Measure.finsetSum_apply, Pi.single_apply, hx.eq_iff]
  · have hxy : ∀ i, x i ≠ y := by simpa using hy
    simp [Configuration.ofTuple, Measure.finsetSum_apply, hxy]

/-- Definition 2.1's diffuse binomial reference law is almost surely simple. -/
theorem ae_binomial_simple (Λ : Window) (n : ℕ) :
    ∀ᵐ η ∂binomial Λ n, η.Simple := by
  apply (ae_map_iff (Configuration.measurable_ofTuple n).aemeasurable
    Configuration.measurableSet_simple).mpr
  exact (ae_independentCoordinates_injective n (uniformOn Λ.carrier)).mono
    (fun x hx => ofTuple_simple_of_injective x hx)

@[simp] theorem binomial_nonsimple (Λ : Window) (n : ℕ) :
    binomial Λ n {η | ¬η.Simple} = 0 := ae_binomial_simple Λ n

/-- Gibbs reweighting preserves every almost-sure property of the binomial
reference law, independently of partition-function normalization. -/
theorem canonicalGibbs_absolutelyContinuous (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) :
    canonicalGibbs β Λ γ M ≪ binomial Λ (γ.count Λ.carrier) := by
  exact (withDensity_absolutelyContinuous _ _).smul_left _

theorem canonicalGibbs_probability (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) (hpos : 0 < partition β Λ γ M)
    (hfin : partition β Λ γ M < ⊤) : IsProbabilityMeasure (canonicalGibbs β Λ γ M) := by
  constructor
  rw [canonicalGibbs, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne

theorem ae_canonicalGibbs_mem_fibre (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) :
    ∀ᵐ η ∂canonicalGibbs β Λ γ M,
      η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier) :=
  (canonicalGibbs_absolutelyContinuous β Λ γ M).ae_le
    (ae_binomial_mem_fibre Λ (γ.count Λ.carrier))

theorem ae_canonicalGibbs_simple (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) : ∀ᵐ η ∂canonicalGibbs β Λ γ M, η.Simple :=
  (canonicalGibbs_absolutelyContinuous β Λ γ M).ae_le
    (ae_binomial_simple Λ (γ.count Λ.carrier))

@[simp] theorem canonicalGibbs_nonsimple (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) : canonicalGibbs β Λ γ M {η | ¬η.Simple} = 0 :=
  ae_canonicalGibbs_simple β Λ γ M

@[simp] theorem canonicalGibbs_compl_fibre (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) :
    canonicalGibbs β Λ γ M (Configuration.fibre Λ.carrier (γ.count Λ.carrier))ᶜ = 0 :=
  ae_canonicalGibbs_mem_fibre β Λ γ M

theorem ae_canonicalGibbs_inside (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) :
    ∀ᵐ η ∂canonicalGibbs β Λ γ M, η ∈ Configuration.Inside Λ.carrier :=
  (ae_canonicalGibbs_mem_fibre β Λ γ M).mono (fun _ hη => hη.1)

@[simp] theorem canonicalGibbs_compl_inside (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) :
    canonicalGibbs β Λ γ M (Configuration.Inside Λ.carrier)ᶜ = 0 :=
  ae_canonicalGibbs_inside β Λ γ M

theorem canonicalGibbs_fibre (β : ℝ) (Λ : Window) (γ : Configuration)
    (M : Configuration → ℝ) (hpos : 0 < partition β Λ γ M)
    (hfin : partition β Λ γ M < ⊤) :
    canonicalGibbs β Λ γ M (Configuration.fibre Λ.carrier (γ.count Λ.carrier)) = 1 := by
  have := canonicalGibbs_probability β Λ γ M hpos hfin
  rw [← measure_univ (μ := canonicalGibbs β Λ γ M),
    ← measure_add_measure_compl (Configuration.measurableSet_fibre Λ.measurable _),
    canonicalGibbs_compl_fibre, add_zero]

end
end SineBetaDLR

end

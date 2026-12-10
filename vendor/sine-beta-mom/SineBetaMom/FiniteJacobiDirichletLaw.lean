module

public import SineBetaMom.FiniteJacobiModifiedLaw
public import SineBetaMom.SpectralWeightGammaNormalize

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Labelled angular nodes and the n free coordinates of n+1 normalized masses. -/
abbrev JacobiDirichletSource (n : ℕ) := Angles (n + 1) × SpectralWeightCoordinates n

/-- Independent Jacobi nodes and symmetric Dirichlet(β/2) masses. -/
noncomputable def jacobiDirichletSourceLaw (β δ : ℝ) (n : ℕ) : Measure (JacobiDirichletSource n) :=
  (jacobiLaw β δ (n + 1)).prod (spectralWeightLaw (β / 2) n)

theorem jacobiDirichletSourceLaw_isProbabilityMeasure {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    IsProbabilityMeasure (jacobiDirichletSourceLaw β δ n) := by
  let _ := jacobiLaw_isProbabilityMeasure hβ.le hδ (n + 1)
  let _ := spectralWeightLaw_isProbabilityMeasure (half_pos hβ) n
  unfold jacobiDirichletSourceLaw
  infer_instance

noncomputable def spectralDirichletVerblunsky {n : ℕ} (p : JacobiDirichletSource n) : ℕ → ℂ :=
  finiteVerblunsky (fun i => unitPoint (p.1 i)) (spectralWeights p.2)

noncomputable def spectralDirichletModifiedVerblunsky {n : ℕ} (p : JacobiDirichletSource n) : ℕ → ℂ :=
  modifiedVerblunsky (spectralDirichletVerblunsky p)

theorem measurable_spectralDirichletVerblunsky {n : ℕ} (j : ℕ) :
    Measurable (fun p : JacobiDirichletSource n => spectralDirichletVerblunsky p j) := by
  apply measurable_finiteVerblunsky_of_measurable
  · intro i
    exact continuous_unitPoint.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  · intro i
    exact ((measurable_spectralWeights n).eval (a := i)).comp measurable_snd

theorem measurable_spectralDirichletModifiedVerblunsky {n : ℕ} (j : ℕ) :
    Measurable (fun p : JacobiDirichletSource n => spectralDirichletModifiedVerblunsky p j) :=
  (measurable_modifiedVerblunsky j).comp (Measurable.of_eval measurable_spectralDirichletVerblunsky)

/-- Normalizing the independent raw Gamma masses transports exactly to the
Dirichlet spectral probability law while preserving the labelled nodes. -/
theorem measurePreserving_jacobiGammaRaw_toDirichlet {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun p : SpectralGammaSource n => (p.1, (spectralGammaNormalize p.2).2))
      (jacobiGammaRawSourceLaw β δ n) (jacobiDirichletSourceLaw β δ n) := by
  let _ := jacobiLaw_isProbabilityMeasure hβ.le hδ (n + 1)
  let _ := spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) (n + 1)
  let _ := spectralWeightLaw_isProbabilityMeasure (half_pos hβ) n
  exact (MeasurePreserving.id _).prod (measurePreserving_spectralGammaProportions (half_pos hβ) n)

private theorem ae_spectralDirichletVerblunsky_comp_normalize {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiGammaRawSourceLaw β δ n,
      spectralDirichletVerblunsky (p.1, (spectralGammaNormalize p.2).2) = spectralRawVerblunsky p := by
  let _ := jacobiLaw_isProbabilityMeasure hβ.le hδ (n + 1)
  let _ := spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) (n + 1)
  have hW : MeasurePreserving Prod.snd (jacobiGammaRawSourceLaw β δ n)
      (spectralGammaRawWeightLaw (β / 2) (n + 1)) := measurePreserving_snd
  filter_upwards [hW.quasiMeasurePreserving.ae (spectralGammaRawWeightLaw_ae_positive (half_pos hβ) _)]
    with p hp
  have hs : 0 < ∑ i, p.2 i :=
    Finset.sum_pos (fun i _ => hp i (mem_univ i)) Finset.univ_nonempty
  funext j
  exact finiteVerblunsky_spectralGammaNormalize _ hs.ne' j

/-- Li–Valkó Theorem 6 for a real nonnegative tilt, in exact normalized
Dirichlet spectral coordinates. Every coordinate, including the last unit
coefficient, has its stated Θ law independently of the other coordinates. -/
theorem measurePreserving_spectralDirichletModifiedVerblunsky_jacobi {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun (p : JacobiDirichletSource n) (j : Fin (n + 1)) =>
      spectralDirichletModifiedVerblunsky p j.val) (jacobiDirichletSourceLaw β δ n)
      (Measure.pi fun j : Fin (n + 1) => finiteJacobiCoefficientLaw β δ j) := by
  let Q (p : SpectralGammaSource n) : JacobiDirichletSource n :=
    (p.1, (spectralGammaNormalize p.2).2)
  let F (p : JacobiDirichletSource n) (j : Fin (n + 1)) :=
    spectralDirichletModifiedVerblunsky p j.val
  have hQ := measurePreserving_jacobiGammaRaw_toDirichlet hβ hδ n
  have hF : Measurable F := Measurable.of_eval fun j => measurable_spectralDirichletModifiedVerblunsky j.val
  refine ⟨hF, ?_⟩
  rw [← hQ.map_eq, Measure.map_map hF hQ.measurable]
  have hEq : (F ∘ Q) =ᵐ[jacobiGammaRawSourceLaw β δ n]
      (fun p j => spectralRawModifiedVerblunsky p j.val) := by
    filter_upwards [ae_spectralDirichletVerblunsky_comp_normalize hβ hδ n] with p hp
    funext j
    change modifiedVerblunsky (spectralDirichletVerblunsky (Q p)) j.val =
      modifiedVerblunsky (spectralRawVerblunsky p) j.val
    rw [hp]
  rw [Measure.map_congr hEq]
  exact (measurePreserving_spectralRawModifiedVerblunsky_jacobi hβ hδ n).map_eq

/-- The angular marginal remains the labelled circular Jacobi ensemble. -/
theorem measurePreserving_jacobiDirichlet_angles {β δ : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving Prod.fst (jacobiDirichletSourceLaw β δ n) (jacobiLaw β δ (n + 1)) := by
  let _ := spectralWeightLaw_isProbabilityMeasure (half_pos hβ) n
  exact measurePreserving_fst

private theorem ae_jacobiDirichlet_regular {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiDirichletSourceLaw β δ n,
      Function.Injective (fun i => unitPoint (p.1 i)) ∧
      (∀ i, 0 < spectralWeights p.2 i) ∧ characteristic p.1 1 ≠ 0 := by
  let _ := jacobiLaw_isProbabilityMeasure hβ.le hδ (n + 1)
  let _ := spectralWeightLaw_isProbabilityMeasure (half_pos hβ) n
  have hF := measurePreserving_jacobiDirichlet_angles (δ := δ) hβ n
  have hW : MeasurePreserving Prod.snd (jacobiDirichletSourceLaw β δ n)
      (spectralWeightLaw (β / 2) n) := measurePreserving_snd
  have hAc := (jacobiLaw_ac β δ (n + 1)).ae_le
  filter_upwards [hF.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_open_chart (n + 1))),
    hF.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_distinct (n + 1))),
    hF.quasiMeasurePreserving.ae (hAc (characteristic_one_ne_zero_ae (n + 1))),
    hW.quasiMeasurePreserving.ae (spectralWeightLaw_ae_spectralSimplex (β / 2) n)] with p hp hd hc hw
  have hθ (i : Fin (n + 1)) : p.1 i ∈ angleInterval := ⟨(hp i).1.le, (hp i).2⟩
  exact ⟨fun i j hij => hd (unitPoint_injOn (hθ i) (hθ j) hij),
    (spectralWeights_pos_iff p.2).mpr hw, hc⟩

private theorem spectralDirichletVerblunsky_monic_eval {n : ℕ} {p : JacobiDirichletSource n}
    (hD : Function.Injective (fun i => unitPoint (p.1 i)))
    (hW : ∀ i, 0 < spectralWeights p.2 i) (z : ℂ) :
    szegoPhi (spectralDirichletVerblunsky p) (n + 1) z = ∏ j, (z - unitPoint (p.1 j)) := by
  rw [show szegoPhi (spectralDirichletVerblunsky p) (n + 1) z =
    (finiteOPUCPolynomial (fun i => unitPoint (p.1 i)) (spectralWeights p.2) (n + 1)).eval z from
      (finiteOPUCPolynomial_eval _ _ _ _).symm,
    finiteOPUCPolynomial_terminal (Nat.succ_pos _) (fun i => norm_unitPoint (p.1 i)) hD hW]
  simp only [eval_prod, eval_sub, eval_X, eval_C]

private theorem spectralDirichletVerblunsky_phi_at_one_ne_zero {n : ℕ} {p : JacobiDirichletSource n}
    (hD : Function.Injective (fun i => unitPoint (p.1 i)))
    (hW : ∀ i, 0 < spectralWeights p.2 i) (hChar : characteristic p.1 1 ≠ 0) :
    ∀ j ≤ n + 1, szegoPhi (spectralDirichletVerblunsky p) j 1 ≠ 0 := by
  have hPrefix (j : ℕ) (hj : j ≤ n) : szegoPhi (spectralDirichletVerblunsky p) j 1 ≠ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : ‖modifiedVerblunsky (spectralDirichletVerblunsky p) j‖ < 1 := by
        rw [norm_modifiedVerblunsky]
        exact norm_finiteVerblunsky_lt_one (fun i => norm_unitPoint (p.1 i)) hD hW (by omega)
      rw [szegoPhi_succ_one_factor]
      refine mul_ne_zero (ih (by omega)) (sub_ne_zero.mpr ?_)
      intro h
      rw [← h, norm_one] at hlt
      exact (lt_irrefl 1) hlt
  intro j hj
  by_cases h : j ≤ n
  · exact hPrefix j h
  · obtain rfl : j = n + 1 := by omega
    rw [spectralDirichletVerblunsky_monic_eval hD hW]
    intro hZero
    apply hChar
    have hNorm : ‖∏ j, ((1 : ℂ) - unitPoint (p.1 j))‖ = ‖characteristic p.1 1‖ := by
      simp only [characteristic, norm_prod, one_mul]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [unitPoint_zero, one_mul] using norm_sub_unitPoint 0 (p.1 i)
    apply norm_eq_zero.mp
    rw [← hNorm, hZero, norm_zero]

/-- On one probability-one event, the normalized characteristic polynomial
agrees at every complex point with the deformed Szegő recurrence. -/
theorem ae_jacobiDirichlet_polynomial_eq_modifiedSzego {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiDirichletSourceLaw β δ n, ∀ z : ℂ,
      q p.1 z = (modifiedSzegoPair (spectralDirichletModifiedVerblunsky p) z (n + 1)).1 := by
  filter_upwards [ae_jacobiDirichlet_regular hβ hδ n] with p hp z
  have hNorm := modifiedSzegoPair_eq_normalized (spectralDirichletVerblunsky p) z
    (spectralDirichletVerblunsky_phi_at_one_ne_zero hp.1 hp.2.1 hp.2.2)
  change q p.1 z = (modifiedSzegoPair (modifiedVerblunsky (spectralDirichletVerblunsky p)) z (n + 1)).1
  rw [hNorm, q, Finset.prod_div_distrib,
    spectralDirichletVerblunsky_monic_eval hp.1 hp.2.1,
    spectralDirichletVerblunsky_monic_eval hp.1 hp.2.1]

end SineBetaMom

end

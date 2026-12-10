module

public import CollisionNoncollision.CoreLocality
public import SineBetaDLR.CountingIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic

                                                                                 
                                                                        
                                                                           
                                                                               
                                                                     

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set SineBetaDLR
open scoped Classical ContDiff ENNReal Topology

noncomputable section

/-- Remove one copy of an occupied site. The empty-site branch is outside the particle sum. -/
noncomputable def removeParticle (γ : Configuration) (x : ℝ) : Configuration :=
  if hx : 1 ≤ γ.measure {x} then
    have hle : Measure.dirac x ≤ γ.measure := by
      apply Measure.le_iff.mpr
      intro s _
      by_cases hxs : x ∈ s
      · rw [Measure.dirac_apply_of_mem hxs]
        exact hx.trans (measure_mono (singleton_subset_iff.mpr hxs))
      · simp [Measure.dirac_apply, hxs]
    ⟨γ.measure - Measure.dirac x, by
      intro s hs hb
      obtain ⟨n, hn⟩ := γ.naturalMass s hs hb
      rw [Measure.sub_apply hs hle, hn]
      by_cases hxs : x ∈ s
      · rw [Measure.dirac_apply_of_mem hxs]
        exact ⟨n - 1, by simp⟩
      · exact ⟨n, by simp [Measure.dirac_apply, hxs]⟩⟩
  else γ

noncomputable def particleGradient (F : Configuration → ℝ) (γ : Configuration)
    (x : ℝ) : ℝ :=
  deriv (fun y => (F ((removeParticle γ x).add (Configuration.ofTuple (fun _ : Fin 1 => y))))) x


private theorem ofTuple_measure_eq_erase_add {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (Configuration.ofTuple x).measure =
      (∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)) + Measure.dirac (x i) := by
  exact (Finset.sum_erase_add Finset.univ (fun j => Measure.dirac (x j)) (Finset.mem_univ i)).symm

/-- Removing one copy of a labelled particle and inserting a new one updates exactly that
label. This statement also counts coincident labels and exterior particles correctly. -/
theorem removeParticle_add_ofTuple_update {n : ℕ} (η : Configuration)
    (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    (removeParticle (η.add (Configuration.ofTuple x)) (x i)).add
      (Configuration.ofTuple (fun _ : Fin 1 => y)) =
      η.add (Configuration.ofTuple (Function.update x i y)) := by
  have hμ : (η.add (Configuration.ofTuple x)).measure =
      (η.measure + ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)) + Measure.dirac (x i) := by
    change η.measure + (Configuration.ofTuple x).measure = _
    rw [ofTuple_measure_eq_erase_add, add_assoc]
  have hocc : 1 ≤ (η.add (Configuration.ofTuple x)).measure {x i} := by
    rw [hμ, Measure.add_apply]
    simp
  have hup : (Configuration.ofTuple (Function.update x i y)).measure =
      (∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)) + Measure.dirac y := by
    rw [ofTuple_measure_eq_erase_add, Function.update_self]
    apply congrArg (fun ν : Measure ℝ => ν + Measure.dirac y)
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  apply Configuration.ext_measure
  unfold removeParticle
  rw [dite_eq_left hocc]
  change ((η.add (Configuration.ofTuple x)).measure - Measure.dirac (x i)) +
    (Configuration.ofTuple (fun _ : Fin 1 => y)).measure =
      η.measure + (Configuration.ofTuple (Function.update x i y)).measure
  rw [hμ, Measure.add_sub_cancel, hup]
  simp only [Configuration.ofTuple, Fin.sum_univ_one]
  rw [add_assoc]

                                                                                             
theorem particleGradient_eq_sector_deriv {n : ℕ} (F : Configuration → ℝ)
    (η : Configuration) (x : Fin n → ℝ) (i : Fin n) :
    particleGradient F (η.add (Configuration.ofTuple x)) (x i) =
      deriv (fun y => F (η.add (Configuration.ofTuple (Function.update x i y)))) (x i) := by
  unfold particleGradient
  congr 1
  funext y
  rw [removeParticle_add_ofTuple_update]

/-- The interior gradient energy is a finite part of the full particle counting energy. -/
theorem sector_gradient_energy_le {n : ℕ} (F : Configuration → ℝ)
    (η : Configuration) (x : Fin n → ℝ) :
    (∑ i, ENNReal.ofReal (|deriv (fun y =>
      F (η.add (Configuration.ofTuple (Function.update x i y)))) (x i)| ^ 2)) ≤
      ∫⁻ u, ENNReal.ofReal (|particleGradient F (η.add (Configuration.ofTuple x)) u| ^ 2)
        ∂(η.add (Configuration.ofTuple x)).measure := by
  simp_rw [← particleGradient_eq_sector_deriv]
  change _ ≤ ∫⁻ u, ENNReal.ofReal (|particleGradient F (η.add (Configuration.ofTuple x)) u| ^ 2)
    ∂(η.measure + (Configuration.ofTuple x).measure)
  rw [lintegral_add_measure]
  change _ ≤ _ + ∫⁻ u, ENNReal.ofReal (|particleGradient F (η.add (Configuration.ofTuple x)) u| ^ 2)
    ∂(∑ i, Measure.dirac (x i))
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_dirac]
  exact le_add_self

/-- Differentiability in sector coordinates identifies the particle gradient with the
corresponding component of the Fréchet derivative. -/
theorem particleGradient_eq_sector_fderiv {n : ℕ} (F : Configuration → ℝ)
    (η : Configuration) (x : Fin n → ℝ) (i : Fin n)
    (hF : DifferentiableAt ℝ (fun z : Fin n → ℝ => F (η.add (Configuration.ofTuple z))) x) :
    particleGradient F (η.add (Configuration.ofTuple x)) (x i) =
      fderiv ℝ (fun z : Fin n → ℝ => F (η.add (Configuration.ofTuple z))) x
        (Pi.single i 1) := by
  rw [particleGradient_eq_sector_deriv]
  have hu := hasDerivAt_update x i (x i)
  have hh := hF.hasFDerivAt.comp_hasDerivAt_of_eq (x i) hu (Function.update_eq_self i x).symm
  have hfun : ((fun z : Fin n → ℝ => F (η.add (Configuration.ofTuple z))) ∘
      Function.update x i) = (fun y => F (η.add (Configuration.ofTuple (Function.update x i y)))) := rfl
  rw [hfun] at hh
  exact hh.deriv


/-- The multiplicity is jointly measurable in the configuration and the site. -/
theorem measurable_particleMultiplicity :
    Measurable (fun p : Configuration × ℝ => p.1.measure {p.2}) := by
  let κ : Kernel (Configuration × ℝ) ℝ := countingKernel.comap Prod.fst measurable_fst
  let D : Set ((Configuration × ℝ) × ℝ) := {p | p.2 = p.1.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_snd measurable_fst.snd
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hD

private theorem dirac_le_measure_of_occupied (γ : Configuration) (x : ℝ)
    (hx : 1 ≤ γ.measure {x}) : Measure.dirac x ≤ γ.measure := by
  apply Measure.le_iff.mpr
  intro S hS
  by_cases h : x ∈ S
  · rw [Measure.dirac_apply_of_mem h]
    exact hx.trans (measure_mono (singleton_subset_iff.mpr h))
  · simp [Measure.dirac_apply' _ hS, h]

/-- Removal of one copy at an occupied site is Borel in both variables. -/
theorem measurable_removeParticle : Measurable (fun p : Configuration × ℝ => removeParticle p.1 p.2) := by
  apply Configuration.measurable_of_measure
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hOccupied : MeasurableSet {p : Configuration × ℝ | 1 ≤ p.1.measure {p.2}} :=
    measurableSet_le measurable_const measurable_particleMultiplicity
  have hγ : Measurable (fun p : Configuration × ℝ => p.1.measure S) :=
    (Configuration.measurable_apply hS).comp measurable_fst
  have hx : Measurable (fun p : Configuration × ℝ => Measure.dirac p.2 S) :=
    (Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp measurable_snd)
  have hBranch : (fun p : Configuration × ℝ => (removeParticle p.1 p.2).measure S) =
      fun p => if 1 ≤ p.1.measure {p.2} then p.1.measure S - Measure.dirac p.2 S else p.1.measure S := by
    funext p
    by_cases h : 1 ≤ p.1.measure {p.2}
    · rw [ite_eq_left h]
      have hEval : (removeParticle p.1 p.2).measure = p.1.measure - Measure.dirac p.2 := by
        simp [removeParticle, h]
      rw [hEval, Measure.sub_apply hS (dirac_le_measure_of_occupied p.1 p.2 h)]
    · simp [removeParticle, h]
  rw [hBranch]
  exact Measurable.ite hOccupied (hγ.sub hx) hγ

private theorem measurable_singletonTuple :
    Measurable (fun y : ℝ => Configuration.ofTuple (fun _ : Fin 1 => y)) :=
  (Configuration.measurable_ofTuple 1).comp (Measurable.of_eval fun _ => measurable_id)

/-- Jointly measurable real observables have jointly measurable particle gradients
where every reset section is differentiable at its marked position. -/
theorem measurable_particleGradient_of_differentiableAt {F : Configuration → ℝ}
    (hF : Measurable F)
    (hDiff : ∀ γ : Configuration, ∀ x : ℝ, DifferentiableAt ℝ
      (fun y => F ((removeParticle γ x).add (Configuration.ofTuple (fun _ : Fin 1 => y)))) x) :
    Measurable (fun p : Configuration × ℝ => particleGradient F p.1 p.2) := by
  let g : (Configuration × ℝ) × ℝ → ℝ := fun p =>
    F ((removeParticle p.1.1 p.1.2).add (Configuration.ofTuple (fun _ : Fin 1 => p.2)))
  have hg : Measurable g := hF.comp (Configuration.measurable_add.comp
    ((measurable_removeParticle.comp measurable_fst).prodMk (measurable_singletonTuple.comp measurable_snd)))
  let step : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hStep : Tendsto step atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
    exact Eventually.of_forall fun n => ne_of_gt (by dsimp [step]; positivity)
  let q : ℕ → (Configuration × ℝ) → ℝ := fun n p =>
    (step n)⁻¹ * (g (p, p.2 + step n) - g (p, p.2))
  have hq (n : ℕ) : Measurable (q n) := measurable_const.mul
    ((hg.comp (measurable_id.prodMk (measurable_snd.add_const (step n)))).sub
      (hg.comp (measurable_id.prodMk measurable_snd)))
  apply measurable_of_tendsto_metrizable hq
  apply tendsto_pi_nhds.mpr
  intro p
  have h := ((hDiff p.1 p.2).hasDerivAt.tendsto_slope_zero).comp hStep
  simpa only [Function.comp_def, smul_eq_mul, q, g, particleGradient] using h

/-- Adding a movable atom to a fixed locally finite configuration gives a
smooth section. The finite tuple can include coincident labels. -/
theorem IsLocalSmooth.differentiableAt_add_singletonTuple {F : Configuration → ℝ} (hF : IsLocalSmooth F)
    (γ : Configuration) (x : ℝ) :
    DifferentiableAt ℝ (fun y => F (γ.add (Configuration.ofTuple (fun _ : Fin 1 => y)))) x := by
  let s := |x| + 1
  have hs : 0 < s := by dsimp [s]; positivity
  let W := Ioo (-s) s
  have hW : MeasurableSet W := measurableSet_Ioo
  have hBound : Bornology.IsBounded W := Metric.isBounded_Ioo _ _
  have hMem : x ∈ W := by
    change -s < x ∧ x < s
    exact abs_lt.mp (lt_add_one |x|)
  let η := γ.restrict Wᶜ hW.compl
  let n := γ.count W
  obtain ⟨u, hu⟩ := Configuration.exists_tuple_of_mem_fibre hW (γ.restrict_fibre hW hBound)
  let v : Fin n → ℝ := fun i => (u i).val
  have hVRep : Configuration.ofTuple v = γ.restrict W hW := hu
  have hRep : γ.measure = η.measure + (Configuration.ofTuple v).measure := by
    rw [hVRep]
    exact (Measure.restrict_compl_add_restrict hW).symm
  let f : (Fin (n + 1) → ℝ) → ℝ := fun y => F (η.add (Configuration.ofTuple y))
  let h : ℝ → (Fin (n + 1) → ℝ) := fun y => Fin.cons y v
  have hSmooth : ContDiffOn ℝ ∞ f {y | ∀ i, y i ∈ W} := by
    have hf₀ := hF.2.2 s hs γ (n + 1)
    change ContDiffOn ℝ ∞ (fun y => F ((exterior s γ).add (Configuration.ofTuple y)))
      (windowTuples s (n + 1)) at hf₀
    simpa [f, exterior, η, W, window, windowTuples, Set.pi] using hf₀
  have hh : ContDiff ℝ ∞ h := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ContDiff ℝ ∞ (@id ℝ)
      exact contDiff_id
    · simpa [h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => v j))
  have hMaps : MapsTo h W {y | ∀ i, y i ∈ W} := by
    intro y hy i
    exact Fin.cases (by simpa [h] using hy) (fun j => by simp [h, v]) i
  have hDeriv : DifferentiableAt ℝ (f ∘ h) x :=
    ((hSmooth.comp hh.contDiffOn hMaps).differentiableOn (by norm_num) x hMem).differentiableAt
      (isOpen_Ioo.mem_nhds hMem)
  have hIdentity : (fun y => F (γ.add (Configuration.ofTuple (fun _ : Fin 1 => y)))) = f ∘ h := by
    funext y
    apply congrArg F
    apply Configuration.ext_measure
    change γ.measure + (∑ i : Fin 1, Measure.dirac ((fun _ : Fin 1 => y) i)) =
      η.measure + (∑ i : Fin (n + 1), Measure.dirac (Fin.cons y v i))
    rw [hRep, Fin.sum_univ_one, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Configuration.ofTuple]
    ac_rfl
  rwa [hIdentity]

                                                                                              
theorem IsLocalSmooth.measurable_particleGradient {F : Configuration → ℝ} (hF : IsLocalSmooth F) :
    Measurable (fun p : Configuration × ℝ => particleGradient F p.1 p.2) :=
  measurable_particleGradient_of_differentiableAt (measurable_of_isLocal hF.1) fun γ x =>
    hF.differentiableAt_add_singletonTuple (removeParticle γ x) x

theorem IsLocalSmooth.measurable_particleEnergyDensity {F : Configuration → ℝ} (hF : IsLocalSmooth F) :
    Measurable (fun p : Configuration × ℝ => ENNReal.ofReal (|particleGradient F p.1 p.2| ^ 2)) :=
  ((continuous_abs.measurable.comp hF.measurable_particleGradient).pow_const (2 : ℕ)).ennreal_ofReal

/-- The integrand in the outer integral defining `preEnergy` is Borel. -/
theorem IsLocalSmooth.measurable_particleEnergy {F : Configuration → ℝ} (hF : IsLocalSmooth F) :
    Measurable (fun γ : Configuration => ∫⁻ x,
      ENNReal.ofReal (|particleGradient F γ x| ^ 2) ∂γ.measure) :=
  hF.measurable_particleEnergyDensity.lintegral_kernel_prod_right' (κ := countingKernel)


end
end CollisionNoncollision

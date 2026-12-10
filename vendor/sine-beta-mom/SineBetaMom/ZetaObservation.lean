module

public import SineBetaMom.SinePhaseTransport
public import SineBetaMom.CouplingTransfer
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private def symmetricWindow (R : ℝ) : Set ℝ := {x | |x| < R}

private theorem measurableSet_symmetricWindow (R : ℝ) : MeasurableSet (symmetricWindow R) :=
  measurableSet_lt (continuous_abs.measurable) measurable_const

private noncomputable def zetaFactor (z : ℂ) (x : ℝ) : ℂ := 1 - z / (x : ℂ)

private theorem measurable_zetaFactor (z : ℂ) : Measurable (zetaFactor z) := by
  unfold zetaFactor
  fun_prop

private noncomputable def windowSignedIntegral (R : ℝ) (f : ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  (∫⁻ x, (symmetricWindow R).indicator (fun x => ENNReal.ofReal (f x)) x ∂μ).toReal -
    (∫⁻ x, (symmetricWindow R).indicator (fun x => ENNReal.ofReal (-f x)) x ∂μ).toReal

private theorem measurable_windowSignedIntegral (R : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (windowSignedIntegral R f) := by
  unfold windowSignedIntegral
  exact ((Measure.measurable_lintegral
    (hf.ennreal_ofReal.indicator (measurableSet_symmetricWindow R))).ennreal_toReal).sub
    ((Measure.measurable_lintegral
      (hf.neg.ennreal_ofReal.indicator (measurableSet_symmetricWindow R))).ennreal_toReal)

private theorem window_lintegral_eq_finset {s : Set ℝ} (R : ℝ)
    (h : (s ∩ symmetricWindow R).Finite) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, (symmetricWindow R).indicator f x ∂(Measure.count.restrict s)) =
      ∑ x ∈ h.toFinset, f x := by
  have hs : ((h.toFinset : Finset ℝ) : Set ℝ) = symmetricWindow R ∩ s := by
    rw [h.coe_toFinset, inter_comm]
  rw [lintegral_indicator (measurableSet_symmetricWindow R), Measure.restrict_restrict
    (measurableSet_symmetricWindow R), ← hs, lintegral_finset]
  simp

private theorem toReal_sum_ofReal_eq_sum_max (s : Finset ℝ) (f : ℝ → ℝ) :
    (∑ x ∈ s, ENNReal.ofReal (f x)).toReal = ∑ x ∈ s, max (f x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top), ih, ENNReal.toReal_ofReal']

private theorem windowSignedIntegral_eq_finset {s : Set ℝ} (R : ℝ)
    (h : (s ∩ symmetricWindow R).Finite) (f : ℝ → ℝ) :
    windowSignedIntegral R f (Measure.count.restrict s) = ∑ x ∈ h.toFinset, f x := by
  rw [windowSignedIntegral, window_lintegral_eq_finset R h,
    window_lintegral_eq_finset R h, toReal_sum_ofReal_eq_sum_max,
    toReal_sum_ofReal_eq_sum_max, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => max_zero_sub_max_neg_zero_eq_self (f x)

/-- The symmetric product recovered from the counting observation on a bounded window.
The two signed integrals give the sum of the factor logarithms. A zero factor
is detected before applying the exponential. -/
noncomputable def observedTruncatedZeta (μ : Measure ℝ) (R : ℝ) (z : ℂ) : ℂ :=
  if μ (symmetricWindow R ∩ {x | zetaFactor z x = 0}) = 0 then
    Complex.exp ((windowSignedIntegral R (fun x => (Complex.log (zetaFactor z x)).re) μ : ℂ) +
      (windowSignedIntegral R (fun x => (Complex.log (zetaFactor z x)).im) μ : ℂ) * Complex.I)
  else 0

private theorem measurableSet_zeroFactor (z : ℂ) : MeasurableSet {x | zetaFactor z x = 0} :=
  (measurable_zetaFactor z) (measurableSet_singleton (0 : ℂ))

theorem measurable_observedTruncatedZeta (R : ℝ) (z : ℂ) :
    Measurable (fun μ : Measure ℝ => observedTruncatedZeta μ R z) := by
  unfold observedTruncatedZeta
  have hLog := Complex.measurable_log.comp (measurable_zetaFactor z)
  have hRe := measurable_windowSignedIntegral R (Complex.continuous_re.measurable.comp hLog)
  have hIm := measurable_windowSignedIntegral R (Complex.continuous_im.measurable.comp hLog)
  have hCondition := (Measure.measurable_coe
      ((measurableSet_symmetricWindow R).inter (measurableSet_zeroFactor z)))
    (measurableSet_singleton (0 : ℝ≥0∞))
  refine Measurable.ite hCondition (Complex.continuous_exp.measurable.comp ?_) measurable_const
  exact (Complex.measurable_ofReal.comp hRe).add ((Complex.measurable_ofReal.comp hIm).mul_const _)

private theorem no_zeroFactor_iff {s : Set ℝ} (R : ℝ) (z : ℂ)
    (h : (s ∩ symmetricWindow R).Finite) :
    (Measure.count.restrict s) (symmetricWindow R ∩ {x | zetaFactor z x = 0}) = 0 ↔
      ∀ x ∈ h.toFinset, zetaFactor z x ≠ 0 := by
  rw [Measure.restrict_apply ((measurableSet_symmetricWindow R).inter (measurableSet_zeroFactor z)),
    Measure.count_eq_zero_iff]
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h.mem_toFinset]
  exact ⟨fun H x hx hxz => H x ⟨⟨hx.2, hxz⟩, hx.1⟩, fun H x hx => H x ⟨hx.2, hx.1.1⟩ hx.1.2⟩

theorem observedTruncatedZeta_eq_truncatedZeta (P : PhaseModel) (ω : P.Sample) (R : ℝ) (z : ℂ)
    (hLocal : (phasePoints P ω ∩ Icc (-R) R).Finite) :
    observedTruncatedZeta (phasePointObservation P ω) R z = truncatedZeta P ω R z := by
  have h : (phasePoints P ω ∩ symmetricWindow R).Finite := hLocal.subset fun x hx =>
    ⟨hx.1, ⟨(abs_lt.mp hx.2).1.le, (abs_lt.mp hx.2).2.le⟩⟩
  have hMeasure : phasePointObservation P ω = Measure.count.restrict (phasePoints P ω) := by
    ext A hA
    rw [phasePointObservation_apply P ω hA, Measure.restrict_apply hA, measure_count_eq_encard, inter_comm A]
    rfl
  have h' : (phasePoints P ω ∩ {x : ℝ | |x| < R}).Finite := h
  rw [hMeasure]
  rw [truncatedZeta, symmetricTruncation, dite_eq_left h']
  unfold observedTruncatedZeta
  rw [if_congr (no_zeroFactor_iff R z h) rfl rfl]
  split_ifs with hzero
  · rw [windowSignedIntegral_eq_finset R h, windowSignedIntegral_eq_finset R h]
    have he : ((∑ x ∈ h.toFinset, (Complex.log (zetaFactor z x)).re : ℝ) : ℂ) +
        ((∑ x ∈ h.toFinset, (Complex.log (zetaFactor z x)).im : ℝ) : ℂ) * Complex.I =
        ∑ x ∈ h.toFinset, Complex.log (zetaFactor z x) := by
      rw [← Complex.re_sum, ← Complex.im_sum, Complex.re_add_im]
    rw [he, Complex.exp_sum]
    exact Finset.prod_congr rfl fun x hx => Complex.exp_log (hzero x hx)
  · exact (not_ne_iff.mp (Finset.prod_ne_zero_iff.not.mpr hzero)).symm

/-- The Zeta observation as a measurable product limit at each spectral coordinate. -/
noncomputable def zetaObservation (μ : Measure ℝ) (z : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => observedTruncatedZeta μ (n : ℝ) z

theorem measurable_zetaObservation : Measurable zetaObservation := by
  apply Measurable.of_eval
  intro z
  exact (StronglyMeasurable.limUnder (l := atTop) fun n : ℕ =>
    (measurable_observedTruncatedZeta (n : ℝ) z).stronglyMeasurable).measurable

theorem ae_zetaObservation_eq {β δ : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β δ) (hζ : IsZeta P ζ) :
    (fun ω => zetaObservation (phasePointObservation P ω)) =ᵐ[P.law] ζ := by
  rcases hP with ⟨_, _, _, _, _, _, _, hLocal⟩
  filter_upwards [hζ.2, hLocal] with ω hprod hL
  funext z
  have hT := (hprod.2.2.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have hN := hT.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  change zetaObservation (phasePointObservation P ω) z = _
  unfold zetaObservation
  rw [show (fun n : ℕ => observedTruncatedZeta (phasePointObservation P ω) (n : ℝ) z) =
      (fun n : ℕ => truncatedZeta P ω (n : ℝ) z) by
    funext n
    exact observedTruncatedZeta_eq_truncatedZeta P ω n z (hL.2 n)]
  exact hN.limUnder_eq

/-- Equality of phase counting-observation laws implies equality of the zeta laws
in the product sigma-algebra. -/
theorem zeta_map_eq_of_phasePointObservation_law_eq
    {β δ : ℝ} {P Q : PhaseModel} {ζ : P.Sample → ℂ → ℂ} {ξ : Q.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β δ) (hQ : IsPhaseModel Q β δ) (hζ : IsZeta P ζ) (hξ : IsZeta Q ξ)
    (hLaw : P.law.map (phasePointObservation P) = Q.law.map (phasePointObservation Q)) :
    P.law.map ζ = Q.law.map ξ := by
  rw [← Measure.map_congr (ae_zetaObservation_eq hP hζ),
    ← Measure.map_congr (ae_zetaObservation_eq hQ hξ)]
  change P.law.map (zetaObservation ∘ phasePointObservation P) =
    Q.law.map (zetaObservation ∘ phasePointObservation Q)
  rw [← Measure.map_map measurable_zetaObservation (measurable_phasePointObservation hP),
    ← Measure.map_map measurable_zetaObservation (measurable_phasePointObservation hQ), hLaw]

private theorem continuousMap_measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace C(ℂ, ℂ)) =
      (inferInstance : MeasurableSpace (ℂ → ℂ)).comap (fun f : C(ℂ, ℂ) => (f : ℂ → ℂ)) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, Function.comp_def]

/-- Equality in the product sigma-algebra identifies the laws of the continuous
versions in the Borel sigma-algebra of the compact-open topology. -/
theorem compactOpenZeta_map_eq_of_phasePointObservation_law_eq
    {β δ : ℝ} {P Q : PhaseModel} {ζ : P.Sample → ℂ → ℂ} {ξ : Q.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β δ) (hQ : IsPhaseModel Q β δ) (hζ : IsZeta P ζ) (hξ : IsZeta Q ξ)
    (hLaw : P.law.map (phasePointObservation P) = Q.law.map (phasePointObservation Q))
    {Z : P.Sample → C(ℂ, ℂ)} {X : Q.Sample → C(ℂ, ℂ)} (hZ : Measurable Z) (hX : Measurable X)
    (hZeq : ∀ᵐ ω ∂P.law, (Z ω : ℂ → ℂ) = ζ ω)
    (hXeq : ∀ᵐ ω ∂Q.law, (X ω : ℂ → ℂ) = ξ ω) :
    P.law.map Z = Q.law.map X := by
  let coeFn := fun f : C(ℂ, ℂ) => (f : ℂ → ℂ)
  have hCoe : Measurable coeFn := Measurable.of_eval ContinuousMap.measurable_eval
  have hLaw' : (P.law.map Z).map coeFn = (Q.law.map X).map coeFn := by
    rw [Measure.map_map hCoe hZ, Measure.map_map hCoe hX]
    change P.law.map (fun ω => (Z ω : ℂ → ℂ)) = Q.law.map (fun ω => (X ω : ℂ → ℂ))
    rw [Measure.map_congr hZeq, Measure.map_congr hXeq]
    exact zeta_map_eq_of_phasePointObservation_law_eq hP hQ hζ hξ hLaw
  ext A hA
  have hA' : MeasurableSet[(inferInstance : MeasurableSpace (ℂ → ℂ)).comap coeFn] A := by
    rw [← continuousMap_measurableSpace_eq_comap]
    exact hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  rw [← Measure.map_apply hCoe hB, ← Measure.map_apply hCoe hB, hLaw']

end SineBetaMom

end

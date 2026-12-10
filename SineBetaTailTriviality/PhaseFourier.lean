module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! Analytic bridges for the qualitative count-clustering input to the
correlation proof in arXiv:2610.10849v1, pp. 16–17. Mixed Fourier tests give
weak phase-and-driver convergence and, after adjoining the terminal angle,
the independent pair of angles used in the count limits. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Topology RealInnerProductSpace

namespace SineBetaTailTriviality

variable {T : ℝ} [Fact (0 < T)]

section BoundedMark

variable {E : Type*} [MeasurableSpace E]

private theorem integrable_phase_mul_mark (ρ : ProbabilityMeasure (AddCircle T × E))
    (f : C(AddCircle T, ℂ)) {g : E → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B) :
    Integrable (fun z : AddCircle T × E => f z.1 * g z.2) (ρ : Measure (AddCircle T × E)) := by
  apply Integrable.of_bound ((f.continuous.measurable.comp measurable_fst).mul
    (hg.comp measurable_snd)).aestronglyMeasurable (‖f‖ * B)
  apply ae_of_all
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
  gcongr
  · exact ContinuousMap.norm_coe_le_norm f z.1
  · exact hB z.2

private theorem norm_integral_phase_mul_mark_sub_le (ρ : ProbabilityMeasure (AddCircle T × E))
    (f w : C(AddCircle T, ℂ)) {g : E → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B) :
    ‖(∫ z, f z.1 * g z.2 ∂(ρ : Measure (AddCircle T × E))) -
      ∫ z, w z.1 * g z.2 ∂(ρ : Measure (AddCircle T × E))‖ ≤ ‖f - w‖ * B := by
  rw [← integral_sub (integrable_phase_mul_mark ρ f hg hB)
    (integrable_phase_mul_mark ρ w hg hB)]
  have hPoint (z : AddCircle T × E) :
      ‖f z.1 * g z.2 - w z.1 * g z.2‖ ≤ ‖f - w‖ * B := by
    rw [← sub_mul, norm_mul]
    gcongr
    · exact ContinuousMap.norm_coe_le_norm (f - w) z.1
    · exact hB z.2
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const
    (ae_of_all (ρ : Measure (AddCircle T × E)) hPoint)

/-- Uniform Fourier density extends mixed integral convergence to every
continuous function of the phase, with a fixed bounded measurable mark. -/
theorem tendsto_phase_mul_mark_of_fourier {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (AddCircle T × E)} {μ₀ : ProbabilityMeasure (AddCircle T × E)}
    {g : E → ℂ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B)
    (hFourier : ∀ m : ℤ, Tendsto
      (fun r => ∫ z, fourier m z.1 * g z.2 ∂(μ r : Measure (AddCircle T × E))) l
      (𝓝 (∫ z, fourier m z.1 * g z.2 ∂(μ₀ : Measure (AddCircle T × E)))))
    (f : C(AddCircle T, ℂ)) :
    Tendsto (fun r => ∫ z, f z.1 * g z.2 ∂(μ r : Measure (AddCircle T × E))) l
      (𝓝 (∫ z, f z.1 * g z.2 ∂(μ₀ : Measure (AddCircle T × E)))) := by
  let S := Submodule.span ℂ (range (@fourier T))
  let J (ρ : ProbabilityMeasure (AddCircle T × E)) (w : C(AddCircle T, ℂ)) :=
    ∫ z, w z.1 * g z.2 ∂(ρ : Measure (AddCircle T × E))
  have hAdd (ρ : ProbabilityMeasure (AddCircle T × E)) (u v : C(AddCircle T, ℂ)) :
      J ρ (u + v) = J ρ u + J ρ v := by
    simp only [J, ContinuousMap.add_apply, add_mul]
    exact integral_add (integrable_phase_mul_mark ρ u hg hB) (integrable_phase_mul_mark ρ v hg hB)
  have hSmul (ρ : ProbabilityMeasure (AddCircle T × E)) (c : ℂ) (u : C(AddCircle T, ℂ)) :
      J ρ (c • u) = c * J ρ u := by
    simp only [J, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have hSpan (w : C(AddCircle T, ℂ)) (hw : w ∈ S) : Tendsto (fun r => J (μ r) w) l (𝓝 (J μ₀ w)) := by
    apply Submodule.span_induction (p := fun w _ => Tendsto (fun r => J (μ r) w) l (𝓝 (J μ₀ w)))
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨m, rfl⟩
      exact hFourier m
    · simpa [J] using tendsto_const_nhds (x := 0) (f := l)
    · intro u v _ _ hu hv
      simp only [hAdd]
      exact hu.add hv
    · intro c u _ hu
      simp only [hSmul]
      exact hu.const_mul c
  have hf : f ∈ closure (S : Set C(AddCircle T, ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    exact Submodule.mem_top
  change Tendsto (fun r => J (μ r) f) l (𝓝 (J μ₀ f))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (3 * (|B| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨w, hw, hfw⟩ := Metric.mem_closure_iff.mp hf δ hδ
  have hLipschitz (ρ : ProbabilityMeasure (AddCircle T × E)) : dist (J ρ f) (J ρ w) < ε / 3 := by
    have hLe := norm_integral_phase_mul_mark_sub_le ρ f w hg hB
    have hNorm : ‖f - w‖ < δ := by simpa only [dist_eq_norm] using hfw
    rw [dist_eq_norm]
    calc
      ‖J ρ f - J ρ w‖ ≤ ‖f - w‖ * B := hLe
      _ ≤ ‖f - w‖ * (|B| + 1) := by gcongr; linarith [le_abs_self B]
      _ < δ * (|B| + 1) := mul_lt_mul_of_pos_right hNorm (by positivity)
      _ = ε / 3 := by dsimp [δ]; field_simp
  filter_upwards [Metric.tendsto_nhds.mp (hSpan w hw) (ε / 3) (by linarith)] with r hr
  have hTriangle := dist_triangle (J (μ r) f) (J (μ r) w) (J μ₀ f)
  have hOther := dist_triangle (J (μ r) w) (J μ₀ w) (J μ₀ f)
  have hLast : dist (J μ₀ w) (J μ₀ f) < ε / 3 := by rw [dist_comm]; exact hLipschitz μ₀
  linarith [hLipschitz (μ r)]

end BoundedMark

/-- The probability-normalized Haar measure of the additive phase circle. -/
noncomputable def phaseHaarProbability : ProbabilityMeasure (AddCircle T) :=
  ⟨AddCircle.haarAddCircle, inferInstance⟩

theorem integral_fourier_phaseHaar (m : ℤ) :
    (∫ a : AddCircle T, fourier m a ∂(phaseHaarProbability (T := T)).toMeasure) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp
  · have h := integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
      (fourier (T := T) m) (↑(T / 2 / m) : AddCircle T)
    simp_rw [fourier_add_half_inv_index hm (Fact.out : 0 < T), integral_neg] at h
    rw [ite_eq_right hm]
    change (∫ a : AddCircle T, fourier m a ∂AddCircle.haarAddCircle) = 0
    linear_combination (-1 / 2 : ℂ) * h

section Driver

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The characteristic-function test in the real inner-product driver coordinate. -/
noncomputable def phaseDriverCharacter (u x : E) : ℂ :=
  Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)

theorem continuous_phaseDriverCharacter (u : E) : Continuous (phaseDriverCharacter u) := by
  unfold phaseDriverCharacter
  fun_prop

@[simp] theorem norm_phaseDriverCharacter (u x : E) : ‖phaseDriverCharacter u x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private noncomputable def phaseDriverEmbedding : AddCircle T × E → WithLp 2 (ℂ × E) :=
  (WithLp.homeomorphProd 2 ℂ E).symm ∘ Prod.map (fourier (T := T) 1) id

omit [InnerProductSpace ℝ E] in
private theorem isClosedEmbedding_phaseDriverEmbedding :
    IsClosedEmbedding (phaseDriverEmbedding (T := T) (E := E)) := by
  have h : IsClosedEmbedding (fourier (T := T) 1 : AddCircle T → ℂ) := by
    apply (fourier (T := T) 1).continuous.isClosedEmbedding
    intro x y hxy
    apply AddCircle.injective_toCircle (Fact.out : 0 < T).ne'
    exact Subtype.ext (by simpa only [fourier_one] using hxy)
  exact (WithLp.homeomorphProd 2 ℂ E).symm.isClosedEmbedding.comp (h.prodMap IsClosedEmbedding.id)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Mixed Fourier and characteristic convergence identifies the weak limit
on the circle and driver jointly. Countably generated filters include the
real displacement tending to positive infinity. -/
theorem tendsto_phase_driver_of_mixedFourier {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure (AddCircle T × E)} {μ₀ : ProbabilityMeasure (AddCircle T × E)}
    (hMixed : ∀ (m : ℤ) (u : E), Tendsto
      (fun r => ∫ z, fourier m z.1 * phaseDriverCharacter u z.2 ∂(μ r : Measure (AddCircle T × E))) l
      (𝓝 (∫ z, fourier m z.1 * phaseDriverCharacter u z.2 ∂(μ₀ : Measure (AddCircle T × E))))) :
    Tendsto μ l (𝓝 μ₀) := by
  let e := phaseDriverEmbedding (T := T) (E := E)
  have he : IsClosedEmbedding e := isClosedEmbedding_phaseDriverEmbedding
  have hChar (z : WithLp 2 (ℂ × E)) :
      Tendsto (fun r => charFun ((μ r).map e) z) l (𝓝 (charFun (μ₀.map e) z)) := by
    let f : C(AddCircle T, ℂ) :=
      ⟨fun a => phaseDriverCharacter z.ofLp.1 (fourier 1 a),
        (continuous_phaseDriverCharacter z.ofLp.1).comp (fourier 1).continuous⟩
    have heq (ρ : ProbabilityMeasure (AddCircle T × E)) : charFun (ρ.map e) z =
        ∫ w, f w.1 * phaseDriverCharacter z.ofLp.2 w.2 ∂(ρ : Measure (AddCircle T × E)) := by
      rw [ProbabilityMeasure.toMeasure_map, charFun_apply]
      change (∫ y, phaseDriverCharacter z y ∂((ρ : Measure (AddCircle T × E)).map e)) = _
      rw [integral_map he.continuous.measurable.aemeasurable
        (continuous_phaseDriverCharacter z).aestronglyMeasurable]
      apply integral_congr_ae
      apply ae_of_all
      intro w
      change Complex.exp ((⟪e w, z⟫ : ℂ) * Complex.I) = _
      rw [WithLp.prod_inner_apply]
      change Complex.exp (((⟪fourier 1 w.1, z.ofLp.1⟫ + ⟪w.2, z.ofLp.2⟫ : ℝ) : ℂ) * Complex.I) = _
      simp only [Complex.ofReal_add, add_mul, Complex.exp_add, f, ContinuousMap.coe_mk, phaseDriverCharacter]
    simp_rw [heq]
    exact tendsto_phase_mul_mark_of_fourier (continuous_phaseDriverCharacter z.ofLp.2).measurable
      (fun x => (norm_phaseDriverCharacter z.ofLp.2 x).le) (fun m => hMixed m z.ofLp.2) f
  have hWeak : Tendsto (fun r => (μ r).map e) l (𝓝 (μ₀.map e)) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro x hx
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    exact fun z => (hChar z).comp hx
  apply (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mpr
  apply (FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure e he).tendsto_nhds_iff.mpr
  exact (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mp hWeak

omit [BorelSpace E] in
theorem integral_mixedFourier_haar_prod (ν : ProbabilityMeasure E) (m : ℤ) (u : E) :
    (∫ z : AddCircle T × E, fourier m z.1 * phaseDriverCharacter u z.2
      ∂((phaseHaarProbability.prod ν : ProbabilityMeasure (AddCircle T × E)) : Measure (AddCircle T × E))) =
      if m = 0 then charFun ν u else 0 := by
  rw [ProbabilityMeasure.toMeasure_prod, integral_prod_mul, integral_fourier_phaseHaar, charFun_apply]
  by_cases hm : m = 0 <;> simp [hm, phaseDriverCharacter]

/-- A vanishing limit at every nonzero phase mode and the correct driver
characteristic limit at mode zero give Haar independence in the weak limit. -/
theorem tendsto_phase_driver_haar_prod_of_mixedFourier {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure (AddCircle T × E)} (ν : ProbabilityMeasure E)
    (hMixed : ∀ (m : ℤ) (u : E), Tendsto
      (fun r => ∫ z, fourier m z.1 * phaseDriverCharacter u z.2 ∂(μ r : Measure (AddCircle T × E))) l
      (𝓝 (if m = 0 then charFun ν u else 0))) :
    Tendsto μ l (𝓝 (phaseHaarProbability.prod ν)) := by
  apply tendsto_phase_driver_of_mixedFourier
  intro m u
  simpa only [integral_mixedFourier_haar_prod] using hMixed m u

/-- Mixed phase limits give convergence on product events whose two
boundaries have zero mass under the corresponding limiting marginals. -/
theorem tendsto_phase_driver_rectangle_of_mixedFourier {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure (AddCircle T × E)} (ν : ProbabilityMeasure E)
    (hMixed : ∀ (m : ℤ) (u : E), Tendsto
      (fun r => ∫ z, fourier m z.1 * phaseDriverCharacter u z.2 ∂(μ r : Measure (AddCircle T × E))) l
      (𝓝 (if m = 0 then charFun ν u else 0)))
    {A : Set (AddCircle T)} {B : Set E}
    (hA : (phaseHaarProbability (T := T)).toMeasure (frontier A) = 0)
    (hB : (ν : Measure E) (frontier B) = 0) :
    Tendsto (fun r => (μ r).toMeasure.real (A ×ˢ B)) l
      (𝓝 ((phaseHaarProbability (T := T)).toMeasure.real A * (ν : Measure E).real B)) := by
  let ρ := (phaseHaarProbability (T := T)).prod ν
  have hFrontier : (ρ : Measure (AddCircle T × E)) (frontier (A ×ˢ B)) = 0 := by
    simp only [ρ, ProbabilityMeasure.toMeasure_prod, frontier_prod_eq]
    apply le_antisymm _ zero_le
    refine (measure_union_le _ _).trans_eq ?_
    rw [Measure.prod_prod, Measure.prod_prod, hA, hB, mul_zero, zero_mul, add_zero]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_phase_driver_haar_prod_of_mixedFourier ν hMixed) hFrontier
  have hh := (ENNReal.tendsto_toReal (measure_ne_top (ρ : Measure (AddCircle T × E)) (A ×ˢ B))).comp h
  simpa only [Function.comp_def, measureReal_def, ρ, ProbabilityMeasure.toMeasure_prod,
    Measure.prod_prod, ENNReal.toReal_mul] using hh

/-- The source phase is represented modulo `2π`, with integer frequency `m`. -/
theorem fourier_twoPi_real_representative (m : ℤ) (a : ℝ) :
    fourier (T := 2 * Real.pi) m (a : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (((m : ℝ) * a : ℝ) : ℂ)) := by
  simp only [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ]

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The mixed-mode limit on the original real phase representatives gives the
weak limit of the pushed-forward joint laws. -/
theorem tendsto_phase_driver_haar_prod_of_real_mixed_modes {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} [l.IsCountablyGenerated] {ρ : ι → ProbabilityMeasure Ω}
    (A : ι → Ω → ℝ) (X : ι → Ω → E)
    (hA : ∀ r, AEMeasurable (A r) (ρ r)) (hX : ∀ r, AEMeasurable (X r) (ρ r))
    (ν : ProbabilityMeasure E)
    (hMixed : ∀ (m : ℤ) (u : E), Tendsto
      (fun r => ∫ ω, Complex.exp (Complex.I * (((m : ℝ) * A r ω : ℝ) : ℂ)) *
        phaseDriverCharacter u (X r ω) ∂(ρ r : Measure Ω)) l
      (𝓝 (if m = 0 then charFun ν u else 0))) :
    Tendsto (fun r => (ρ r).map (fun ω => ((A r ω : AddCircle (2 * Real.pi)), X r ω))) l
      (𝓝 ((phaseHaarProbability (T := 2 * Real.pi)).prod ν)) := by
  apply tendsto_phase_driver_haar_prod_of_mixedFourier ν
  intro m u
  have hQ : Continuous (fun a : ℝ => (a : AddCircle (2 * Real.pi))) :=
    AddCircle.continuous_mk' (2 * Real.pi)
  have hJoint (r : ι) : AEMeasurable (fun ω => ((A r ω : AddCircle (2 * Real.pi)), X r ω)) (ρ r) :=
    (hQ.measurable.comp_aemeasurable (hA r)).prodMk (hX r)
  have hTest : Measurable (fun z : AddCircle (2 * Real.pi) × E => fourier m z.1 *
      phaseDriverCharacter u z.2) :=
    ((fourier m).continuous.measurable.comp measurable_fst).mul
      ((continuous_phaseDriverCharacter u).measurable.comp measurable_snd)
  simpa only [ProbabilityMeasure.toMeasure_map, integral_map (hJoint _) hTest.aestronglyMeasurable,
    fourier_twoPi_real_representative] using hMixed m u

end Driver

/-- Regroup four independent coordinates into two independent pairs. -/
theorem probabilityMeasure_map_prod_regroup {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ₁ : ProbabilityMeasure A) (μ₂ : ProbabilityMeasure B)
    (ν₁ : ProbabilityMeasure C) (ν₂ : ProbabilityMeasure D) :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
      (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))) = (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
  let a := (μ₁ : Measure A)
  let b := (μ₂ : Measure B)
  let c := (ν₁ : Measure C)
  let d := (ν₂ : Measure D)
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (MeasurePreserving.id a).prod ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc)
  have h₃ := (MeasurePreserving.id a).prod ((Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap (b.prod c) (c.prod b)).prod (MeasurePreserving.id d))
  have h₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc
  exact (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))).map_eq

section TerminalAngles

variable {E : Type*} [MeasurableSpace E]

/-- An independent uniform terminal angle and an independent uniform phase
give independent original and shifted terminal angles. -/
theorem map_phaseHaar_prod_sub (ν : ProbabilityMeasure E) :
    ((phaseHaarProbability (T := T)).prod ((phaseHaarProbability (T := T)).prod ν)).map
      (fun z => ((z.1, z.1 - z.2.1), z.2.2)) =
    ((phaseHaarProbability (T := T)).prod (phaseHaarProbability (T := T))).prod ν := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  let H := AddCircle.haarAddCircle (T := T)
  have hAngle : MeasurePreserving (fun z : AddCircle T × AddCircle T => (z.1, z.1 - z.2))
      (H.prod H) (H.prod H) := by
    apply (MeasurePreserving.id H).skew_product (g := fun a b => a - b) (by fun_prop)
    exact ae_of_all H fun a => (Measure.measurePreserving_sub_left H a).map_eq
  have hAssoc := measurePreserving_prodAssoc H H (ν : Measure E)
  exact ((hAngle.prod (MeasurePreserving.id (ν : Measure E))).comp
    (hAssoc.symm MeasurableEquiv.prodAssoc)).map_eq

variable [TopologicalSpace E] [BorelSpace E] [SecondCountableTopology E]
  [TopologicalSpace.PseudoMetrizableSpace E]

/-- The same change of angles applies to the weak limit of the phase and
the driver after adjoining an independent uniform terminal angle. -/
theorem tendsto_independent_haar_angles_of_tendsto_phase_driver {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (AddCircle T × E)} {ν : ProbabilityMeasure E}
    (h : Tendsto μ l (𝓝 ((phaseHaarProbability (T := T)).prod ν))) :
    Tendsto (fun r => ((phaseHaarProbability (T := T)).prod (μ r)).map
      (fun z => ((z.1, z.1 - z.2.1), z.2.2))) l
      (𝓝 (((phaseHaarProbability (T := T)).prod (phaseHaarProbability (T := T))).prod ν)) := by
  let H := phaseHaarProbability (T := T)
  let f (z : AddCircle T × AddCircle T × E) := ((z.1, z.1 - z.2.1), z.2.2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hProd : Tendsto (fun r => H.prod (μ r)) l (𝓝 (H.prod (H.prod ν))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := H)).prodMk_nhds h)
  have hMap := (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp hProd
  simpa only [Function.comp_def, f, H, map_phaseHaar_prod_sub] using hMap

end TerminalAngles

section Damping

/-- The initial mark multiplied by the characteristic test for the already
completed intervals of a finite ordered grid. -/
noncomputable def phasePrefixMark {Ω : Type*} (Z : Ω → ℂ) (U : ℕ → Ω → ℝ) (k : ℕ)
    (ω : Ω) : ℂ :=
  Z ω * Complex.exp (Complex.I * ((∑ i ∈ Finset.range k, U i ω : ℝ) : ℂ))

theorem phasePrefixMark_succ {Ω : Type*} (Z : Ω → ℂ) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    phasePrefixMark Z U (k + 1) ω = phasePrefixMark Z U k ω *
      Complex.exp (Complex.I * (U k ω : ℂ)) := by
  simp only [phasePrefixMark, Finset.sum_range_succ, Complex.ofReal_add, mul_add,
    Complex.exp_add, mul_assoc]

@[simp] theorem norm_phasePrefixMark {Ω : Type*} (Z : Ω → ℂ) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ‖phasePrefixMark Z U k ω‖ = ‖Z ω‖ := by
  rw [phasePrefixMark, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- When the initial mark and all earlier increments are measurable in the
current past, the prefix is a valid mark for the next interval. -/
theorem measurable_phasePrefixMark {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℂ} {U : ℕ → Ω → ℝ}
    (k : ℕ) (hZ : Measurable Z) (hU : ∀ i < k, Measurable (U i)) :
    Measurable (phasePrefixMark Z U k) := by
  have hSum : Measurable (fun ω => ∑ i ∈ Finset.range k, U i ω) :=
    Finset.measurable_fun_sum _ fun i hi => hU i (Finset.mem_range.mp hi)
  exact hZ.mul (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hSum)))

/-- Iterate fixed-window marked Gaussian approximations along a finite grid.
The Gaussian variance parameters add, and the initial mark may depend on the
displacement. -/
theorem tendsto_marked_phase_grid_gaussian_error {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ r, MeasurableSpace (Ω r)] {ρ : (r : ι) → ProbabilityMeasure (Ω r)}
    (Z : (r : ι) → Ω r → ℂ) (U : ℕ → (r : ι) → Ω r → ℝ) (v : ℕ → ℝ) (n : ℕ)
    (hStep : ∀ k < n, Tendsto (fun r =>
      (∫ ω, phasePrefixMark (Z r) (fun i => U i r) k ω * Complex.exp (Complex.I * (U k r ω : ℂ))
        ∂(ρ r : Measure (Ω r))) -
      (Real.exp (-v k / 2) : ℂ) * ∫ ω, phasePrefixMark (Z r) (fun i => U i r) k ω
        ∂(ρ r : Measure (Ω r))) l (𝓝 0)) :
    Tendsto (fun r => (∫ ω, phasePrefixMark (Z r) (fun i => U i r) n ω ∂(ρ r : Measure (Ω r))) -
      (Real.exp (-(∑ i ∈ Finset.range n, v i) / 2) : ℂ) * ∫ ω, Z r ω ∂(ρ r : Measure (Ω r))) l (𝓝 0) := by
  let C (k : ℕ) (r : ι) := ∫ ω, phasePrefixMark (Z r) (fun i => U i r) k ω ∂(ρ r : Measure (Ω r))
  let I₀ (r : ι) := ∫ ω, Z r ω ∂(ρ r : Measure (Ω r))
  let G (k : ℕ) : ℂ := Real.exp (-(∑ i ∈ Finset.range k, v i) / 2)
  let g (k : ℕ) : ℂ := Real.exp (-v k / 2)
  have hG (k : ℕ) : G (k + 1) = g k * G k := by
    dsimp [G, g]
    rw [Finset.sum_range_succ]
    rw [show -(∑ i ∈ Finset.range k, v i + v k) / 2 =
      (-v k / 2) + (-(∑ i ∈ Finset.range k, v i) / 2) by ring, Real.exp_add, Complex.ofReal_mul]
  have hResult (k : ℕ) (hk : k ≤ n) : Tendsto (fun r => C k r - G k * I₀ r) l (𝓝 0) := by
    induction k with
    | zero => simpa [C, I₀, G, phasePrefixMark] using tendsto_const_nhds (f := l) (x := (0 : ℂ))
    | succ k ih =>
      have hNext : Tendsto (fun r => C (k + 1) r - g k * C k r) l (𝓝 0) := by
        simpa only [C, g, phasePrefixMark_succ] using hStep k (Nat.lt_of_succ_le hk)
      have hPrevious := (ih (Nat.le_of_succ_le hk)).const_mul (g k)
      have hBoth := hNext.add hPrevious
      rw [mul_zero, add_zero] at hBoth
      apply hBoth.congr'
      apply Eventually.of_forall
      intro r
      change C (k + 1) r - g k * C k r + g k * (C k r - G k * I₀ r) =
        C (k + 1) r - G (k + 1) * I₀ r
      rw [hG]
      ring
  exact hResult n le_rfl

/-- Any family of approximants with one bounded mark and a Gaussian damping
factor for each fixed early window forces the coefficient to vanish. -/
theorem tendsto_zero_of_phase_damping {ι : Type*} {l : Filter ι} {F : ι → ℂ}
    (cutoff : ℝ) (m : ℤ) (hm : m ≠ 0) (v : ℝ → ℝ) (M : ℝ → ι → ℂ)
    (hVariance : ∀ S > cutoff, 2 * (m : ℝ) ^ 2 * (S - cutoff) ≤ v S)
    (hMark : ∀ S > cutoff, ∀ᶠ r in l, ‖M S r‖ ≤ 1)
    (hError : ∀ S > cutoff, Tendsto
      (fun r => F r - (Real.exp (-v S / 2) : ℂ) * M S r) l (𝓝 0)) :
    Tendsto F l (𝓝 0) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hLarge : Tendsto (fun S : ℝ => (m : ℝ) ^ 2 * (S - cutoff)) atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop (sq_pos_of_ne_zero hmR)
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-cutoff) tendsto_id
  have hDamp : Tendsto (fun S : ℝ => Real.exp (-((m : ℝ) ^ 2 * (S - cutoff)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hLarge)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS, hD⟩ := ((eventually_gt_atTop cutoff).and (hDamp.eventually_lt_const (half_pos hε))).exists
  have hExp : Real.exp (-v S / 2) < ε / 2 := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hD
    linarith [hVariance S hS]
  filter_upwards [Metric.tendsto_nhds.mp (hError S hS) (ε / 2) (half_pos hε), hMark S hS] with r hr hMr
  rw [dist_zero_right] at hr ⊢
  let D := (Real.exp (-v S / 2) : ℂ) * M S r
  have hDNorm : ‖D‖ ≤ Real.exp (-v S / 2) := by
    dsimp only [D]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hMr
  calc
    ‖F r‖ = ‖(F r - D) + D‖ := by rw [sub_add_cancel]
    _ ≤ ‖F r - D‖ + ‖D‖ := norm_add_le _ _
    _ < ε := by change ‖F r - D‖ < ε / 2 at hr; linarith

/-- Insert the source's marked integral identity and Gaussian approximation
for a fixed early window before sending that window to infinity. The phase
`U` can contain the early rotated difference and the late linear test. -/
theorem tendsto_zero_of_marked_gaussian_phase_damping {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ r, MeasurableSpace (Ω r)] {ρ : (r : ι) → ProbabilityMeasure (Ω r)}
    {F : ι → ℂ} (cutoff : ℝ) (m : ℤ) (hm : m ≠ 0) (v : ℝ → ℝ)
    (Z : ℝ → (r : ι) → Ω r → ℂ) (U : ℝ → (r : ι) → Ω r → ℝ)
    (hVariance : ∀ S > cutoff, 2 * (m : ℝ) ^ 2 * (S - cutoff) ≤ v S)
    (hMark : ∀ S > cutoff, ∀ᶠ r in l, ∀ᵐ ω ∂(ρ r : Measure (Ω r)), ‖Z S r ω‖ ≤ 1)
    (hIdentity : ∀ S > cutoff, ∀ᶠ r in l, F r =
      ∫ ω, Z S r ω * Complex.exp (Complex.I * (U S r ω : ℂ)) ∂(ρ r : Measure (Ω r)))
    (hApprox : ∀ S > cutoff, Tendsto (fun r =>
      (∫ ω, Z S r ω * Complex.exp (Complex.I * (U S r ω : ℂ)) ∂(ρ r : Measure (Ω r))) -
      (Real.exp (-v S / 2) : ℂ) * ∫ ω, Z S r ω ∂(ρ r : Measure (Ω r))) l (𝓝 0)) :
    Tendsto F l (𝓝 0) := by
  apply tendsto_zero_of_phase_damping cutoff m hm v
    (fun S r => ∫ ω, Z S r ω ∂(ρ r : Measure (Ω r))) hVariance
  · intro S hS
    filter_upwards [hMark S hS] with r hr
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const hr
  · intro S hS
    apply (hApprox S hS).congr'
    filter_upwards [hIdentity S hS] with r hr
    rw [hr]

end Damping

end SineBetaTailTriviality

end

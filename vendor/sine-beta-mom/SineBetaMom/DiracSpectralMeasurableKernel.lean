module

public import SineBetaMom.DiracSpectralMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace SineBetaMom

private theorem measurable_hilbertBasis_reconstruction
    {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [Countable ι]
    (b : HilbertBasis ι ℝ E) {F : Ω → E}
    (hCoeff : ∀ i, Measurable (fun ω => ⟪b i, F ω⟫_ℝ)) :
    @Measurable Ω E _ (borel E) F := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hSum : Measurable (fun ω => ∑' i, ⟪b i, F ω⟫_ℝ • b i) :=
    Measurable.tsum fun i => (hCoeff i).smul measurable_const
  have hEq (ω : Ω) : (∑' i, ⟪b i, F ω⟫_ℝ • b i) = F ω := by
    simpa only [HilbertBasis.repr_apply_apply] using (b.hasSum_repr (F ω)).tsum_eq
  exact (funext hEq) ▸ hSum

/-- Joint measurability of real sections yields a Borel-measurable map into
separable L² when every section belongs to L². -/
theorem measurable_realL2Class_of_jointlyMeasurable
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [SecondCountableTopology (Lp ℝ 2 μ)]
    {F : Ω → Y → ℝ} (hF : Measurable (Function.uncurry F))
    (hLp : ∀ ω, MemLp (F ω) 2 μ) :
    @Measurable Ω (Lp ℝ 2 μ) _ (borel _)
      (fun ω => (hLp ω).toLp (F ω)) := by
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  let : Countable I := countable_of_orthonormal b.orthonormal
  apply measurable_hilbertBasis_reconstruction b
  intro i
  let rep := (Lp.aestronglyMeasurable (b i)).mk (b i)
  have hRep : Measurable rep := (Lp.aestronglyMeasurable (b i)).stronglyMeasurable_mk.measurable
  have hProd : Measurable (fun w : Ω × Y => rep w.2 * F w.1 w.2) :=
    (hRep.comp measurable_snd).mul hF
  have hMeas : Measurable (fun ω => ∫ y, rep y * F ω y ∂μ) :=
    (hProd.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hEq (ω : Ω) : ⟪b i, (hLp ω).toLp (F ω)⟫_ℝ = ∫ y, rep y * F ω y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.aestronglyMeasurable (b i)).ae_eq_mk, (hLp ω).coeFn_toLp]
      with y h₁ h₂
    rw [Real.inner_apply, h₁, h₂]
  rwa [← funext hEq] at hMeas

private theorem measurable_countable_index_eval
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {ix : Ω → ι} {f : ι → Ω → ℝ}
    (hIx : Measurable ix) (hF : ∀ i, Measurable (f i)) :
    Measurable (fun ω => f (ix ω) ω) := by
  intro A hA
  have hEq : (fun ω => f (ix ω) ω) ⁻¹' A =
      ⋃ i, (ix ⁻¹' {i}) ∩ ((f i) ⁻¹' A) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨ix ω, rfl, h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (hIx (measurableSet_singleton i)).inter (hF i hA)

private theorem measurable_joint_diracResolventKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Ω → DiracPath}
    (hX : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hY : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (hQ : Measurable (fun ω => (P ω).endpoint)) :
    Measurable (fun w : Ω × (ℝ × ℝ) => diracResolventKernel (P w.1) w.2) := by
  let f (w : Ω × (ℝ × ℝ)) := diracKernelBefore (P w.1) w.2.1 w.2.2
  have hs : Measurable (fun w : Ω × (ℝ × ℝ) => (w.1, w.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have ht : Measurable (fun w : Ω × (ℝ × ℝ) => (w.1, w.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hd : Measurable (fun w : Ω × (ℝ × ℝ) => 2 * √((P w.1).y w.2.1 * (P w.1).y w.2.2)) :=
    (Real.continuous_sqrt.measurable.comp ((hY.comp hs).mul (hY.comp ht))).const_mul 2
  have hf : Measurable f := by
    apply Measurable.of_eval_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact ((hX.comp ht).sub (hQ.comp measurable_fst)).div hd
    · exact (hY.comp ht).neg.div hd
    · exact measurable_const
    · exact measurable_const
  unfold diracResolventKernel
  apply Measurable.ite (measurableSet_lt measurable_snd.fst measurable_snd.snd) hf
  apply Measurable.of_eval_matrix
  intro i j
  exact (hf.eval_matrix (i := j) (j := i)).comp
    (measurable_fst.prodMk (measurable_swap.comp measurable_snd))

/-- Jointly measurable Dirac coordinates and endpoint provide a Borel
random L² kernel whenever the samples have square-integrable kernels. -/
theorem measurable_diracResolventKernelClass_of_jointlyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Ω → DiracPath}
    (hX : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hY : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (hQ : Measurable (fun ω => (P ω).endpoint))
    (hx : ∀ ω, Measurable (P ω).x) (hy : ∀ ω, Measurable (P ω).y)
    (hI : ∀ ω, Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume)) :
    @Measurable Ω _ _ (borel (Lp ℝ 2 (diracHilbertVolume.prod diracHilbertVolume)))
      (fun ω => diracResolventKernelClass (P ω) (hx ω) (hy ω) (hI ω)) := by
  let Y := (ℝ × Fin 2) × (ℝ × Fin 2)
  let F (ω : Ω) (p : Y) := diracFlattenKernel (diracResolventKernel (P ω)) p
  have hF : Measurable (Function.uncurry F) := by
    let u (w : Ω × Y) := (w.2.1.2, w.2.2.2)
    let v (w : Ω × Y) := (w.1, (w.2.1.1, w.2.2.1))
    have hu : Measurable u := measurable_snd.fst.snd.prodMk measurable_snd.snd.snd
    have hv : Measurable v :=
      measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)
    let g (i : Fin 2 × Fin 2) (w : Ω × Y) :=
      diracResolventKernel (P (v w).1) (v w).2 i.1 i.2
    have hG (i : Fin 2 × Fin 2) : Measurable (g i) :=
      ((measurable_joint_diracResolventKernel hX hY hQ).comp hv).eval_matrix
        (i := i.1) (j := i.2)
    exact measurable_countable_index_eval (ix := u) (f := g) hu hG
  have hMem (ω : Ω) : MemLp (F ω) 2 (diracHilbertVolume.prod diracHilbertVolume) :=
    memLp_diracFlattenKernel (measurable_diracResolventKernel (P ω) (hx ω) (hy ω)) (hI ω)
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp ℝ 2 (diracHilbertVolume.prod diracHilbertVolume)) :=
    MeasureTheory.Lp.SecondCountableTopology
  exact measurable_realL2Class_of_jointlyMeasurable hF hMem

end SineBetaMom

end

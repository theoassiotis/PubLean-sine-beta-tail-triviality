module

public import SineBetaMom.L2IntegralKernel
import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace SineBetaMom

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
theorem MemLp.realProductKernel (f g : Lp ℝ 2 μ) :
    MemLp (fun p : X × X => f p.1 * g p.2) 2 (μ.prod μ) := by
  have hF : QuasiMeasurePreserving (Prod.fst : X × X → X) (μ.prod μ) μ :=
    Measure.quasiMeasurePreserving_fst
  have hG : QuasiMeasurePreserving (Prod.snd : X × X → X) (μ.prod μ) μ :=
    Measure.quasiMeasurePreserving_snd
  have hM : AEStronglyMeasurable (fun p : X × X => f p.1 * g p.2) (μ.prod μ) :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hF).mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hG)
  apply (memLp_two_iff_integrable_sq hM).mpr
  simpa only [mul_pow] using (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq

/-- The real rank-one kernel `f(s) g(t)` in the product L² space. -/
noncomputable def realRankOneKernel (f g : Lp ℝ 2 μ) : Lp ℝ 2 (μ.prod μ) :=
  (MemLp.realProductKernel f g).toLp (fun p : X × X => f p.1 * g p.2)

omit [SFinite μ] in
theorem realRankOneKernel_ae_eq (f g : Lp ℝ 2 μ) :
    realRankOneKernel f g =ᵐ[μ.prod μ] fun p : X × X => f p.1 * g p.2 :=
  (MemLp.realProductKernel f g).coeFn_toLp

private theorem integral_realL2Kernel_pairing (K : Lp ℝ 2 (μ.prod μ)) (f g : Lp ℝ 2 μ) :
    ⟪realL2KernelOperator K f,g⟫_ℝ =
      ∫ p : X × X, K p * f p.2 * g p.1 ∂μ.prod μ := by
  have hI : Integrable (fun p : X × X => K p * f p.2 * g p.1) (μ.prod μ) := by
    refine (L2.integrable_inner (𝕜 := ℝ) K (realRankOneKernel g f)).congr ?_
    filter_upwards [realRankOneKernel_ae_eq g f] with p hp
    simp [hp]
    ring
  rw [L2.inner_def, integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [realL2KernelOperator_ae_formula K f] with x hx
  rw [Real.inner_apply, hx, realL2KernelIntegral, integral_mul_const]

theorem realL2KernelOperator_inner_eq (K : Lp ℝ 2 (μ.prod μ)) (f g : Lp ℝ 2 μ) :
    ⟪realL2KernelOperator K f,g⟫_ℝ = ⟪K, realRankOneKernel g f⟫_ℝ := by
  rw [integral_realL2Kernel_pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realRankOneKernel_ae_eq g f] with p hp
  simp [hp]
  ring

theorem realL2KernelOperator_isSymmetric
    (K : Lp ℝ 2 (μ.prod μ)) (hSymm : ∀ᵐ p ∂μ.prod μ, K p.swap = K p) :
    (realL2KernelOperator K).IsSymmetric := by
  intro f g
  change ⟪realL2KernelOperator K f,g⟫_ℝ = ⟪f,realL2KernelOperator K g⟫_ℝ
  rw [real_inner_comm (realL2KernelOperator K g) f, integral_realL2Kernel_pairing,
    integral_realL2Kernel_pairing]
  rw [← integral_prod_swap (fun p : X × X => K p * g p.2 * f p.1)]
  apply integral_congr_ae
  filter_upwards [hSymm] with p hp
  simp only [Prod.fst_swap, Prod.snd_swap, hp]
  ring

private theorem realL2KernelOperator_rankOne (f g : Lp ℝ 2 μ) :
    realL2KernelOperator (realRankOneKernel f g) = (innerSL ℝ g).smulRight f := by
  ext1 u
  apply Lp.ext
  filter_upwards [realL2KernelOperator_ae_formula (realRankOneKernel f g) u,
    Measure.ae_ae_of_ae_prod (realRankOneKernel_ae_eq f g), Lp.coeFn_smul ⟪g,u⟫_ℝ f] with s hs hAE hS
  change realL2KernelOperator (realRankOneKernel f g) u s = (⟪g,u⟫_ℝ • f : Lp ℝ 2 μ) s
  rw [hs, hS, Pi.smul_apply, smul_eq_mul, realL2KernelIntegral, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hAE] with t ht
  simp [ht]
  ring

private theorem isCompactOperator_realRankOneKernel (f g : Lp ℝ 2 μ) :
    IsCompactOperator (realL2KernelOperator (realRankOneKernel f g)) := by
  rw [realL2KernelOperator_rankOne]
  have hC : IsCompactOperator ((ContinuousLinearMap.id ℝ ℝ).smulRight f) :=
    isCompactOperator_of_locallyCompactSpace_rng _
  have h := hC.comp_clm (innerSL ℝ g)
  exact h

private theorem hilbertBasis_countable_of_separable {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] (b : HilbertBasis ι ℝ E) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/2 : ℝ))
    ?_ (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  change Disjoint (Metric.ball (b i) (1/2)) (Metric.ball (b j) (1/2))
  rw [Set.disjoint_left]
  intro x hi hj
  have hD : dist (b i) (b j) < 1 := by
    have hi' : dist (b i) x < 1/2 := by simpa only [Metric.mem_ball, dist_comm] using hi
    have hj' : dist x (b j) < 1/2 := hj
    linarith [dist_triangle (b i) x (b j)]
  have hSq : (dist (b i) (b j))^2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one,
      b.orthonormal.inner_eq_zero hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

private theorem realL2Kernel_zero_of_operator_zero [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {K : Lp ℝ 2 (μ.prod μ)} (hK : realL2KernelOperator K = 0) : K = 0 := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hZero (i : ι) : ∀ᵐ s ∂μ, realL2KernelIntegral K (b i) s = 0 := by
    have hAE := realL2KernelOperator_ae_formula K (b i)
    rw [hK, zero_apply] at hAE
    filter_upwards [hAE, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with s hs ho
    simpa only [Pi.zero_apply] using hs.symm.trans ho
  have hSection : ∀ᵐ s ∂μ, MemLp (fun t => K (s,t)) 2 μ := by
    filter_upwards [(Lp.aestronglyMeasurable K).prodMk_left,
      (Lp.memLp K).integrable_sq.prod_right_ae] with s hM hI
    exact (memLp_two_iff_integrable_sq hM).mpr hI
  have hNorm : ∀ᵐ s ∂μ, (∫ t, (K (s,t))^2 ∂μ) = 0 := by
    filter_upwards [hSection, ae_all_iff.mpr hZero] with s hMem hb
    let k := hMem.toLp (fun t => K (s,t))
    have he : k =ᵐ[μ] fun t => K (s,t) := hMem.coeFn_toLp
    have hInner (i : ι) : ⟪b i,k⟫_ℝ = 0 := by
      rw [← hb i, L2.inner_def, realL2KernelIntegral]
      apply integral_congr_ae
      filter_upwards [he] with t ht
      simp [ht]
    have hk : k = 0 := by
      apply b.repr.injective
      ext i
      simp [b.repr_apply_apply, hInner]
    have hInt : (∫ t, (K (s,t))^2 ∂μ) = ‖k‖^2 := by
      rw [realL2_norm_sq]
      exact integral_congr_ae (he.symm.mono fun _ hh => congrArg (fun r : ℝ => r^2) hh)
    simp [hInt, hk]
  have hSqu : ‖K‖^2 = 0 := by
    rw [realL2_norm_sq, integral_prod _ (Lp.memLp K).integrable_sq]
    simpa only [integral_zero] using integral_congr_ae hNorm
  exact norm_eq_zero.mp (by simpa using hSqu)

/-- Square-integrable kernels on separable real L² define compact operators. -/
theorem isCompactOperator_realL2KernelOperator [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Lp ℝ 2 (μ.prod μ)) : IsCompactOperator (realL2KernelOperator K) := by
  let E := Lp ℝ 2 μ
  let R : Set (Lp ℝ 2 (μ.prod μ)) := Set.range (fun p : E × E => realRankOneKernel p.1 p.2)
  let S := Submodule.span ℝ R
  have hOrtho : S.topologicalClosureᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro L hL
    rw [Submodule.mem_bot]
    apply realL2Kernel_zero_of_operator_zero
    ext1 f
    have hIn : realRankOneKernel (realL2KernelOperator L f) f ∈ S.topologicalClosure :=
      S.le_topologicalClosure (Submodule.subset_span ⟨(realL2KernelOperator L f, f), rfl⟩)
    have hI := (Submodule.mem_orthogonal' S.topologicalClosure L).mp hL _ hIn
    have hSq : ‖realL2KernelOperator L f‖^2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, realL2KernelOperator_inner_eq]
      exact hI
    exact norm_eq_zero.mp (by simpa using hSq)
  have hDense : S.topologicalClosure = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hOrtho
  let C := (compactOperator (RingHom.id ℝ) E E).comap
    (realL2KernelOperatorMap (μ := μ)).toLinearMap
  have hClosed : IsClosed (C : Set (Lp ℝ 2 (μ.prod μ))) :=
    isClosed_setOfPred_isCompactOperator.preimage realL2KernelOperatorMap.continuous
  have hSC : S ≤ C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f,g⟩,rfl⟩
    exact isCompactOperator_realRankOneKernel f g
  have hAll : S.topologicalClosure ≤ C := closure_minimal hSC hClosed
  exact hAll (by rw [hDense]; trivial : K ∈ S.topologicalClosure)

end SineBetaMom

end

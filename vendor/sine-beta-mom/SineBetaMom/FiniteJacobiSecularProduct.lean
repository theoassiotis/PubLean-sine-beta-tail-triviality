module

public import SineBetaMom.CompactSpectrumStabilityZeros
public import SineBetaMom.FiniteJacobiDiracTracePath
public import SineBetaMom.FiniteJacobiSecularProductAnalytic
public import SineBetaMom.FiniteJacobiSecularProductDerivative

@[expose] public section

open Filter MeasureTheory Module.End Set
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem finite_inter_Icc_of_square_summable_reciprocals
    {ι : Type*} {r : ι → ℝ} {points : Set ℝ}
    (hS : Summable (fun i => (r i)^2))
    (hMatch : ∀ x ∈ points, x ≠ 0 ∧ ∃ i, r i = x⁻¹) (R : ℝ) :
    (points ∩ Icc (-R) R).Finite := by
  let M := |R| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let F := {i | ¬ (r i)^2 < (M⁻¹)^2}
  have hF : F.Finite :=
    eventually_cofinite.1 (hS.tendsto_cofinite_zero (gt_mem_nhds (sq_pos_of_pos (inv_pos.mpr hM))))
  refine (hF.image fun i => (r i)⁻¹).subset ?_
  intro x hx
  obtain ⟨hx0, i, hi⟩ := hMatch x hx.1
  have hXM : |x| ≤ M := (abs_le.mpr hx.2).trans
    ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
  have hInv : M⁻¹ ≤ |x|⁻¹ := (inv_le_inv₀ hM (abs_pos.mpr hx0)).mpr hXM
  refine ⟨i, ?_, ?_⟩
  · change ¬ (r i)^2 < (M⁻¹)^2
    rw [hi, ← sq_abs (x⁻¹), abs_inv]
    exact not_lt.mpr (pow_le_pow_left₀ (inv_nonneg.mpr hM.le) hInv 2)
  · change (r i)⁻¹ = x
    rw [hi, inv_inv]

/-- A finite staircase gives a square-integrable resolvent kernel because
the two triangular branches take only finitely many values. -/
theorem integrable_finiteJacobiDiracPath_kernel_sq (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :
    Integrable (fun p => ‖diracResolventKernel (finiteJacobiDiracPath γ N) p‖^2)
      (diracTimeVolume.prod diracTimeVolume) := by
  let P := finiteJacobiDiracPath γ N
  let A (i j : Fin N) : Matrix (Fin 2) (Fin 2) ℝ :=
    let den := 2 * Real.sqrt ((finiteJacobiWalk γ i).2 * (finiteJacobiWalk γ j).2)
    !![((finiteJacobiWalk γ j).1 - P.endpoint) / den, -(finiteJacobiWalk γ j).2 / den; 0, 0]
  let F (q : Fin N × Fin N × Bool) : ℝ :=
    if q.2.2 then ‖A q.1 q.2.1‖^2 else ‖(A q.2.1 q.1)ᵀ‖^2
  let cell (t : ℝ) : Fin N := ⟨finiteJacobiCellIndex N t, finiteJacobiCellIndex_lt hN t⟩
  have hRange : (Set.range fun p => ‖diracResolventKernel P p‖^2).Finite := by
    apply (Set.finite_range F).subset
    rintro _ ⟨p, rfl⟩
    refine ⟨(cell p.1, cell p.2, decide (p.1 < p.2)), ?_⟩
    by_cases h : p.1 < p.2 <;>
      simp [F, h, A, P, cell, diracResolventKernel, diracKernelBefore, finiteJacobiDiracPath]
  obtain ⟨C, hC⟩ := hRange.bddAbove
  have hM : Measurable (fun p => ‖diracResolventKernel P p‖^2) := by
    have hK := measurable_diracResolventKernel P (measurable_finiteJacobiDiracPath_x γ N)
      (measurable_finiteJacobiDiracPath_y γ N)
    simp_rw [diracMatrix_frobenius_norm_sq]
    exact Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => (hK.eval_matrix (i := i) (j := j)).pow_const (2 : ℕ)
  refine (integrable_const C).mono' hM.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hC (Set.mem_range_self p)

/-- The finite centered characteristic polynomial is the normalized
resolvent product of its Dirac path once the reciprocal eigenzero
identification and simplicity of the nonzero eigenspaces are supplied. -/
theorem finiteJacobiSecular_eq_diracResolventSecular {N : ℕ} (hN : 0 < N)
    (θ : Angles N) (hθ : Function.Injective fun j => unitPoint (θ j))
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1) (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) :
    let γ := modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)
    let P := finiteJacobiDiracPath γ N
    let hx := measurable_finiteJacobiDiracPath_x γ N
    let hy := measurable_finiteJacobiDiracPath_y γ N
    ∀ (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2)
          (diracTimeVolume.prod diracTimeVolume)),
      (∀ x : ℝ, x ≠ 0 → (finiteJacobiSecular γ N (x : ℂ) = 0 ↔
        HasEigenvalue (diracResolventOperator P hx hy hI).toLinearMap x⁻¹)) →
      (∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
        (eigenspace (diracResolventOperator P hx hy hI).toLinearMap a) ≤ 1) →
      finiteJacobiSecular γ N = diracResolventSecular P hx hy hI := by
  intro γ P hx hy hI hMatch hSimple
  let f := finiteJacobiSecular γ N
  let points := {x : ℝ | f (x : ℂ) = 0}
  have hCentre : f = centredQ θ :=
    funext (finiteJacobiSecular_eq_centredQ hN θ hθ hAtOne w hw)
  have hZero : f 0 = 1 := hCentre ▸ centredQ_zero_of_no_unitPoint_one θ hAtOne
  have hTrueMatch (x : ℝ) :
      x ∈ points ↔ x ≠ 0 ∧ HasEigenvalue (diracResolventOperator P hx hy hI).toLinearMap x⁻¹ := by
    by_cases h : x = 0
    · simp [points, h, hZero]
    · exact (hMatch x h).trans (and_iff_right h).symm
  let S := diracResolventSpectrum P hx hy hI
  have hSquare := (hasSum_diracResolventSpectrum_intValue_sq P hx hy hI).summable
  have hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite := by
    apply finite_inter_Icc_of_square_summable_reciprocals hSquare
    intro x hxMem
    obtain ⟨hx0, hxEig⟩ := (hTrueMatch x).mp hxMem
    obtain ⟨i, hi⟩ := (S.hasEigenvalue_iff_exists_value
      (diracResolventOperator_isSymmetric P hx hy hI) (inv_ne_zero hx0)).mp hxEig
    refine ⟨hx0, Equiv.intEquivNatSumNat.symm i, ?_⟩
    change S.value (Equiv.intEquivNatSumNat (Equiv.intEquivNatSumNat.symm i)) = x⁻¹
    rwa [Equiv.apply_symm_apply]
  have hZeros : f ⁻¹' {0} = Complex.ofReal '' points := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, k, hzk⟩ := (finiteJacobiSecular_eq_zero_iff hN θ hθ hAtOne w hw z).mp hz
      let x : ℝ := (N : ℝ) * θ j + (2 * Real.pi * N) * (k : ℝ)
      refine ⟨x, ?_, hzk.symm⟩
      change f (x : ℂ) = 0
      change z = (x : ℂ) at hzk
      exact (congrArg f hzk).symm.trans hz
    · rintro ⟨x, hxMem, rfl⟩
      exact hxMem
  have hF : HasNormalizedGenusOneProduct f points := by
    refine hasNormalizedGenusOneProduct_of_exponential_type_real_zeros
      ?_ hZero ?_ ?_ hLocal hZeros ?_
    · rw [hCentre]
      exact differentiable_centredQ θ
    · rw [hCentre]
      exact centredQ_im_ofReal hN θ
    · rw [hCentre]
      exact cartwrightExponentialBound_centredQ hN θ
    · intro x hxMem
      exact finiteJacobiSecular_deriv_ne_zero_at_zero hN θ hθ hAtOne w hw hxMem
  have hG := hasNormalizedGenusOneProduct_diracResolventSecular P hx hy hI hLocal hTrueMatch hSimple
  apply hF.eq_of_deriv_zero_eq hG
  have hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1 := by
    intro k hk
    dsimp [γ]
    rw [norm_modifiedVerblunsky]
    exact norm_finiteVerblunsky_lt_one (fun j => norm_unitPoint (θ j)) hθ hw hk
  exact (deriv_finiteJacobiSecular_zero_eq_neg_traceIntegral γ hN hDisk).trans
    (deriv_normalizedReciprocalSecular_zero hSquare
      (∫ t, diracTraceIntegrand P t ∂diracTimeVolume)).symm

/-- In the characteristic-polynomial coordinates, the same identification
uses the square-integrable finite kernel obtained from the staircase. -/
theorem centredQ_eq_finiteJacobiDiracResolventSecular {N : ℕ} (hN : 0 < N)
    (θ : Angles N) (hθ : Function.Injective fun j => unitPoint (θ j))
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1) (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) :
    let γ := modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)
    let P := finiteJacobiDiracPath γ N
    let hx := measurable_finiteJacobiDiracPath_x γ N
    let hy := measurable_finiteJacobiDiracPath_y γ N
    let hI := integrable_finiteJacobiDiracPath_kernel_sq γ hN
    (∀ x : ℝ, x ≠ 0 → (centredQ θ (x : ℂ) = 0 ↔
      HasEigenvalue (diracResolventOperator P hx hy hI).toLinearMap x⁻¹)) →
    (∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
      (eigenspace (diracResolventOperator P hx hy hI).toLinearMap a) ≤ 1) →
    centredQ θ = diracResolventSecular P hx hy hI := by
  intro γ P hx hy hI hMatch hSimple
  have hCentre : finiteJacobiSecular γ N = centredQ θ :=
    funext (finiteJacobiSecular_eq_centredQ hN θ hθ hAtOne w hw)
  refine hCentre.symm.trans
    (finiteJacobiSecular_eq_diracResolventSecular hN θ hθ hAtOne w hw hI ?_ hSimple)
  intro x hx0
  change finiteJacobiSecular γ N (x : ℂ) = 0 ↔ _
  rw [hCentre]
  exact hMatch x hx0

end SineBetaMom

end

module

public import SineBetaMom.BrownianWeightedIntegralLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SineBetaMom

private theorem hasLaw_linear_centeredGaussianPi {Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → J → ℝ}
    {v : J → ℝ≥0} (h : HasLaw X (Measure.pi fun j => gaussianReal 0 (v j)) μ) (a : J → ℝ) :
    HasLaw (fun ω => ∑ j, a j * X ω j)
      (gaussianReal 0 (∑ j, NNReal.mk ((a j)^2) (sq_nonneg _) * v j)) μ := by
  have hEval (j : J) : HasLaw (fun ω => X ω j) (gaussianReal 0 (v j)) μ :=
    (measurePreserving_eval (fun j => gaussianReal 0 (v j)) j).hasLaw.comp h
  have hInd : iIndepFun (fun j ω => X ω j) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hEval j).aemeasurable)).mpr
    rw [show (fun ω j => X ω j) = X by rfl, h.map_eq]
    congr 1
    funext j
    exact (hEval j).map_eq.symm
  have hW : iIndepFun (fun j ω => a j * X ω j) μ :=
    hInd.comp (fun j y => a j * y) (fun _ => by fun_prop)
  exact hasLaw_sum_centeredGaussian hW (fun j => by
    simpa only [mul_zero] using gaussianReal_const_mul (hEval j) (a j))

/-- Coordinatewise L² convergence of a finite Gaussian block row preserves
the product of centered Gaussian laws when every block variance converges. -/
theorem hasLaw_centeredGaussianPi_of_tendsto_eLpNorm {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → J → ℝ} {I : Ω → J → ℝ} (hI : AEMeasurable I μ)
    {v : ℕ → J → ℝ≥0} {V : J → ℝ≥0}
    (hX : ∀ n, HasLaw (X n) (Measure.pi fun j => gaussianReal 0 (v n j)) μ)
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (V j)))
    (hErr : ∀ j, Tendsto (fun n => eLpNorm (fun ω => X n ω j - I ω j) 2 μ) atTop (𝓝 0)) :
    HasLaw I (Measure.pi fun j => gaussianReal 0 (V j)) μ := by
  classical
  let G := Measure.pi fun j => gaussianReal 0 (V j)
  let : IsProbabilityMeasure (μ.map I) := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  let : IsProbabilityMeasure G := by unfold G; infer_instance
  have hLimit (a : J → ℝ) :
      HasLaw (fun ω => ∑ j, a j * I ω j)
        (gaussianReal 0 (∑ j, NNReal.mk ((a j)^2) (sq_nonneg _) * V j)) μ := by
    let F (n : ℕ) (ω : Ω) := ∑ j, a j * X n ω j
    let Y (ω : Ω) := ∑ j, a j * I ω j
    let GErr (n : ℕ) (j : J) := fun ω => X n ω j - I ω j
    have hE (j : J) : Tendsto (fun n => ‖a j‖ₑ * eLpNorm (GErr n j) 2 μ) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (hErr j) (Or.inr (by finiteness : ‖a j‖ₑ ≠ ∞))
      simpa only [mul_zero] using h
    have hS : Tendsto (fun n => ∑ j, ‖a j‖ₑ * eLpNorm (GErr n j) 2 μ) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hE j)
    have hNorm : Tendsto (fun n => eLpNorm (F n - Y) 2 μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
        (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
      have hDiff : F n - Y = ∑ j, a j • GErr n j := by
        funext ω
        simp only [Pi.sub_apply, F, Y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, GErr,
          mul_sub, Finset.sum_sub_distrib]
      rw [hDiff]
      simpa only [eLpNorm_const_smul] using
        (eLpNorm_sum_le (f := fun j => a j • GErr n j) (s := Finset.univ)
          (p := (2 : ℝ≥0∞)) (μ := μ) (by norm_num))
    have hVar : Tendsto (fun n => ∑ j, NNReal.mk ((a j)^2) (sq_nonneg _) * v n j)
        atTop (𝓝 (∑ j, NNReal.mk ((a j)^2) (sq_nonneg _) * V j)) :=
      tendsto_finsetSum _ fun j _ => (hv j).const_mul _
    exact hasLaw_centeredGaussian_of_tendstoInMeasure
      (fun n => hasLaw_linear_centeredGaussianPi (hX n) a)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hNorm) hVar
  refine ⟨hI, ?_⟩
  change μ.map I = G
  apply Measure.ext_of_charFunDual
  funext L
  let a (j : J) := L (Pi.single j 1)
  have hL (x : J → ℝ) : L x = ∑ j, a j * x j := by
    calc
      L x = L (∑ j, Pi.single j (x j)) := congrArg L (LinearMap.sum_single_apply (fun _ : J => ℝ) x).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hx : Pi.single j (x j) = (x j) • Pi.single j (1 : ℝ) := by
          funext k
          by_cases h : k = j
          · subst k
            simp
          · simp [h]
        rw [hx, map_smul, smul_eq_mul, mul_comm]
  have hA : HasLaw (id : (J → ℝ) → J → ℝ) (Measure.pi fun j => gaussianReal 0 (V j)) G :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h0 : μ.map (L ∘ I) = G.map L := by
    rw [show L ∘ I = (fun ω => ∑ j, a j * I ω j) from funext fun ω => hL (I ω),
      (hLimit a).map_eq, show (L : (J → ℝ) → ℝ) = (fun (x : J → ℝ) => ∑ j, a j * x j) from funext hL]
    simpa only [id_eq] using (hasLaw_linear_centeredGaussianPi hA a).map_eq.symm
  simp only [charFunDual_eq_charFun_map_one]
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hI, h0]

end SineBetaMom

end

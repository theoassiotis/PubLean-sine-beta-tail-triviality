module

public import SineBetaMom.BrownianWeightedIntegralClock
public import SineBetaMom.BrownianWeightedIntegralUniformBlocks

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

/-- A single left-point stochastic sum minus the corresponding integral increment. -/
noncomputable def brownianWeightedLeftError (a b : ℝ≥0) (g : ℝ → ℝ)
    (w : OneSidedRealPath) (I : ℝ) : ℝ :=
  g (a : ℝ) * (w b - w a) - I

private theorem brownianUniformWeightedSum_leftError (a b : ℝ≥0) (g : ℝ → ℝ)
    {n : ℕ} (hn : 0 < n) (w : OneSidedRealPath) :
    brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
      (fun u => g (a : ℝ) - g u) (a : ℝ) (b : ℝ) n w =
    brownianWeightedLeftError a b g w (brownianUniformWeightedSum
      (fun u (q : OneSidedRealPath) => q u) g (a : ℝ) (b : ℝ) n w) := by
  rw [brownianUniformWeightedSum_eq_sum_range, brownianWeightedLeftError,
    brownianUniformWeightedSum_eq_sum_range]
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun i => w (phaseEulerUniformGrid (a : ℝ) (b : ℝ) n i).toNNReal) n,
    phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last _ _ hn]
  simp only [Real.toNNReal_coe]

/-- Conditional on the environment, the left-point errors on any finite family
of disjoint intervals are independent centered Gaussians. Each variance is the
integral of the squared difference between the weight and its left-endpoint value.
The integral increments may be any versions of the prescribed product-space
uniform left-sum limits. -/
theorem ae_hasLaw_brownianWeightedLeftError {D J : Type*} [MeasurableSpace D]
    [Fintype J] [DecidableEq J] {η : Measure D} [IsProbabilityMeasure η]
    {μ : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {g : D × ℝ → ℝ} (hG : Measurable g)
    (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {a b : J → ℝ≥0} (hab : ∀ j, a j ≤ b j)
    (hDisjoint : ∀ j k, j ≠ k → b j ≤ a k ∨ b k ≤ a j)
    {I : D × OneSidedRealPath → J → ℝ}
    (hI : ∀ j, TendstoInMeasure (η.prod μ) (fun n (p : D × OneSidedRealPath) =>
      brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
        (fun u => g (p.1,u)) (a j : ℝ) (b j : ℝ) n p.2) atTop (fun p => I p j)) :
    ∀ᵐ d ∂η, HasLaw (fun w j => brownianWeightedLeftError (a j) (b j)
      (fun u => g (d,u)) w (I (d,w) j))
      (Measure.pi fun j => gaussianReal 0
        (Real.toNNReal (∫ u in (a j : ℝ)..(b j : ℝ), (g (d,(a j : ℝ)) - g (d,u))^2))) μ := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let B (u : ℝ≥0) (w : OneSidedRealPath) := w u
  let l (j : J) := (a j : ℝ)
  let r (j : J) := (b j : ℝ)
  let g' (j : J) (z : D × ℝ) := g (z.1, l j) - g z
  have hg'M (j : J) : Measurable (g' j) :=
    (hG.comp (measurable_fst.prodMk measurable_const)).sub hG
  have hlr (j : J) : l j ≤ r j := NNReal.coe_le_coe.mpr (hab j)
  have hl (j : J) : 0 ≤ l j := NNReal.coe_nonneg _
  have hD (j k : J) (hjk : j ≠ k) : r j ≤ l k ∨ r k ≤ l j :=
    (hDisjoint j k hjk).imp NNReal.coe_le_coe.mpr NNReal.coe_le_coe.mpr
  have hg'C (j : J) (d : D) (hd : Continuous (fun u => g (d,u))) :
      Continuous (fun u => g' j (d,u)) :=
    (continuous_const (y := g (d,l j))).sub hd
  have hExists (j : J) := exists_joint_brownianUniformWeightedIntegral
    (η := η) hμ hμ (hg'M j) (hC.mono (hg'C j)) (hl j) (hlr j)
  choose L _hLM hLL hLP _hLaw using hExists
  let E (j : J) (p : D × OneSidedRealPath) := brownianWeightedLeftError
    (a j) (b j) (fun u => g (p.1,u)) p.2 (I p j)
  let S (j : J) (n : ℕ) (p : D × OneSidedRealPath) :=
    brownianUniformWeightedSum B (fun u => g' j (p.1,u)) (l j) (r j) n p.2
  have hProb (j : J) : TendstoInMeasure (η.prod μ) (S j) atTop (E j) := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine (tendstoInMeasure_iff_dist.mp (hI j) ε hε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1
    ext p
    have hEq := brownianUniformWeightedSum_leftError (a j) (b j) (fun u => g (p.1,u)) hn p.2
    change (_ ≤ dist (brownianUniformWeightedSum B (fun u => g (p.1,u)) (l j) (r j) n p.2)
      (I p j)) ↔ _ ≤ dist (S j n p) (E j p)
    change S j n p = _ at hEq
    rw [hEq]
    simp only [E, brownianWeightedLeftError, Real.dist_eq]
    rw [show g (p.1, l j) * (p.2 (b j) - p.2 (a j)) -
        brownianUniformWeightedSum B (fun u => g (p.1,u)) (l j) (r j) n p.2 -
        (g (p.1, l j) * (p.2 (b j) - p.2 (a j)) - I p j) =
        -(brownianUniformWeightedSum B (fun u => g (p.1,u)) (l j) (r j) n p.2 - I p j) by
      ring, abs_neg]
  have hIdent (j : J) : ∀ᵐ d ∂η, (fun w => E j (d,w)) =ᵐ[μ] fun w => L j (d,w) :=
    Measure.ae_ae_of_ae_prod (tendstoInMeasure_ae_unique (hProb j) (hLP j))
  filter_upwards [hC, ae_all_iff.mpr hLL, ae_all_iff.mpr hIdent] with d hCd hLd hId
  obtain ⟨Z,hZ,hZL⟩ := exists_brownianUniformWeightedBlockIntegrals hμ
    (g := fun j u => g' j (d,u)) (fun j => hg'C j d hCd) hl hlr hD
  have hEq (j : J) : (fun w => L j (d,w)) =ᵐ[μ] fun w => Z w j :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLd j).2)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hZL j).2)
  have hRow : (fun w j => E j (d,w)) =ᵐ[μ] Z := by
    filter_upwards [ae_all_iff.mpr fun j => (hId j).trans (hEq j)] with w hw
    exact funext hw
  exact hZ.congr hRow

end SineBetaMom

end

module

public import SineBetaMom.CJGaussianPhysicalMeshObservation
public import SineBetaMom.CJGaussianPhysicalMeshPrefix
public import SineBetaMom.BrownianWeightedIntegralMeshConvergence

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SineBetaMom

/-- The left-point Brownian sum on the full finite Jacobi row, evaluated at
the same physical cell index as the finite operator path. -/
noncomputable def cjGaussianPhysicalMeshWeightedSum (β : ℝ) (n : ℕ)
    (g : ℝ → ℝ) (w : OneSidedRealPath) (s : ℝ) : ℝ :=
  brownianWeightedMeshSum (cjGaussianGrid β n) g w
    ⟨finiteJacobiCellIndex (n+1) s, finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) s⟩

/-- Truncating the Gaussian grid preserves every left-point prefix retained
by the physical horizon. -/
theorem cjGaussianPhysicalMeshWeightedSum_eq_prefix {β T s : ℝ} (n : ℕ)
    (g : ℝ → ℝ) (w : OneSidedRealPath) (hs : s ≤ T) :
    cjGaussianPhysicalMeshWeightedSum β n g w s =
      brownianWeightedMeshSum (cjGaussianPhysicalMeshGrid β n T) g w
        ⟨finiteJacobiCellIndex (n+1) s,
          Nat.lt_succ_of_le (monotone_finiteJacobiCellIndex (n+1) hs)⟩ := by
  let K := finiteJacobiCellIndex (n+1) T
  let k := finiteJacobiCellIndex (n+1) s
  have hK : K ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)
  have hk : k ≤ K := monotone_finiteJacobiCellIndex (n+1) hs
  let e (j : Fin K) : Fin n := ⟨j.val, j.isLt.trans_le hK⟩
  unfold cjGaussianPhysicalMeshWeightedSum brownianWeightedMeshSum cjHorizontalPartial
  change (∑ i ∈ cjVerticalPrefixIndices n k,
      g (cjGaussianGrid β n i.castSucc : ℝ) *
        (w (cjGaussianGrid β n i.succ) - w (cjGaussianGrid β n i.castSucc))) =
    ∑ j ∈ cjVerticalPrefixIndices K k,
      g (cjGaussianPhysicalMeshGrid β n T j.castSucc : ℝ) *
        (w (cjGaussianPhysicalMeshGrid β n T j.succ) - w (cjGaussianPhysicalMeshGrid β n T j.castSucc))
  symm
  apply Finset.sum_bij (fun j _ => e j)
  · intro j hj
    simpa only [cjVerticalPrefixIndices, Finset.mem_filter, Finset.mem_univ, true_and, e] using hj
  · intro j _ l _ h
    exact Fin.ext (congrArg (fun i : Fin n => i.val) h)
  · intro i hi
    have hi' : i.val < k := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val, hi'.trans_le hk⟩, ?_, Fin.ext rfl⟩
    simp [cjVerticalPrefixIndices, hi']
  · intro j _
    rfl

/-- The sum of the grid integration error and the clock composition error
controls the physical step path on the whole compact initial interval. -/
noncomputable def cjGaussianPhysicalMeshIntegralError (β : ℝ) (n : ℕ) (T : ℝ)
    (g : ℝ → ℝ) (w x : OneSidedRealPath) : ℝ :=
  brownianWeightedMeshError (cjGaussianPhysicalMeshGrid β n T) g w x +
    cjGaussianPhysicalMeshPathError β n T x

theorem cjGaussianPhysicalMeshIntegralError_bound {β T : ℝ} (hβ : 0 < β) (hT : T < 1)
    (n : ℕ) (g : ℝ → ℝ) (w x : OneSidedRealPath) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) :
    |cjGaussianPhysicalMeshWeightedSum β n g w s - (x (hyperbolicPhysicalTime β s).toNNReal - x 0)| ≤
      cjGaussianPhysicalMeshIntegralError β n T g w x := by
  let k : Fin (finiteJacobiCellIndex (n+1) T+1) :=
    ⟨finiteJacobiCellIndex (n+1) s, Nat.lt_succ_of_le (monotone_finiteJacobiCellIndex (n+1) hs.2)⟩
  let t := cjGaussianPhysicalMeshGrid β n T
  have hEquiv : t k = cjGaussianPhysicalMeshTime β n s := cjGaussianPhysicalMeshGrid_at n hs.2
  have hZ : t 0 = 0 := cjGaussianPhysicalMeshGrid_zero β n T
  have hOne : |brownianWeightedMeshSum t g w k - (x (t k) - x (t 0))| ≤
      brownianWeightedMeshError t g w x := by
    unfold brownianWeightedMeshError
    exact Finset.le_sup' (fun j => |brownianWeightedMeshSum t g w j - (x (t j) - x (t 0))|)
      (Finset.mem_univ k)
  have hTwo := le_cjGaussianPhysicalMeshPathError hβ hT n x hs
  rw [cjGaussianPhysicalMeshWeightedSum_eq_prefix n g w hs.2]
  change |brownianWeightedMeshSum t g w k - (x (hyperbolicPhysicalTime β s).toNNReal - x 0)| ≤ _
  rw [← hEquiv] at hTwo
  rw [hZ] at hOne
  rw [show brownianWeightedMeshSum t g w k - (x (hyperbolicPhysicalTime β s).toNNReal - x 0) =
    (brownianWeightedMeshSum t g w k - (x (t k) - x 0)) +
      (x (t k) - x (hyperbolicPhysicalTime β s).toNNReal) by ring]
  exact (abs_add_le _ _).trans (add_le_add hOne hTwo)

theorem measurable_cjGaussianPhysicalMeshIntegralError {D : Type*} [MeasurableSpace D]
    {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T) (hT : T < 1) (n : ℕ)
    {g : D × ℝ → ℝ} (hG : Measurable g)
    {X : D × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X) :
    Measurable (fun p : D × OneSidedRealPath =>
      cjGaussianPhysicalMeshIntegralError β n T (fun u => g (p.1,u)) p.2 (X p)) :=
  (measurable_brownianWeightedMeshError hG hX (cjGaussianPhysicalMeshGrid β n T)).add
    ((measurable_cjGaussianPhysicalMeshPathError hβ hT₀ hT n).comp hX)

/-- A measurable bound on the entire compact physical-time error of the
Gaussian mesh weighted integral tends to zero in probability. -/
theorem tendstoInMeasure_cjGaussianPhysicalMeshIntegralError {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {g : D × ℝ → ℝ} (hG : Measurable g)
    (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {X : D × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (η.prod μ)
      (fun m (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) m p.2)
      atTop (fun p => X p b - X p a))
    {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T) (hT : T < 1) :
    TendstoInMeasure (η.prod μ) (fun n (p : D × OneSidedRealPath) =>
      cjGaussianPhysicalMeshIntegralError β n T (fun u => g (p.1,u)) p.2 (X p)) atTop 0 := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let A (n : ℕ) (p : D × OneSidedRealPath) :=
    brownianWeightedMeshError (cjGaussianPhysicalMeshGrid β n T) (fun u => g (p.1,u)) p.2 (X p)
  let B (n : ℕ) (p : D × OneSidedRealPath) := cjGaussianPhysicalMeshPathError β n T (X p)
  have hA : TendstoInMeasure (η.prod μ) A atTop 0 :=
    tendstoInMeasure_brownianWeightedMeshError hμ hG hC hX hI (fun n => cjGaussianPhysicalMeshGrid β n T)
      (fun n => (strictMono_cjGaussianPhysicalMeshGrid hβ n T).monotone)
      (fun n => cjGaussianPhysicalMeshGrid_le_compact hβ hT₀ hT n _)
      (fun n => cjGaussianPhysicalMeshGrid_width_le_max hβ n T)
      (tendsto_cjGaussianPhysicalMeshMaxWidth hβ hT₀ hT)
  have hB : TendstoInMeasure (η.prod μ) B atTop 0 :=
    tendstoInMeasure_cjGaussianPhysicalMeshPathError hX.aemeasurable hβ hT₀ hT
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hA' := tendstoInMeasure_iff_dist.mp hA (ε/2) (by positivity)
  have hB' := tendstoInMeasure_iff_dist.mp hB (ε/2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using hA'.add hB') (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n => ?_)
  let U := {p : D × OneSidedRealPath | ε/2 ≤ dist (A n p) 0}
  let V := {p : D × OneSidedRealPath | ε/2 ≤ dist (B n p) 0}
  change (η.prod μ) {p | ε ≤ dist (A n p + B n p) 0} ≤ (η.prod μ) U + (η.prod μ) V
  refine (measure_mono ?_).trans (measure_union_le U V)
  intro p hp
  by_contra hn
  have ha : dist (A n p) 0 < ε/2 := lt_of_not_ge fun h => hn (Or.inl h)
  have hb : dist (B n p) 0 < ε/2 := lt_of_not_ge fun h => hn (Or.inr h)
  have hTri : dist (A n p + B n p) 0 ≤ dist (A n p) 0 + dist (B n p) 0 := by
    simp only [dist_zero_right, Real.norm_eq_abs]
    exact abs_add_le _ _
  change ε ≤ dist (A n p + B n p) 0 at hp
  linarith

/-- Any subsequence along which the measurable error vanishes converges
uniformly on the corresponding compact physical interval. -/
theorem tendstoUniformlyOn_cjGaussianPhysicalMeshWeightedSum_of_error {β T : ℝ}
    (hβ : 0 < β) (hT : T < 1) (g : ℝ → ℝ) (w x : OneSidedRealPath) {ns : ℕ → ℕ}
    (hErr : Tendsto (fun n => cjGaussianPhysicalMeshIntegralError β (ns n) T g w x) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n s => cjGaussianPhysicalMeshWeightedSum β (ns n) g w s)
      (fun s => x (hyperbolicPhysicalTime β s).toNNReal - x 0) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hErr.eventually_lt_const hε] with n hn s hs
  rw [dist_comm, Real.dist_eq]
  exact (cjGaussianPhysicalMeshIntegralError_bound hβ hT (ns n) g w x hs).trans_lt hn

end SineBetaMom

end

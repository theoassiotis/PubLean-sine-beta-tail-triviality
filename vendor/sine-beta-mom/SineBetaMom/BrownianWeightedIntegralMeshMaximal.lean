module

public import SineBetaMom.BrownianWeightedIntegralMeshLaw
public import SineBetaMom.CJHorizontalPathMaximal

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SineBetaMom

/-- The Brownian left-point sum up to a grid endpoint. -/
noncomputable def brownianWeightedMeshSum {n : ℕ} (t : Fin (n+1) → ℝ≥0) (g : ℝ → ℝ)
    (w : OneSidedRealPath) (j : Fin (n+1)) : ℝ :=
  cjHorizontalPartial (fun i => g (t i.castSucc : ℝ)) j.val
    (fun i => w (t i.succ) - w (t i.castSucc))

/-- The maximum absolute left-point error over all grid endpoints. The
reference increments are taken relative to the first grid point. -/
noncomputable def brownianWeightedMeshError {n : ℕ} (t : Fin (n+1) → ℝ≥0) (g : ℝ → ℝ)
    (w x : OneSidedRealPath) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
    (fun j => |brownianWeightedMeshSum t g w j - (x (t j) - x (t 0))|)

theorem brownianWeightedMeshSum_last {n : ℕ} (t : Fin (n+1) → ℝ≥0) (g : ℝ → ℝ)
    (w : OneSidedRealPath) :
    brownianWeightedMeshSum t g w (Fin.last n) =
      brownianWeightedSum (fun u (q : OneSidedRealPath) => q u) t
        (fun i => g (t i.castSucc : ℝ)) w := by
  simp [brownianWeightedMeshSum, cjHorizontalPartial, cjVerticalPrefixIndices, brownianWeightedSum]

theorem measurable_brownianWeightedMeshError {D : Type*} [MeasurableSpace D]
    {g : D × ℝ → ℝ} (hG : Measurable g) {X : D × OneSidedRealPath → OneSidedRealPath}
    (hX : Measurable X) {n : ℕ} (t : Fin (n+1) → ℝ≥0) :
    Measurable (fun p : D × OneSidedRealPath =>
      brownianWeightedMeshError t (fun u => g (p.1,u)) p.2 (X p)) := by
  unfold brownianWeightedMeshError
  let F (j : Fin (n+1)) (p : D × OneSidedRealPath) :=
    |brownianWeightedMeshSum t (fun u => g (p.1,u)) p.2 j - (X p (t j) - X p (t 0))|
  have hAbs (j : Fin (n+1)) : Measurable (F j) := by
    have hSum : Measurable (fun p : D × OneSidedRealPath =>
        brownianWeightedMeshSum t (fun u => g (p.1,u)) p.2 j) := by
      unfold brownianWeightedMeshSum cjHorizontalPartial
      exact Finset.measurable_fun_sum _ fun i _ =>
        (hG.comp (measurable_fst.prodMk measurable_const)).mul
          (((ContinuousMap.measurable_eval (t i.succ)).comp measurable_snd).sub
            ((ContinuousMap.measurable_eval (t i.castSucc)).comp measurable_snd))
    have hEval (k : Fin (n+1)) : Measurable (fun p => X p (t k)) :=
      (ContinuousMap.measurable_eval (t k)).comp hX
    simpa only [F, Real.norm_eq_abs, Pi.sub_apply] using (hSum.sub ((hEval j).sub (hEval 0))).norm
  have hEq : (fun p => (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
      (fun j => F j p)) = Finset.univ.sup' Finset.univ_nonempty F := by
    funext p
    exact (Finset.sup'_apply Finset.univ_nonempty F p).symm
  change Measurable (fun p => (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
    (fun j => F j p))
  rw [hEq]
  exact Finset.measurable_sup' Finset.univ_nonempty fun j _ => hAbs j

theorem brownianWeightedMeshError_nonneg {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (g : ℝ → ℝ) (w x : OneSidedRealPath) : 0 ≤ brownianWeightedMeshError t g w x := by
  unfold brownianWeightedMeshError
  exact (abs_nonneg _).trans (Finset.le_sup'
    (fun j => |brownianWeightedMeshSum t g w j - (x (t j) - x (t 0))|)
    (Finset.mem_univ (0 : Fin (n+1))))

private theorem cjHorizontalPartial_adjacent {n : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    cjHorizontalPartial (fun _ => 1) j.val (fun i => x i.succ - x i.castSucc) = x j - x 0 := by
  refine Fin.inductionOn j ?_ fun i ih => ?_
  · simp [cjHorizontalPartial, cjVerticalPrefixIndices]
  · rw [Fin.val_succ, cjHorizontalPartial_succ i.isLt]
    change cjHorizontalPartial (fun _ => 1) i.castSucc.val (fun k => x k.succ - x k.castSucc) +
      1 * (x i.succ - x i.castSucc) = x i.succ - x 0
    rw [ih, one_mul]
    ring

private theorem brownianWeightedMeshSum_sub_endpoint {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (g : ℝ → ℝ) (w x : OneSidedRealPath) (j : Fin (n+1)) :
    brownianWeightedMeshSum t g w j - (x (t j) - x (t 0)) =
      cjHorizontalPartial (fun _ => 1) j.val (fun i => brownianWeightedLeftError
        (t i.castSucc) (t i.succ) g w (x (t i.succ) - x (t i.castSucc))) := by
  rw [← cjHorizontalPartial_adjacent (fun i => x (t i)) j]
  simp only [brownianWeightedMeshSum, cjHorizontalPartial, brownianWeightedLeftError,
    one_mul, Finset.sum_sub_distrib]

private theorem gaussianPrefixes_maximal {n : ℕ} (v : Fin n → ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun j => gaussianReal 0 (v j))
      {z | ∃ k ≤ n, ε ≤ |cjHorizontalPartial (fun _ => 1) k z|} ≤
      ENNReal.ofReal ((∑ j, (v j : ℝ)) / ε^2) := by
  let P (j : Fin n) := gaussianReal 0 (v j)
  let (j : Fin n) : IsProbabilityMeasure (P j) := inferInstanceAs
    (IsProbabilityMeasure (gaussianReal 0 (v j)))
  have hL2 (j : Fin n) : MemLp (fun x : ℝ => x) 2 (P j) := memLp_id_gaussianReal 2
  have hMean (j : Fin n) : (∫ x, x ∂P j) = 0 := integral_id_gaussianReal
  have hM := martingale_cjHorizontalPartial (fun _ => 1)
    (fun j => (hL2 j).integrable (by norm_num)) hMean
  have h := cjHorizontal_martingale_maximal hM
    (fun k => (memLp_cjHorizontalPartial (fun _ => 1) hL2 k).integrable_sq) n hε
  have hSq (j : Fin n) : (∫ x, x^2 ∂P j) = (v j : ℝ) := by
    rw [← variance_of_integral_eq_zero (X := fun x : ℝ => x) measurable_id.aemeasurable (hMean j)]
    exact variance_id_gaussianReal
  rw [integral_cjHorizontalPartial_sq (fun _ => 1) hL2 hMean, show
    cjVerticalPrefixIndices n n = Finset.univ from
      Finset.filter_true_of_mem (fun (j : Fin n) _ => j.isLt)] at h
  simpa only [one_pow, one_mul, hSq] using h

/-- The finite-grid maximum satisfies a conditional Doob estimate with the
exact sum of the left-point error variances and constant one. -/
theorem ae_brownianWeightedMeshError_maximal {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {g : D × ℝ → ℝ} (hG : Measurable g)
    (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t)
    {X : D × OneSidedRealPath → OneSidedRealPath}
    (hI : ∀ i : Fin n, TendstoInMeasure (η.prod μ) (fun m (p : D × OneSidedRealPath) =>
      brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
        (fun u => g (p.1,u)) (t i.castSucc : ℝ) (t i.succ : ℝ) m p.2)
      atTop (fun p => X p (t i.succ) - X p (t i.castSucc))) :
    ∀ᵐ d ∂η, ∀ ε > 0,
      μ {w | ε ≤ brownianWeightedMeshError t (fun u => g (d,u)) w (X (d,w))} ≤
        ENNReal.ofReal ((∑ i : Fin n, ∫ u in (t i.castSucc : ℝ)..(t i.succ : ℝ),
          (g (d,(t i.castSucc : ℝ)) - g (d,u))^2) / ε^2) := by
  let a (i : Fin n) := t i.castSucc
  let b (i : Fin n) := t i.succ
  have hab (i : Fin n) : a i ≤ b i := ht (Fin.castSucc_le_succ i)
  have hD (i j : Fin n) (hij : i ≠ j) : b i ≤ a j ∨ b j ≤ a i := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (ht (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt h)))
    · exact Or.inr (ht (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt h)))
  have hLaw := ae_hasLaw_brownianWeightedLeftError hμ hG hC hab hD hI
  filter_upwards [hLaw] with d hd
  intro ε hε
  let E (w : OneSidedRealPath) (i : Fin n) := brownianWeightedLeftError (a i) (b i)
    (fun u => g (d,u)) w (X (d,w) (b i) - X (d,w) (a i))
  let V (i : Fin n) := ∫ u in (a i : ℝ)..(b i : ℝ), (g (d,(a i : ℝ)) - g (d,u))^2
  let A : Set (Fin n → ℝ) := {z | ∃ k ≤ n, ε ≤ |cjHorizontalPartial (fun _ => 1) k z|}
  have hA : MeasurableSet A := by
    have hUnion : A = ⋃ k : ℕ, {z | k ≤ n ∧ ε ≤ |cjHorizontalPartial (fun _ => 1) k z|} := by
      ext z
      simp [A]
    rw [hUnion]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n
    · have hP := (measurable_cjHorizontalPartial (fun _ : Fin n => (1 : ℝ)) k).mono
        ((cjVerticalFiltration n).le k) le_rfl
      have hNorm : Measurable (fun z => |cjHorizontalPartial (fun _ : Fin n => (1 : ℝ)) k z|) := by
        simpa only [Real.norm_eq_abs] using hP.norm
      simpa only [hk, true_and] using measurableSet_le measurable_const hNorm
    · simp only [hk, false_and, ofPred_false]
      exact MeasurableSet.empty
  have hPre : {w | ε ≤ brownianWeightedMeshError t (fun u => g (d,u)) w (X (d,w))} =
      E ⁻¹' A := by
    ext w
    simp only [mem_ofPred_eq, mem_preimage, A, brownianWeightedMeshError,
      Finset.le_sup'_iff, Finset.mem_univ, true_and, brownianWeightedMeshSum_sub_endpoint]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j.val, Nat.le_of_lt_succ j.isLt, hj⟩
    · rintro ⟨k,hk,h⟩
      exact ⟨⟨k,Nat.lt_succ_of_le hk⟩,h⟩
  have h : HasLaw E (Measure.pi fun i => gaussianReal 0 (V i).toNNReal) μ := hd
  rw [hPre, ← Measure.map_apply_of_aemeasurable h.aemeasurable hA, h.map_eq]
  have hV (i : Fin n) : 0 ≤ V i := intervalIntegral.integral_nonneg
    (NNReal.coe_le_coe.mpr (hab i)) fun _ _ => sq_nonneg _
  simpa only [Real.coe_toNNReal _ (hV _)] using gaussianPrefixes_maximal (fun i => (V i).toNNReal) hε

end SineBetaMom

end

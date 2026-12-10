module

public import SineBetaMom.CJGaussianPathMesh
public import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- The exact finite path on a realization of the common Gaussian array. -/
noncomputable def cjGaussianFinitePath (n : ℕ) (p : CJGaussianArraySample) : DiracPath :=
  finiteJacobiDiracPath (spectralRawModifiedVerblunsky (p.2 n)) (n+1)

noncomputable def cjGaussianVerticalPrefixError (β δ : ℝ) (T : ℝ) (n : ℕ) (p : CJGaussianArraySample) : ℝ :=
  cjGaussianPrefixAbs (finiteJacobiCellIndex (n+1) T) (fun k =>
    cjGaussianTrueHeight β (p.1.2 n).1.1 k - cjGaussianIdealHeight β δ (p.1.2 n).1.1 k)

noncomputable def cjGaussianHorizontalPrefixError (β δ : ℝ) (T : ℝ) (n : ℕ) (p : CJGaussianArraySample) : ℝ :=
  cjGaussianPrefixAbs (finiteJacobiCellIndex (n+1) T) (fun k =>
    cjGaussianTrueHorizontal β (p.1.2 n).1.1 (p.1.2 n).1.2 k -
      cjGaussianIdealHorizontal β δ (p.1.2 n).1.1 (p.1.2 n).1.2 k)

private theorem measurable_cjGaussianHeight_joint (δ : ℝ) :
    Measurable (fun p : OneSidedRealPath × ℝ =>
      hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) p.2) := by
  have h : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
    continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
  exact (Real.continuous_exp.comp (h.sub (continuous_const.mul continuous_snd))).measurable

set_option maxHeartbeats 400000 in
/-- The two maximum errors on the coupled rows and the two Brownian mesh
errors control the entire finite step path on every compact initial interval. -/
theorem exists_cjGaussianCompactControl {β δ T : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hT₀ : 0 ≤ T) (hT : T < 1) {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (C : CJGaussianArrayLaw β δ μB μW)
    (hv : TendstoInMeasure C.law (cjGaussianVerticalPrefixError β δ T) atTop (fun _ => 0))
    (hh : TendstoInMeasure C.law (cjGaussianHorizontalPrefixError β δ T) atTop (fun _ => 0))
    {X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X)
    (hX0 : ∀ᵐ p ∂μB.prod μW, X p 0 = 0)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun m (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) m p.2)
      atTop (fun p => X p b - X p a)) :
    ∃ error : ℕ → CJGaussianArraySample → ℝ,
      TendstoInMeasure C.law error atTop (fun _ => 0) ∧
      ∀ᵐ p ∂C.law, ∀ n t, t ∈ Icc (0 : ℝ) T →
        |(cjGaussianFinitePath n p).x t - X p.1.1 (hyperbolicPhysicalTime β t).toNNReal| ≤ |error n p| ∧
        |(cjGaussianFinitePath n p).y t - cjGaussianHeightPath δ p.1.1.1
          (hyperbolicPhysicalTime β t).toNNReal| ≤ |error n p| := by
  let : IsProbabilityMeasure C.law := C.probability
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let eX (n : ℕ) (q : OneSidedRealPath × OneSidedRealPath) :=
    cjGaussianPhysicalMeshIntegralError β n T (hyperbolicHeight (δ+1/2) (extendOneSidedPath q.1)) q.2 (X q)
  let eY (n : ℕ) (p : CJGaussianArraySample) :=
    cjGaussianPhysicalMeshPathError β n T (cjGaussianHeightPath δ p.1.1.1)
  let g (p : OneSidedRealPath × ℝ) := hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) p.2
  have hGX : Measurable g := measurable_cjGaussianHeight_joint δ
  have hgCont : ∀ᵐ p ∂μB, Continuous (fun u => g (p,u)) :=
    Eventually.of_forall fun p => continuous_hyperbolicHeight (continuous_extendOneSidedPath p) _
  have hXlim : TendstoInMeasure (μB.prod μW) eX atTop (fun _ => 0) :=
    tendstoInMeasure_cjGaussianPhysicalMeshIntegralError (η := μB) (g := g) hW hGX hgCont hX hI hβ hT₀ hT
  have hXcmp : TendstoInMeasure C.law (fun n p => eX n p.1.1) atTop (fun _ => 0) :=
    tendstoInMeasure_measurePreserving_pullback C.driverLaw (f := eX) hXlim
  have hFst : MeasurePreserving (Prod.fst : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath)
      (μB.prod μW) μB := measurePreserving_fst
  have hBPath : MeasurePreserving (fun p : CJGaussianArraySample => p.1.1.1) C.law μB :=
    hFst.comp C.driverLaw
  let eHeight (n : ℕ) (p : OneSidedRealPath) := cjGaussianPhysicalMeshPathError β n T (cjGaussianHeightPath δ p)
  have hYlim : TendstoInMeasure μB eHeight atTop (fun _ => 0) :=
    tendstoInMeasure_cjGaussianPhysicalMeshPathError (μ := μB)
      (measurable_cjGaussianHeightPath δ).aemeasurable hβ hT₀ hT
  have hYcmp : TendstoInMeasure C.law eY atTop (fun _ => 0) :=
    tendstoInMeasure_measurePreserving_pullback hBPath (f := eHeight) hYlim
  let error (n : ℕ) (p : CJGaussianArraySample) :=
    (cjGaussianHorizontalPrefixError β δ T n p + eX n p.1.1) +
      (cjGaussianVerticalPrefixError β δ T n p + eY n p)
  refine ⟨error, tendstoInMeasure_zero_add_real (tendstoInMeasure_zero_add_real hh hXcmp)
    (tendstoInMeasure_zero_add_real hv hYcmp), ?_⟩
  have hb0 : ∀ᵐ p ∂C.law, p.1.1.1 0 = 0 := hBPath.quasiMeasurePreserving.ae hB.eval_zero_ae_eq_zero
  filter_upwards [ae_cjGaussianFiniteWalk_prefix hβ hδ C, C.gaussianAgreement, hb0,
    C.driverLaw.quasiMeasurePreserving.ae hX0] with p hFinite hGauss hB0 hX00
  intro n t ht
  let k := finiteJacobiCellIndex (n+1) t
  have hk : k ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.succ_pos n) t)
  have hkT : k ≤ finiteJacobiCellIndex (n+1) T := monotone_finiteJacobiCellIndex (n+1) ht.2
  have hWalk := hFinite n k hk
  have hGXeq := cjGaussianIdealHorizontal_eq_physicalMesh hβ δ (p.1.2 n).1.1 (p.1.2 n).1.2
    hB0 (fun j => (hGauss n j).1) (fun j => (hGauss n j).2) t
  have hGYeq := cjGaussianIdealHeight_eq_physicalMesh hβ δ (p.1.2 n).1.1 hB0
    (fun j => (hGauss n j).1) t
  have hXlocal := cjGaussianPhysicalMeshIntegralError_bound hβ hT n
    (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1.1.1)) p.1.1.2 (X p.1.1) ht
  rw [hX00, sub_zero, ← hGXeq] at hXlocal
  have hYlocal := le_cjGaussianPhysicalMeshPathError hβ hT n (cjGaussianHeightPath δ p.1.1.1) ht
  rw [← hGYeq] at hYlocal
  have hXB := abs_le_cjGaussianPrefixAbs hkT (fun j =>
    cjGaussianTrueHorizontal β (p.1.2 n).1.1 (p.1.2 n).1.2 j -
      cjGaussianIdealHorizontal β δ (p.1.2 n).1.1 (p.1.2 n).1.2 j)
  have hYB := abs_le_cjGaussianPrefixAbs hkT (fun j =>
    cjGaussianTrueHeight β (p.1.2 n).1.1 j - cjGaussianIdealHeight β δ (p.1.2 n).1.1 j)
  have hxNon : 0 ≤ eX n p.1.1 := (abs_nonneg _).trans hXlocal
  have hyNon : 0 ≤ eY n p := (abs_nonneg _).trans hYlocal
  have hXNon := cjGaussianPrefixAbs_nonneg (finiteJacobiCellIndex (n+1) T) (fun j =>
    cjGaussianTrueHorizontal β (p.1.2 n).1.1 (p.1.2 n).1.2 j -
      cjGaussianIdealHorizontal β δ (p.1.2 n).1.1 (p.1.2 n).1.2 j)
  have hYNon := cjGaussianPrefixAbs_nonneg (finiteJacobiCellIndex (n+1) T) (fun j =>
    cjGaussianTrueHeight β (p.1.2 n).1.1 j - cjGaussianIdealHeight β δ (p.1.2 n).1.1 j)
  have hLeft := add_nonneg hXNon hxNon
  have hRight := add_nonneg hYNon hyNon
  have hErrorNon : 0 ≤ error n p := add_nonneg hLeft hRight
  rw [abs_of_nonneg hErrorNon]
  constructor
  · change |(finiteJacobiWalk (spectralRawModifiedVerblunsky (p.2 n)) k).1 -
      X p.1.1 (hyperbolicPhysicalTime β t).toNNReal| ≤ _
    rw [hWalk]
    exact (abs_sub_le _ (cjGaussianIdealHorizontal β δ (p.1.2 n).1.1 (p.1.2 n).1.2 k) _).trans
      ((add_le_add hXB hXlocal).trans (le_add_of_nonneg_right hRight))
  · change |(finiteJacobiWalk (spectralRawModifiedVerblunsky (p.2 n)) k).2 -
      cjGaussianHeightPath δ p.1.1.1 (hyperbolicPhysicalTime β t).toNNReal| ≤ _
    rw [hWalk]
    exact (abs_sub_le _ (cjGaussianIdealHeight β δ (p.1.2 n).1.1 k) _).trans
      ((add_le_add hYB hYlocal).trans (le_add_of_nonneg_left hLeft))

end SineBetaMom

end

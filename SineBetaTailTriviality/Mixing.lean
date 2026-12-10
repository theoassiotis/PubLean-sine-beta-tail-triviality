module

public import SineBetaTailTriviality.LocalApproximation
public import SineBetaTailTriviality.ProofInputs
public import SineBetaDLR.VagueLocalConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

/-- Strong mixing restricted to bounded observables in finite inside boxes.
The separation is the paper's translation by `-t`. -/
def LocalBoxMixing (P : PointProcess) : Prop :=
  ∀ (n m : ℕ) (F G : Configuration → ℝ),
    @Measurable Configuration ℝ (insideFiltration n) _ F →
    @Measurable Configuration ℝ (insideFiltration m) _ G →
    Bornology.IsBounded (range F) → Bornology.IsBounded (range G) →
    Tendsto (fun t : ℝ => ∫ γ, F γ * G (translate (-t) γ)
      ∂(P : Measure Configuration)) atTop
      (𝓝 ((∫ γ, F γ ∂(P : Measure Configuration)) *
        ∫ γ, G γ ∂(P : Measure Configuration)))

private theorem integrable_unit_bounded (P : PointProcess) {f : Configuration → ℝ}
    (hf : Measurable f) (hb : ∀ γ, f γ ∈ Icc (0 : ℝ) 1) :
    Integrable f (P : Measure Configuration) := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact ae_of_all _ (fun γ => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb γ).1] using (hb γ).2)

/-- The elementary L¹ error bound needed to pass mixing to indicators. -/
theorem integral_product_distance_le (P : PointProcess)
    {f g F G : Configuration → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hF : Measurable F) (hG : Measurable G)
    (hfb : ∀ γ, f γ ∈ Icc (0 : ℝ) 1) (hgb : ∀ γ, g γ ∈ Icc (0 : ℝ) 1)
    (hFb : ∀ γ, F γ ∈ Icc (0 : ℝ) 1) (hGb : ∀ γ, G γ ∈ Icc (0 : ℝ) 1) :
    |(∫ γ, f γ * g γ ∂(P : Measure Configuration)) -
      ∫ γ, F γ * G γ ∂(P : Measure Configuration)| ≤
      (∫ γ, |f γ - F γ| ∂(P : Measure Configuration)) +
        ∫ γ, |g γ - G γ| ∂(P : Measure Configuration) := by
  have hfg := integrable_unit_bounded P (hf.mul hg) (fun γ =>
    ⟨mul_nonneg (hfb γ).1 (hgb γ).1,
      (mul_le_mul_of_nonneg_right (hfb γ).2 (hgb γ).1).trans (by simpa using (hgb γ).2)⟩)
  have hFG := integrable_unit_bounded P (hF.mul hG) (fun γ =>
    ⟨mul_nonneg (hFb γ).1 (hGb γ).1,
      (mul_le_mul_of_nonneg_right (hFb γ).2 (hGb γ).1).trans (by simpa using (hGb γ).2)⟩)
  have hdf := (integrable_unit_bounded P hf hfb).sub (integrable_unit_bounded P hF hFb)
  have hdg := (integrable_unit_bounded P hg hgb).sub (integrable_unit_bounded P hG hGb)
  have hSub : (∫ γ, f γ * g γ ∂(P : Measure Configuration)) -
      (∫ γ, F γ * G γ ∂(P : Measure Configuration)) =
      ∫ γ, f γ * g γ - F γ * G γ ∂(P : Measure Configuration) :=
    (integral_sub hfg hFG).symm
  rw [hSub]
  calc
    _ ≤ ∫ γ, |f γ * g γ - F γ * G γ| ∂(P : Measure Configuration) := abs_integral_le_integral_abs
    _ ≤ ∫ γ, |f γ - F γ| + |g γ - G γ| ∂(P : Measure Configuration) := by
      apply integral_mono (hfg.sub hFG).abs (hdf.abs.add hdg.abs)
      intro γ
      change |f γ * g γ - F γ * G γ| ≤ |f γ - F γ| + |g γ - G γ|
      calc
        _ = |(f γ - F γ) * g γ + F γ * (g γ - G γ)| := by congr 1; ring
        _ ≤ |(f γ - F γ) * g γ| + |F γ * (g γ - G γ)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hgb γ).1, abs_of_nonneg (hFb γ).1]
          calc
            _ ≤ |f γ - F γ| * 1 + 1 * |g γ - G γ| :=
              add_le_add (mul_le_mul_of_nonneg_left (hgb γ).2 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (hFb γ).2 (abs_nonneg _))
            _ = _ := by ring
    _ = _ := integral_add hdf.abs hdg.abs

/-- The last approximation step in the correlation proof: local strong mixing
and the fixed-shift conclusion of Proposition 3.2 force every raw tail event
to have probability zero or one. -/
theorem tailTrivial_of_localBoxMixing {P : PointProcess}
    (hStationary : IsStationary P) (hInvariant : TailTranslationInvariant P)
    (hMixing : LocalBoxMixing P) : TailTrivial P := by
  classical
  intro A hAtail
  let μ := (P : Measure Configuration)
  let h := A.indicator (fun _ => (1 : ℝ))
  have hA : MeasurableSet A :=
    ((tailSigma_le_exterior (B := ∅) Bornology.isBounded_empty).trans (exteriorSigma_le _)) _ hAtail
  have hh : Measurable h := measurable_const.indicator hA
  have hhb (γ : Configuration) : h γ ∈ Icc (0 : ℝ) 1 := by
    by_cases hγ : γ ∈ A <;> simp [h, hγ]
  obtain ⟨f, hflocal, hfb, hConv⟩ := tail_local_approximation P hA
  have hfm (n : ℕ) : Measurable (f n) := (hflocal n).mono (insideFiltration.le n) le_rfl
  let e : ℕ → ℝ := fun n => ∫ γ, |f n γ - h γ| ∂μ
  have he : Tendsto e atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hConv
    convert hc using 1
    · funext n
      exact integral_norm_eq_lintegral_enorm (((hfm n).sub hh).aestronglyMeasurable)
    · simp
  let p : ℝ := ∫ γ, h γ ∂μ
  have hp : p = (μ A).toReal := by simp [p, h, integral_indicator hA, measureReal_def]
  have hMeans : Tendsto (fun n => ∫ γ, f n γ ∂μ) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) ?_ he
    intro n
    rw [Real.dist_eq, ← integral_sub (integrable_unit_bounded P (hfm n) (hfb n))
      (integrable_unit_bounded P hh hhb)]
    exact abs_integral_le_integral_abs
  have hbound (n : ℕ) : |p - (∫ γ, f n γ ∂μ) ^ 2| ≤ 2 * e n := by
    have hfnBound : Bornology.IsBounded (range (f n)) :=
      (Metric.isBounded_Icc (a := (0 : ℝ)) (b := 1)).subset (by rintro _ ⟨γ, rfl⟩; exact hfb n γ)
    have hm := hMixing n n (f n) (f n) (hflocal n) (hflocal n) hfnBound hfnBound
    have hlim : Tendsto (fun t : ℝ =>
        |p - ∫ γ, f n γ * f n (translate (-t) γ) ∂μ|) atTop
        (𝓝 |p - (∫ γ, f n γ ∂μ) ^ 2|) := by
      simpa only [pow_two] using (tendsto_const_nhds.sub hm).abs
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro t
    let τ := translate (-t)
    have hτm : Measurable τ := Configuration.measurable_translate (-(-t))
    have hτmap : μ.map τ = μ := hStationary (-(-t))
    have hτeq : (fun γ => h (τ γ)) =ᵐ[μ] h := by
      filter_upwards [hInvariant A hAtail (-t)] with γ hγ
      have hmem : τ γ ∈ A ↔ γ ∈ A := Iff.of_eq hγ
      by_cases ha : γ ∈ A <;> simp [h, hmem, ha]
    have hdiag : (∫ γ, h γ * h (τ γ) ∂μ) = p := by
      apply integral_congr_ae
      filter_upwards [hτeq] with γ hγ
      rw [hγ]
      by_cases ha : γ ∈ A <;> simp [h, ha]
    have herr := integral_product_distance_le P hh (hh.comp hτm) (hfm n)
      ((hfm n).comp hτm) hhb (fun γ => hhb (τ γ)) (hfb n) (fun γ => hfb n (τ γ))
    simp only [Function.comp_apply] at herr
    change |(∫ γ, h γ * h (τ γ) ∂μ) - ∫ γ, f n γ * f n (τ γ) ∂μ| ≤ _ at herr
    rw [hdiag] at herr
    have hchange : (∫ γ, |h (τ γ) - f n (τ γ)| ∂μ) = e n := by
      have hm := integral_map_of_stronglyMeasurable (μ := μ) hτm
        (((hh.sub (hfm n)).norm).stronglyMeasurable)
      simpa only [hτmap, Real.norm_eq_abs, Pi.sub_apply, e, abs_sub_comm] using hm.symm
    have he1 : (∫ γ, |h γ - f n γ| ∂(P : Measure Configuration)) = e n := by
      change (∫ γ, |h γ - f n γ| ∂μ) = e n
      simp only [e, abs_sub_comm]
    rw [he1, hchange] at herr
    simpa only [τ, two_mul] using herr
  have hpEq : p = p ^ 2 := by
    have hlim : Tendsto (fun n => |p - (∫ γ, f n γ ∂μ) ^ 2|) atTop
        (𝓝 |p - p ^ 2|) := (tendsto_const_nhds.sub (hMeans.pow 2)).abs
    have hz : |p - p ^ 2| ≤ 0 := by
      have hh := le_of_tendsto_of_tendsto hlim
        (by simpa using tendsto_const_nhds.mul he) (Eventually.of_forall hbound)
      exact hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  have hpCases : p = 0 ∨ p = 1 := by
    have : p * (p - 1) = 0 := by nlinarith [hpEq]
    rcases mul_eq_zero.mp this with hz | ho
    · exact Or.inl hz
    · exact Or.inr (by linarith)
  rcases hpCases with hz | ho
  · left
    exact ((ENNReal.toReal_eq_zero_iff _).mp (hp.symm.trans hz)).resolve_right (measure_ne_top μ A)
  · right
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (by simp)).mp
    simpa using hp.symm.trans ho

theorem theorem_1_1_of_localBoxMixing (hInvariant : proposition_3_2)
    (hMixing : ∀ (β : ℝ) (hβ : 0 < β), LocalBoxMixing (sineBetaLaw β hβ)) :
    theorem_1_1 := by
  intro β hβ
  exact tailTrivial_of_localBoxMixing
    ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ) (hInvariant β hβ) (hMixing β hβ)

def rationalIntervalUnionRegion {p : ℕ} (I : Fin p → RationalInterval) : BoundedRegion where
  carrier := ⋃ i, (I i).carrier
  measurable := MeasurableSet.iUnion (fun _ => measurableSet_Ico)
  bounded := Bornology.isBounded_iUnion.mpr (fun _ => Metric.isBounded_Ico _ _)

theorem measurable_countProduct {p : ℕ} (I : Fin p → RationalInterval) :
    Measurable (countProduct I) := by
  apply Finset.measurable_prod
  intro i _
  exact (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count measurableSet_Ico)

theorem sum_interval_counts {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (γ : Configuration) :
    (∑ i, γ.count (I i).carrier) = γ.count (rationalIntervalUnionRegion I).carrier := by
  have hMass : (∑ i, (γ.count (I i).carrier : ℝ≥0∞)) =
      (γ.count (rationalIntervalUnionRegion I).carrier : ℝ≥0∞) := by
    calc
      _ = ∑ i, γ.measure (I i).carrier := by
        apply Finset.sum_congr rfl
        intro i _
        exact (γ.measure_eq_count measurableSet_Ico (Metric.isBounded_Ico _ _)).symm
      _ = γ.measure (rationalIntervalUnionRegion I).carrier := by
        rw [rationalIntervalUnionRegion, measure_iUnion hI (fun _ => measurableSet_Ico),
          tsum_fintype]
      _ = _ := γ.measure_eq_count (rationalIntervalUnionRegion I).measurable
        (rationalIntervalUnionRegion I).bounded
  exact_mod_cast hMass

/-- Disjointness gives the exact exponential domination used in the paper's
count-product approximation argument. -/
theorem countProduct_sq_le_four_pow_count {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (γ : Configuration) :
    (countProduct I γ) ^ 2 ≤ (4 : ℝ) ^ γ.count (rationalIntervalUnionRegion I).carrier := by
  have hprod : (∏ i, γ.count (I i).carrier) ≤
      2 ^ γ.count (rationalIntervalUnionRegion I).carrier := by
    calc
      _ ≤ ∏ i, 2 ^ γ.count (I i).carrier :=
        Finset.prod_le_prod (fun i _ => (γ.count (I i).carrier).lt_two_pow_self.le)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, sum_interval_counts I hI γ]
  have hsq : (∏ i, γ.count (I i).carrier) ^ 2 ≤
      4 ^ γ.count (rationalIntervalUnionRegion I).carrier := by
    calc
      _ ≤ (2 ^ γ.count (rationalIntervalUnionRegion I).carrier) ^ 2 := Nat.pow_le_pow_left hprod _
      _ = _ := by rw [← pow_mul, mul_comm _ 2, pow_mul]; rfl
  unfold countProduct
  exact_mod_cast hsq

                                                                            
                                                                    
theorem countProduct_memLp_two {P : PointProcess} (hMoment : LocalCountExponentialMoment P)
    {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) :
    MemLp (countProduct I) 2 (P : Measure Configuration) := by
  apply (memLp_two_iff_integrable_sq (measurable_countProduct I).aestronglyMeasurable).mpr
  refine ⟨((measurable_countProduct I).pow_const 2).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _))).mpr
  apply lt_of_le_of_lt (lintegral_mono (fun γ => ?_)) (hMoment (rationalIntervalUnionRegion I))
  have h := ENNReal.ofReal_le_ofReal (countProduct_sq_le_four_pow_count I hI γ)
  simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat] using h

/-- A generator of the paper's real vector space `V`; arity zero gives `1`. -/
structure DisjointCountProduct where
  arity : ℕ
  intervals : Fin arity → RationalInterval
  disjoint : Pairwise (fun i j => Disjoint (intervals i).carrier (intervals j).carrier)

def DisjointCountProduct.eval (I : DisjointCountProduct) : Configuration → ℝ :=
  countProduct I.intervals

theorem DisjointCountProduct.memLp_two {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P) (I : DisjointCountProduct) :
    MemLp I.eval 2 (P : Measure Configuration) :=
  countProduct_memLp_two hMoment I.intervals I.disjoint

def countPolynomial {k : ℕ} (c : Fin k → ℝ) (I : Fin k → DisjointCountProduct) :
    Configuration → ℝ := fun γ => ∑ i, c i * (I i).eval γ

theorem countPolynomial_memLp_two {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P) {k : ℕ}
    (c : Fin k → ℝ) (I : Fin k → DisjointCountProduct) :
    MemLp (countPolynomial c I) 2 (P : Measure Configuration) := by
  exact memLp_finsetSum Finset.univ (fun i _ => ((I i).memLp_two hMoment).const_mul (c i))

                                                                               
                                                                             
                                          
theorem countPolynomial_mixing {P : PointProcess} (hStationary : IsStationary P)
    (hMoment : LocalCountExponentialMoment P) (hCluster : CountClusterDecay P)
    {k l : ℕ} (c : Fin k → ℝ) (I : Fin k → DisjointCountProduct)
    (d : Fin l → ℝ) (J : Fin l → DisjointCountProduct) :
    Tendsto (fun t : ℝ => ∫ γ,
      countPolynomial c I γ * countPolynomial d J (translate (-t) γ)
      ∂(P : Measure Configuration)) atTop
      (𝓝 ((∫ γ, countPolynomial c I γ ∂(P : Measure Configuration)) *
        ∫ γ, countPolynomial d J γ ∂(P : Measure Configuration))) := by
  let μ := (P : Measure Configuration)
  have hPres (t : ℝ) : MeasurePreserving (translate (-t)) μ μ :=
    ⟨Configuration.measurable_translate (-(-t)), hStationary (-(-t))⟩
  have hTerm (i : Fin k) (j : Fin l) (t : ℝ) :
      Integrable (fun γ => (I i).eval γ * (J j).eval (translate (-t) γ)) μ := by
    exact ((I i).memLp_two hMoment).integrable_mul
      (((J j).memLp_two hMoment).comp_measurePreserving (hPres t))
  have hExpand (t : ℝ) :
      (∫ γ, countPolynomial c I γ * countPolynomial d J (translate (-t) γ) ∂μ) =
        ∑ i, ∑ j, c i * d j * (∫ γ, (I i).eval γ * (J j).eval (translate (-t) γ) ∂μ) := by
    have hPoint (γ : Configuration) :
        countPolynomial c I γ * countPolynomial d J (translate (-t) γ) =
        ∑ i, ∑ j, c i * d j * ((I i).eval γ * (J j).eval (translate (-t) γ)) := by
      change (∑ i, c i * (I i).eval γ) *
        (∑ j, d j * (J j).eval (translate (-t) γ)) = _
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hPoint]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => (hTerm i j t).const_mul (c i * d j)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => (hTerm i j t).const_mul (c i * d j))]
    simp only [integral_const_mul]
  have hMean {n : ℕ} (a : Fin n → ℝ) (K : Fin n → DisjointCountProduct) :
      (∫ γ, countPolynomial a K γ ∂μ) = ∑ i, a i * ∫ γ, (K i).eval γ ∂μ := by
    change (∫ γ, ∑ i, a i * (K i).eval γ ∂μ) = _
    rw [integral_finsetSum _ (fun i _ =>
      (((K i).memLp_two hMoment).integrable (by norm_num)).const_mul (a i))]
    simp only [integral_const_mul]
    rfl
  change Tendsto (fun t : ℝ => ∫ γ,
    countPolynomial c I γ * countPolynomial d J (translate (-t) γ) ∂μ) atTop
    (𝓝 ((∫ γ, countPolynomial c I γ ∂μ) * ∫ γ, countPolynomial d J γ ∂μ))
  simp_rw [hExpand]
  rw [hMean c I, hMean d J, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have hc := (tendsto_const_nhds (x := c i * d j)).mul
    (hCluster _ _ (I i).intervals (J j).intervals (I i).disjoint (J j).disjoint)
  convert hc using 1
  · rfl
  · congr 1
    dsimp only [DisjointCountProduct.eval, μ]
    ring

structure CountPolynomialData where
  size : ℕ
  coeff : Fin size → ℝ
  terms : Fin size → DisjointCountProduct

def CountPolynomialData.eval (Q : CountPolynomialData) : Configuration → ℝ :=
  countPolynomial Q.coeff Q.terms

theorem CountPolynomialData.memLp_two {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P) (Q : CountPolynomialData) :
    MemLp Q.eval 2 (P : Measure Configuration) :=
  countPolynomial_memLp_two hMoment Q.coeff Q.terms

/-- Density of count polynomials in L², as used in the correlation proof.
The paper establishes it through fine-partition void indicators and a monotone
class argument on the full-measure simple subspace. -/
def CountPolynomialL2Dense (P : PointProcess) (hMoment : LocalCountExponentialMoment P) : Prop :=
  ∀ f : L2 P, ∃ Q : ℕ → CountPolynomialData,
    Tendsto (fun n => ((Q n).memLp_two hMoment).toLp (Q n).eval) atTop (𝓝 f)

def l2One (P : PointProcess) : L2 P :=
  (memLp_const (1 : ℝ) : MemLp (fun _ : Configuration => (1 : ℝ)) 2
    (P : Measure Configuration)).toLp _

def l2Mean {P : PointProcess} (f : L2 P) : ℝ := inner ℝ f (l2One P)

theorem inner_toLp_eq_integral_mul {P : PointProcess} {f g : Configuration → ℝ}
    (hf : MemLp f 2 (P : Measure Configuration))
    (hg : MemLp g 2 (P : Measure Configuration)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ γ, f γ * g γ ∂(P : Measure Configuration) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with γ hfγ hgγ
  simp [hfγ, hgγ, mul_comm]

theorem l2Mean_toLp {P : PointProcess} {f : Configuration → ℝ}
    (hf : MemLp f 2 (P : Measure Configuration)) :
    l2Mean (hf.toLp f) = ∫ γ, f γ ∂(P : Measure Configuration) := by
  unfold l2Mean l2One
  rw [inner_toLp_eq_integral_mul]
  simp

def l2Translate {P : PointProcess} (hStationary : IsStationary P) (t : ℝ) :
    L2 P →ₗᵢ[ℝ] L2 P :=
  Lp.compMeasurePreservingₗᵢ ℝ (translate (-t))
    ⟨Configuration.measurable_translate (-(-t)), hStationary (-(-t))⟩

theorem l2Translate_toLp_correlation {P : PointProcess} (hStationary : IsStationary P)
    {f g : Configuration → ℝ} (hf : MemLp f 2 (P : Measure Configuration))
    (hg : MemLp g 2 (P : Measure Configuration)) (t : ℝ) :
    inner ℝ (hf.toLp f) (l2Translate hStationary t (hg.toLp g)) =
      ∫ γ, f γ * g (translate (-t) γ) ∂(P : Measure Configuration) := by
  exact inner_toLp_eq_integral_mul hf
    (hg.comp_measurePreserving ⟨Configuration.measurable_translate (-(-t)), hStationary (-(-t))⟩)

/-- Cauchy--Schwarz makes the coefficient approximation uniform in translation. -/
theorem tendstoUniformly_l2_coefficients {P : PointProcess} (hStationary : IsStationary P)
    {f g : L2 P} {F G : ℕ → L2 P} (hF : Tendsto F atTop (𝓝 f))
    (hG : Tendsto G atTop (𝓝 g)) :
    TendstoUniformly (fun n t => inner ℝ (F n) (l2Translate hStationary t (G n)))
      (fun t => inner ℝ f (l2Translate hStationary t g)) atTop := by
  have hErr : Tendsto (fun n => ‖F n - f‖ * ‖G n‖ + ‖f‖ * ‖G n - g‖) atTop (𝓝 0) := by
    have hF0 : Tendsto (fun n => ‖F n - f‖) atTop (𝓝 0) := by
      simpa using (hF.sub_const f).norm
    have hG0 : Tendsto (fun n => ‖G n - g‖) atTop (𝓝 0) := by
      simpa using (hG.sub_const g).norm
    simpa using (hF0.mul hG.norm).add (hG0.const_mul ‖f‖)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hErr).2 ε hε] with n hn
  intro t
  rw [Real.dist_eq, abs_sub_comm]
  apply lt_of_le_of_lt ?_ hn
  have hExpand : inner ℝ (F n) (l2Translate hStationary t (G n)) -
      inner ℝ f (l2Translate hStationary t g) =
      inner ℝ (F n - f) (l2Translate hStationary t (G n)) +
        inner ℝ f (l2Translate hStationary t (G n - g)) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [hExpand]
  calc
    _ ≤ |inner ℝ (F n - f) (l2Translate hStationary t (G n))| +
        |inner ℝ f (l2Translate hStationary t (G n - g))| := abs_add_le _ _
    _ ≤ ‖F n - f‖ * ‖l2Translate hStationary t (G n)‖ +
        ‖f‖ * ‖l2Translate hStationary t (G n - g)‖ :=
      add_le_add (by simpa only [Real.norm_eq_abs] using
        _root_.norm_inner_le_norm (𝕜 := ℝ) (F n - f) (l2Translate hStationary t (G n)))
        (by simpa only [Real.norm_eq_abs] using
          _root_.norm_inner_le_norm (𝕜 := ℝ) f (l2Translate hStationary t (G n - g)))
    _ = _ := by rw [(l2Translate hStationary t).norm_map, (l2Translate hStationary t).norm_map]

/-- The final Cauchy--Schwarz step of the source proof, with the unresolved
void-event density argument exposed precisely as `CountPolynomialL2Dense`. -/
theorem l2_mixing_of_countPolynomial_dense {P : PointProcess}
    (hStationary : IsStationary P) (hMoment : LocalCountExponentialMoment P)
    (hCluster : CountClusterDecay P) (hDense : CountPolynomialL2Dense P hMoment)
    (f g : L2 P) :
    Tendsto (fun t : ℝ => inner ℝ f (l2Translate hStationary t g)) atTop
      (𝓝 (l2Mean f * l2Mean g)) := by
  obtain ⟨F, hF⟩ := hDense f
  obtain ⟨G, hG⟩ := hDense g
  apply (tendstoUniformly_l2_coefficients hStationary hF hG).tendsto_of_eventually_tendsto
    (L := fun n => l2Mean (((F n).memLp_two hMoment).toLp (F n).eval) *
      l2Mean (((G n).memLp_two hMoment).toLp (G n).eval))
  · apply Eventually.of_forall
    intro n
    have hm := countPolynomial_mixing hStationary hMoment hCluster
      (F n).coeff (F n).terms (G n).coeff (G n).terms
    simpa only [l2Translate_toLp_correlation, l2Mean_toLp, CountPolynomialData.eval] using hm
  · exact (hF.inner (𝕜 := ℝ) tendsto_const_nhds).mul
      (hG.inner (𝕜 := ℝ) tendsto_const_nhds)

theorem localBoxMixing_of_countPolynomial_dense {P : PointProcess}
    (hStationary : IsStationary P) (hMoment : LocalCountExponentialMoment P)
    (hCluster : CountClusterDecay P) (hDense : CountPolynomialL2Dense P hMoment) :
    LocalBoxMixing P := by
  intro n m f g hf hg hfb hgb
  have hfm : Measurable f := hf.mono (insideFiltration.le n) le_rfl
  have hgm : Measurable g := hg.mono (insideFiltration.le m) le_rfl
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hfb
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hgb
  have hf2 : MemLp f 2 (P : Measure Configuration) :=
    MemLp.of_bound hfm.aestronglyMeasurable C (ae_of_all _ (fun γ => hC _ ⟨γ, rfl⟩))
  have hg2 : MemLp g 2 (P : Measure Configuration) :=
    MemLp.of_bound hgm.aestronglyMeasurable D (ae_of_all _ (fun γ => hD _ ⟨γ, rfl⟩))
  have hm := l2_mixing_of_countPolynomial_dense hStationary hMoment hCluster hDense
    (hf2.toLp f) (hg2.toLp g)
  simpa only [l2Translate_toLp_correlation, l2Mean_toLp] using hm

                                                                          
                                                                          
                                                                  
theorem theorem_1_1_correlation_of_inputs (hInvariant : proposition_3_2)
    (hMoment : ∀ (β : ℝ) (hβ : 0 < β),
      LocalCountExponentialMoment (sineBetaLaw β hβ))
    (hCluster : ∀ (β : ℝ) (hβ : 0 < β), CountClusterDecay (sineBetaLaw β hβ))
    (hDense : ∀ (β : ℝ) (hβ : 0 < β),
      CountPolynomialL2Dense (sineBetaLaw β hβ) (hMoment β hβ)) : theorem_1_1 := by
  apply theorem_1_1_of_localBoxMixing hInvariant
  intro β hβ
  exact localBoxMixing_of_countPolynomial_dense
    ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ)
    (hMoment β hβ) (hCluster β hβ) (hDense β hβ)

end

end SineBetaTailTriviality

end

module

public import CollisionNoncollision.CoreEnergyAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Product and chain rules on the form's original labelled smooth core. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Finset
open scoped Classical ContDiff ENNReal

noncomputable section

theorem IsLocalSmooth.comp {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) : IsLocalSmooth (ψ ∘ f) := by
  obtain ⟨r, hr, hfr⟩ := hf.1
  obtain ⟨M, hM⟩ := hf.2.1
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (-M) M)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  refine ⟨⟨r, hr, hψ.continuous.measurable.comp hfr⟩, ⟨K, fun θ => ?_⟩, fun r hr η n => ?_⟩
  · simpa only [Function.comp_apply, Real.norm_eq_abs] using hK (f θ) (abs_le.mp (hM θ))
  · exact (hψ.contDiffOn (s := univ)).comp (hf.2.2 r hr η n) (mapsTo_univ _ _)

theorem IsLocalSmooth.mul {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) : IsLocalSmooth (f * g) := by
  obtain ⟨r, hr, hfr⟩ := hf.1
  obtain ⟨s, _, hgs⟩ := hg.1
  obtain ⟨M, hM⟩ := hf.2.1
  obtain ⟨N, hN⟩ := hg.2.1
  refine ⟨⟨max r s, hr.trans_le (le_max_left _ _),
    (measurable_local_mono (le_max_left r s) hfr).mul (measurable_local_mono (le_max_right r s) hgs)⟩,
    ⟨M * N, fun θ => ?_⟩, fun r hr η n => ?_⟩
  · simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hM θ) (hN θ) (abs_nonneg _) ((abs_nonneg _).trans (hM θ))
  · exact (hf.2.2 r hr η n).mul (hg.2.2 r hr η n)

private theorem sectorRep_at_windowCoordinates (r : ℝ) (θ : Configuration) (f : Configuration → ℝ) :
    sectorRep r θ f (windowCoordinates r θ) = f θ := by
  rw [sectorRep, (windowCoordinates_spec r θ).1, exterior_add_interior]

private def partialAt (r : ℝ) (θ : Configuration) (f : Configuration → ℝ)
    (i : Fin (θ.count (window r))) : ℝ :=
  fderiv ℝ (sectorRep r θ f) (windowCoordinates r θ) (Pi.single i 1)

private theorem partialAt_mul {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) {r : ℝ} (hr : 0 < r) (θ : Configuration) (i : Fin (θ.count (window r))) :
    partialAt r θ (f * g) i = f θ * partialAt r θ g i + g θ * partialAt r θ f i := by
  let x := windowCoordinates r θ
  have hx := (windowCoordinates_spec r θ).2
  have hdf := (differentiableAt_sectorRep hf hr θ hx).hasFDerivAt
  have hdg := (differentiableAt_sectorRep hg hr θ hx).hasFDerivAt
  have hh := (hdf.mul hdg).fderiv
  change fderiv ℝ (sectorRep r θ f * sectorRep r θ g) x _ = _
  rw [hh]
  simp only [add_apply, smul_apply, smul_eq_mul, sectorRep_at_windowCoordinates, partialAt]

private theorem partialAt_comp {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {r : ℝ} (hr : 0 < r) (θ : Configuration)
    (i : Fin (θ.count (window r))) :
    partialAt r θ (ψ ∘ f) i = deriv ψ (f θ) * partialAt r θ f i := by
  let x := windowCoordinates r θ
  have hdf := (differentiableAt_sectorRep hf hr θ (windowCoordinates_spec r θ).2).hasFDerivAt
  have hdψ := (hψ.differentiable (by simp) (sectorRep r θ f x)).hasDerivAt
  have hh := (hdψ.comp_hasFDerivAt x hdf).fderiv
  change fderiv ℝ (ψ ∘ sectorRep r θ f) x _ = _
  rw [hh]
  simp only [smul_apply, smul_eq_mul, partialAt, x, sectorRep_at_windowCoordinates]

private theorem windowSquare_le_two_of_partials {r : ℝ} {θ : Configuration}
    {f g h : Configuration → ℝ} (a b : ℝ)
    (hd : ∀ i, partialAt r θ h i = a * partialAt r θ f i + b * partialAt r θ g i) :
    windowSquare r h θ ≤
      2 * (ENNReal.ofReal (a ^ 2) * windowSquare r f θ +
        ENNReal.ofReal (b ^ 2) * windowSquare r g θ) := by
  let Q (v : Configuration → ℝ) : ℝ := 1 / 2 * ∑ i, partialAt r θ v i ^ 2
  have hQ (v : Configuration → ℝ) : 0 ≤ Q v := by dsimp [Q]; positivity
  have hr (v : Configuration → ℝ) : windowSquare r v θ = ENNReal.ofReal (Q v) := rfl
  have hsum : (∑ i, partialAt r θ h i ^ 2) ≤
      ∑ i, (2 * (a ^ 2 * partialAt r θ f i ^ 2 + b ^ 2 * partialAt r θ g i ^ 2)) := by
    apply sum_le_sum
    intro i _
    rw [hd]
    nlinarith [sq_nonneg (a * partialAt r θ f i - b * partialAt r θ g i)]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  simp only [hr]
  rw [← ENNReal.ofReal_mul (sq_nonneg a), ← ENNReal.ofReal_mul (sq_nonneg b),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [Q]
  linarith [hsum]

theorem windowSquare_comp {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {r : ℝ} (hr : 0 < r) (θ : Configuration) :
    windowSquare r (ψ ∘ f) θ = ENNReal.ofReal (deriv ψ (f θ) ^ 2) * windowSquare r f θ := by
  change ENNReal.ofReal (1 / 2 * ∑ i, partialAt r θ (ψ ∘ f) i ^ 2) =
    ENNReal.ofReal (deriv ψ (f θ) ^ 2) * ENNReal.ofReal (1 / 2 * ∑ i, partialAt r θ f i ^ 2)
  simp_rw [partialAt_comp hf hψ hr θ, mul_pow]
  rw [← mul_sum, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem squareField_comp {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (θ : Configuration) :
    squareField (ψ ∘ f) θ = ENNReal.ofReal (deriv ψ (f θ) ^ 2) * squareField f θ := by
  unfold squareField
  have h (n : ℕ) := windowSquare_comp hf hψ (by positivity : 0 < (n : ℝ) + 1) θ
  simp_rw [h]
  rw [ENNReal.mul_iSup]

theorem squareField_mul_le {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) (θ : Configuration) :
    squareField (f * g) θ ≤
      2 * (ENNReal.ofReal (f θ ^ 2) * squareField g θ +
        ENNReal.ofReal (g θ ^ 2) * squareField f θ) := by
  apply iSup_le
  intro n
  exact (windowSquare_le_two_of_partials (f θ) (g θ)
    (partialAt_mul hf hg (by positivity : 0 < (n : ℝ) + 1) θ)).trans
    (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (le_iSup (fun k : ℕ => windowSquare ((k : ℝ) + 1) g θ) n))
      (mul_le_mul' le_rfl (le_iSup (fun k : ℕ => windowSquare ((k : ℝ) + 1) f θ) n))))

theorem IsLocalSmooth.memLp {μ : Law} {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    MemLp f 2 (μ : Measure Configuration) := by
  obtain ⟨M, hM⟩ := hf.2.1
  exact MemLp.of_bound (measurable_of_isLocal hf.1).aestronglyMeasurable M
    (ae_of_all _ fun θ => by simpa only [Real.norm_eq_abs] using hM θ)

private theorem ofReal_sq_le_of_abs_le {x M : ℝ} (h : |x| ≤ M) :
    ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
  apply ENNReal.ofReal_le_ofReal
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

theorem preEnergy_comp_le {μ : Law} {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {D : ℝ} (hD : ∀ x, |deriv ψ x| ≤ D) :
    preEnergy μ (ψ ∘ f) ≤ ENNReal.ofReal (D ^ 2) * preEnergy μ f := by
  rw [preEnergy, preEnergy, ← lintegral_const_mul _ (measurable_squareField hf)]
  apply lintegral_mono
  intro θ
  rw [squareField_comp hf hψ]
  exact mul_le_mul' (ofReal_sq_le_of_abs_le (hD (f θ))) le_rfl

theorem IsCore.comp {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {D : ℝ} (hD : ∀ x, |deriv ψ x| ≤ D) :
    IsCore μ (ψ ∘ f) := by
  have hs := hf.1.comp hψ
  exact ⟨hs, hs.memLp, (preEnergy_comp_le hf.1 hψ hD).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2)⟩

/-- The integrated Leibniz estimate keeps the pointwise weights, so it can
bound the cost of cutting a fixed function off on a small open set. -/
theorem preEnergy_mul_le_weighted {μ : Law} {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) :
    preEnergy μ (f * g) ≤ 2 *
      ((∫⁻ θ, ENNReal.ofReal (f θ ^ 2) * squareField g θ ∂(μ : Measure Configuration)) +
        ∫⁻ θ, ENNReal.ofReal (g θ ^ 2) * squareField f θ ∂(μ : Measure Configuration)) := by
  have hF : Measurable (fun θ => ENNReal.ofReal (f θ ^ 2) * squareField g θ) :=
    ((measurable_of_isLocal hf.1).pow_const 2).ennreal_ofReal.mul (measurable_squareField hg)
  have hG : Measurable (fun θ => ENNReal.ofReal (g θ ^ 2) * squareField f θ) :=
    ((measurable_of_isLocal hg.1).pow_const 2).ennreal_ofReal.mul (measurable_squareField hf)
  have hFG : Measurable (fun θ => ENNReal.ofReal (f θ ^ 2) * squareField g θ +
      ENNReal.ofReal (g θ ^ 2) * squareField f θ) := hF.add hG
  calc
    _ ≤ ∫⁻ θ, 2 * (ENNReal.ofReal (f θ ^ 2) * squareField g θ +
        ENNReal.ofReal (g θ ^ 2) * squareField f θ) ∂(μ : Measure Configuration) :=
      lintegral_mono (squareField_mul_le hf hg)
    _ = _ := by rw [lintegral_const_mul _ hFG, lintegral_add_left hF]

theorem IsCore.mul {μ : Law} {f g : Configuration → ℝ} (hf : IsCore μ f) (hg : IsCore μ g) :
    IsCore μ (f * g) := by
  have hs := hf.1.mul hg.1
  refine ⟨hs, hs.memLp, (preEnergy_mul_le_weighted hf.1 hg.1).trans_lt ?_⟩
  obtain ⟨M, hM⟩ := hf.1.2.1
  obtain ⟨N, hN⟩ := hg.1.2.1
  have hb {u v : Configuration → ℝ} (hv : IsCore μ v) {K : ℝ} (hK : ∀ θ, |u θ| ≤ K) :
      (∫⁻ θ, ENNReal.ofReal (u θ ^ 2) * squareField v θ ∂(μ : Measure Configuration)) < ⊤ := by
    calc
      _ ≤ ∫⁻ θ, ENNReal.ofReal (K ^ 2) * squareField v θ ∂(μ : Measure Configuration) :=
        lintegral_mono fun θ => mul_le_mul' (ofReal_sq_le_of_abs_le (hK θ)) le_rfl
      _ < ⊤ := by
        rw [lintegral_const_mul _ (measurable_squareField hv.1)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2.2
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hb hg hM, hb hf hN⟩)

end

end CollisionNoncollision

end

module

public import CollisionNoncollision.PairSmooth
public import CollisionNoncollision.Disintegration

/-! The configuration-space energy estimate (2.11).
A larger window contains the spatial support and every moving coordinate of
the original chart. Discarding the extra squared derivatives gives a bound
uniform over the windows used to define the square field. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Finset
open scoped Classical ContDiff ENNReal NNReal Topology

noncomputable section

/-- The squared two-label weight in (2.11). -/
def pairEnergyIntegrand (A : ℝ → ℝ → ℝ≥0∞) (z : Tuple 2) : ℝ≥0∞ :=
  (A (z 0) (z 1)) ^ 2

/-- The ordered three-label cross term in (2.11). -/
def tripleEnergyIntegrand (A : ℝ → ℝ → ℝ≥0∞) (z : Tuple 3) : ℝ≥0∞ :=
  A (z 0) (z 1) * A (z 0) (z 2)

theorem measurable_pairEnergyIntegrand {A : ℝ → ℝ → ℝ≥0∞}
    (hA : Measurable (fun p : ℝ × ℝ => A p.1 p.2)) :
    Measurable (pairEnergyIntegrand A) := by
  have hcoords : Measurable (fun z : Tuple 2 => (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm : Measurable (fun z : Tuple 2 => A (z 0) (z 1)) := hA.comp hcoords
  exact hm.pow_const 2

theorem measurable_tripleEnergyIntegrand {A : ℝ → ℝ → ℝ≥0∞}
    (hA : Measurable (fun p : ℝ × ℝ => A p.1 p.2)) :
    Measurable (tripleEnergyIntegrand A) := by
  have hm (i : Fin 3) : Measurable (fun z : Tuple 3 => A (z 0) (z i)) := by
    have hcoords : Measurable (fun z : Tuple 3 => (z 0, z i)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply i)
    exact hA.comp hcoords
  exact (hm 1).mul (hm 2)

private theorem ofReal_sum_eq_lintegral_factorial {n k : ℕ} (z : Tuple n)
    (F : Tuple k → ℝ) (hF : ∀ u, 0 ≤ F u) :
    ENNReal.ofReal (∑ p : Fin k ↪ Fin n, F (z ∘ p)) =
      ∫⁻ u, ENNReal.ofReal (F u) ∂(factorialMeasure (SineBetaDLR.Configuration.ofTuple z) k) := by
  rw [factorialMeasure_ofTuple, lintegral_sum_measure, ENNReal.ofReal_sum_of_nonneg]
  · simp only [lintegral_dirac, tsum_fintype]
  · exact fun _ _ => hF _

set_option backward.isDefEq.respectTransparency false in
/-- The ordered finite estimate bounds every window derivative of the actual
configuration cutoff. The right hand side integrates against the original
configuration, with full factorial multiplicity. -/
theorem windowSquare_pairCutoff_le_factorial {spatialCut h Φ : ℝ → ℝ} {R₀ C : ℝ}
    (hs : ∀ x ∉ window R₀, spatialCut x = 0)
    (hSpatial : ∀ x, 0 ≤ spatialCut x) (hGap : ∀ x, 0 ≤ h x)
    (hKernel : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      spatialCut p.1 * spatialCut p.2 * h (p.1 - p.2)))
    (hEven : ∀ x, h (-x) = h x)
    (hPhi : Differentiable ℝ Φ) (hPhiBound : ∀ x, |deriv Φ x| ≤ C)
    {A : ℝ → ℝ → ℝ}
    (hA : ∀ x y, |deriv (fun t => spatialCut t * spatialCut y * h (t - y)) x| ≤ A x y)
    (s : ℝ) (θ : Configuration) :
    windowSquare s (pairCutoff spatialCut h Φ) θ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (2 * C) ^ 2) *
      ((∫⁻ u, pairEnergyIntegrand (fun x y => ENNReal.ofReal (A x y)) u
          ∂(factorialMeasure θ 2)) +
        ∫⁻ u, tripleEnergyIntegrand (fun x y => ENNReal.ofReal (A x y)) u
          ∂(factorialMeasure θ 3)) := by
  let R := max s R₀
  let n := θ.count (window s)
  let x : Tuple n := windowCoordinates s θ
  let m := (exterior s θ).count (window R)
  let y : Tuple m := windowCoordinates R (exterior s θ)
  let z := Fin.append y x
  let g (a b : ℝ) := spatialCut a * spatialCut b * h (a - b)
  let G := Φ ∘ finitePairSum g (n := m + n)
  let K : ℝ := (1 / 2) * (2 * C) ^ 2
  have hsR : s ≤ R := le_max_left _ _
  have hs' : ∀ t ∉ window R, spatialCut t = 0 :=
    fun t ht => hs t (fun ht' => ht (window_subset_of_le (le_max_right _ _) ht'))
  have hx := windowCoordinates_spec s θ
  have hy := (windowCoordinates_spec R (exterior s θ)).1
  have hz : SineBetaDLR.Configuration.ofTuple z = interior R θ := by
    dsimp only [z]
    rw [ofTuple_append, hy, ← interior_add_ofTuple hsR hx.2, hx.1, exterior_add_interior]
  have hrep : sectorRep s θ (pairCutoff spatialCut h Φ) (n := n) =ᶠ[𝓝 x]
      fun w => G (Fin.append y w) := by
    have he : ∀ᶠ w in 𝓝 x, w ∈ windowTuples s n := (isOpen_windowTuples s n).mem_nhds hx.2
    exact he.mono (pairCutoff_sectorRep_eqOn hsR θ y hy hs' hSpatial hGap)
  have hsumSmooth : ContDiff ℝ ∞ (finitePairSum g (n := m + n)) :=
    contDiff_finitePairSum hKernel
  have hsumDiff := hsumSmooth.differentiable (by simp) z
  have hG : DifferentiableAt ℝ G z := (hPhi (finitePairSum g z)).comp z hsumDiff
  have hgSymm (a b : ℝ) : g a b = g b a := by
    have he := hEven (a - b)
    rw [neg_sub] at he
    simp only [g, he, mul_comm (spatialCut b)]
  have hgDiff (a b : ℝ) : DifferentiableAt ℝ (fun t => g t b) a := by
    have he : ContDiff ℝ ∞ (fun t : ℝ => (t, b)) := contDiff_id.prodMk contDiff_const
    exact (hKernel.comp he).differentiable (by simp) a
  have hA0 (a b : ℝ) : 0 ≤ A a b := (abs_nonneg _).trans (hA a b)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfinite := finitePairCutoff_energy_le z hgSymm hgDiff hsumDiff (hPhi _)
    (hPhiBound _) hA
  have hderiv (i : Fin n) :
      fderiv ℝ (sectorRep s θ (pairCutoff spatialCut h Φ) (n := n)) x (Pi.single i 1) =
        fderiv ℝ G z (Pi.single (Fin.natAdd m i) 1) := by
    rw [hrep.fderiv_eq]
    exact fderiv_append_right_single y x hG i
  have hsum :
      (∑ i : Fin n, (fderiv ℝ G z (Pi.single (Fin.natAdd m i) 1)) ^ 2) ≤
        ∑ i, (fderiv ℝ G z (Pi.single i 1)) ^ 2 := by
    let e := Fin.natAddEmb m (m := n)
    change (∑ i, (fderiv ℝ G z (Pi.single (e i) 1)) ^ 2) ≤ _
    rw [← sum_map (f := fun i => (fderiv ℝ G z (Pi.single i 1)) ^ 2) univ e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  let a (u v : ℝ) := ENNReal.ofReal (A u v)
  have hp :
      ENNReal.ofReal (∑ p : Fin 2 ↪ Fin (m + n), (A (z (p 0)) (z (p 1))) ^ 2) =
        ∫⁻ u, pairEnergyIntegrand a u ∂(factorialMeasure (interior R θ) 2) := by
    rw [← hz]
    simpa only [pairEnergyIntegrand, a, Function.comp_apply, ENNReal.ofReal_pow (hA0 _ _)] using
      ofReal_sum_eq_lintegral_factorial z (fun u : Tuple 2 => (A (u 0) (u 1)) ^ 2)
        (fun _ => sq_nonneg _)
  have ht :
      ENNReal.ofReal (∑ p : Fin 3 ↪ Fin (m + n), A (z (p 0)) (z (p 1)) * A (z (p 0)) (z (p 2))) =
        ∫⁻ u, tripleEnergyIntegrand a u ∂(factorialMeasure (interior R θ) 3) := by
    rw [← hz]
    simpa only [tripleEnergyIntegrand, a, Function.comp_apply, ENNReal.ofReal_mul (hA0 _ _)] using
      ofReal_sum_eq_lintegral_factorial z (fun u : Tuple 3 => A (u 0) (u 1) * A (u 0) (u 2))
        (fun _ => mul_nonneg (hA0 _ _) (hA0 _ _))
  have weight_le (k : ℕ) : factorialMeasure (interior R θ) k ≤ factorialMeasure θ k := by
    rw [interior, ← factorialMeasure_restrict]
    exact Measure.restrict_le_self
  change (ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i : Fin n,
    (fderiv ℝ (sectorRep s θ (pairCutoff spatialCut h Φ) (n := n)) x (Pi.single i 1)) ^ 2)) ≤ _
  simp_rw [hderiv]
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans hfinite)).trans ?_
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => mul_nonneg (hA0 _ _) (hA0 _ _)), hp, ht]
  exact mul_le_mul' le_rfl (add_le_add (lintegral_mono' (weight_le 2) le_rfl)
    (lintegral_mono' (weight_le 3) le_rfl))

/-- The configuration square field bound survives the supremum over windows
and the expectation. Applying the actual correlation identities then gives
(2.11) in tuple-space volume. -/
theorem preEnergy_pairCutoff_le_correlations {μ : Law} {ρ₂ : Tuple 2 → ℝ≥0}
    {ρ₃ : Tuple 3 → ℝ≥0} (hρ₂ : IsCorrelation μ 2 ρ₂) (hρ₃ : IsCorrelation μ 3 ρ₃)
    {spatialCut h Φ : ℝ → ℝ} {R₀ C : ℝ}
    (hs : ∀ x ∉ window R₀, spatialCut x = 0)
    (hSpatial : ∀ x, 0 ≤ spatialCut x) (hGap : ∀ x, 0 ≤ h x)
    (hKernel : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      spatialCut p.1 * spatialCut p.2 * h (p.1 - p.2)))
    (hEven : ∀ x, h (-x) = h x)
    (hPhi : Differentiable ℝ Φ) (hPhiBound : ∀ x, |deriv Φ x| ≤ C)
    {A : ℝ → ℝ → ℝ}
    (hA : ∀ x y, |deriv (fun t => spatialCut t * spatialCut y * h (t - y)) x| ≤ A x y)
    (hAm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (A p.1 p.2))) :
    preEnergy μ (pairCutoff spatialCut h Φ) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (2 * C) ^ 2) *
      ((∫⁻ u, pairEnergyIntegrand (fun x y => ENNReal.ofReal (A x y)) u * (ρ₂ u : ℝ≥0∞)) +
        ∫⁻ u, tripleEnergyIntegrand (fun x y => ENNReal.ofReal (A x y)) u * (ρ₃ u : ℝ≥0∞)) := by
  let a (x y : ℝ) := ENNReal.ofReal (A x y)
  let f₂ (θ : Configuration) := ∫⁻ u, pairEnergyIntegrand a u ∂(factorialMeasure θ 2)
  let f₃ (θ : Configuration) := ∫⁻ u, tripleEnergyIntegrand a u ∂(factorialMeasure θ 3)
  let c := ENNReal.ofReal ((1 / 2 : ℝ) * (2 * C) ^ 2)
  have hm₂ := measurable_pairEnergyIntegrand (A := a) hAm
  have hm₃ := measurable_tripleEnergyIntegrand (A := a) hAm
  calc
    _ ≤ ∫⁻ θ, c * (f₂ θ + f₃ θ) ∂(μ : Measure Configuration) := by
      apply lintegral_mono
      intro θ
      apply iSup_le
      intro n
      exact windowSquare_pairCutoff_le_factorial hs hSpatial hGap hKernel hEven hPhi hPhiBound
        hA ((n : ℝ) + 1) θ
    _ = c * ((∫⁻ θ, f₂ θ ∂(μ : Measure Configuration)) +
        ∫⁻ θ, f₃ θ ∂(μ : Measure Configuration)) := by
      rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top,
        lintegral_add_left (measurable_lintegral_factorialMeasure 2 hm₂) f₃]
    _ = _ := by
      rw [hρ₂.2.2.2 _ hm₂, hρ₃.2.2.2 _ hm₃]

end

end CollisionNoncollision

end

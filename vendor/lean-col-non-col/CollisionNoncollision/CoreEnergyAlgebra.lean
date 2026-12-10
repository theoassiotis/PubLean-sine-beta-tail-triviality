module

public import CollisionNoncollision.WindowSquareMeasurable

/-! Algebra of the actual smooth local core and square field in §1.1.
Locality windows are enlarged before combining functions; the energy statements
use the intrinsic square field already checked in `WindowSquare`. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Finset
open scoped Classical ContDiff ENNReal Topology

noncomputable section

/-- Nested window restrictions retain exactly the smaller interior. -/
theorem interior_interior_of_le {r R : ℝ} (h : r ≤ R) (θ : Configuration) :
    interior r (interior R θ) = interior r θ := by
  apply SineBetaDLR.Configuration.ext_measure
  change (θ.measure.restrict (window R)).restrict (window r) = θ.measure.restrict (window r)
  rw [Measure.restrict_restrict (measurableSet_window r),
    inter_eq_left.mpr (window_subset_of_le h)]

/-- A window-measurable function remains window-measurable after enlargement. -/
theorem measurable_local_mono {f : Configuration → ℝ} {r R : ℝ} (h : r ≤ R)
    (hf : @Measurable Configuration ℝ (MeasurableSpace.comap (interior r) inferInstance)
      inferInstance f) :
    @Measurable Configuration ℝ (MeasurableSpace.comap (interior R) inferInstance)
      inferInstance f := by
  have hglobal : Measurable f := Measurable.of_comap_le (hf.comap_le.trans
    (SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r)).comap_le)
  have heq : f = f ∘ interior R := by
    funext θ
    exact eq_of_interior_eq hf (interior_interior_of_le h θ).symm
  rw [heq]
  exact hglobal.comp (comap_measurable (interior R))

theorem IsLocal.add {f g : Configuration → ℝ} (hf : IsLocal f) (hg : IsLocal g) : IsLocal (f + g) := by
  obtain ⟨r, hr, hfr⟩ := hf
  obtain ⟨s, _, hgs⟩ := hg
  exact ⟨max r s, hr.trans_le (le_max_left _ _),
    (measurable_local_mono (le_max_left r s) hfr).add
      (measurable_local_mono (le_max_right r s) hgs)⟩

theorem IsLocal.neg {f : Configuration → ℝ} (hf : IsLocal f) : IsLocal (-f) := by
  obtain ⟨r, hr, hfr⟩ := hf
  exact ⟨r, hr, hfr.neg⟩

theorem IsLocal.sub {f g : Configuration → ℝ} (hf : IsLocal f) (hg : IsLocal g) : IsLocal (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[simp] theorem sectorRep_add (r : ℝ) (η : Configuration) (f g : Configuration → ℝ) (n : ℕ) :
    sectorRep r η (f + g) (n := n) = sectorRep r η f + sectorRep r η g := rfl

@[simp] theorem sectorRep_zero (r : ℝ) (η : Configuration) (n : ℕ) :
    sectorRep r η (0 : Configuration → ℝ) (n := n) = 0 := rfl

@[simp] theorem sectorRep_neg (r : ℝ) (η : Configuration) (f : Configuration → ℝ) (n : ℕ) :
    sectorRep r η (-f) (n := n) = -sectorRep r η f := rfl

@[simp] theorem sectorRep_sub (r : ℝ) (η : Configuration) (f g : Configuration → ℝ) (n : ℕ) :
    sectorRep r η (f - g) (n := n) = sectorRep r η f - sectorRep r η g := rfl

theorem IsLocalSmooth.add {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    IsLocalSmooth (f + g) := by
  obtain ⟨M, hM⟩ := hf.2.1
  obtain ⟨N, hN⟩ := hg.2.1
  refine ⟨hf.1.add hg.1, ⟨M + N, fun θ => ?_⟩, fun r hr η n => ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hM θ) (hN θ))
  · exact (hf.2.2 r hr η n).add (hg.2.2 r hr η n)

theorem IsLocalSmooth.neg {f : Configuration → ℝ} (hf : IsLocalSmooth f) : IsLocalSmooth (-f) := by
  obtain ⟨M, hM⟩ := hf.2.1
  exact ⟨hf.1.neg, ⟨M, fun θ => by simpa only [Pi.neg_apply, abs_neg] using hM θ⟩,
    fun r hr η n => (hf.2.2 r hr η n).neg⟩

theorem IsLocalSmooth.sub {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    IsLocalSmooth (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Additivity of the genuine chart derivatives, including their zero extensions. -/
theorem sectorPartial_add {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (i : Fin n) (p : Configuration × Tuple n) :
    sectorPartial r (f + g) i p = sectorPartial r f i p + sectorPartial r g i p := by
  by_cases hp : p.2 ∈ windowTuples r n
  · simp only [sectorPartial, ite_eq_left hp, sectorRep_add,
      fderiv_add (differentiableAt_sectorRep hf hr p.1 hp)
        (differentiableAt_sectorRep hg hr p.1 hp), add_apply]
  · simp [sectorPartial, hp]

theorem sectorPartial_sub {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (i : Fin n) (p : Configuration × Tuple n) :
    sectorPartial r (f - g) i p = sectorPartial r f i p - sectorPartial r g i p := by
  by_cases hp : p.2 ∈ windowTuples r n
  · simp only [sectorPartial, ite_eq_left hp, sectorRep_sub,
      fderiv_sub (differentiableAt_sectorRep hf hr p.1 hp)
        (differentiableAt_sectorRep hg hr p.1 hp), sub_apply]
  · simp [sectorPartial, hp]

@[simp] theorem sectorPartial_neg (r : ℝ) (f : Configuration → ℝ) {n : ℕ}
    (i : Fin n) (p : Configuration × Tuple n) : sectorPartial r (-f) i p = -sectorPartial r f i p := by
  by_cases hp : p.2 ∈ windowTuples r n <;>
    simp [sectorPartial, hp, sectorRep_neg, fderiv_neg]

/-- Parallelogram identity in each finite labelled window, with the source's
factor `1/2` included. -/
theorem windowSquare_parallelogram {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) {r : ℝ} (hr : 0 < r) (θ : Configuration) :
    windowSquare r (f + g) θ + windowSquare r (f - g) θ =
      2 * windowSquare r f θ + 2 * windowSquare r g θ := by
  let x := windowCoordinates r θ
  let D := fun (h : Configuration → ℝ) (i : Fin (θ.count (window r))) =>
    fderiv ℝ (sectorRep r θ h) x (Pi.single i 1)
  have hx := (windowCoordinates_spec r θ).2
  have hdadd (i) : D (f + g) i = D f i + D g i := by
    dsimp only [D]
    rw [sectorRep_add, fderiv_add (differentiableAt_sectorRep hf hr θ hx)
      (differentiableAt_sectorRep hg hr θ hx), add_apply]
  have hdsub (i) : D (f - g) i = D f i - D g i := by
    dsimp only [D]
    rw [sectorRep_sub, fderiv_sub (differentiableAt_sectorRep hf hr θ hx)
      (differentiableAt_sectorRep hg hr θ hx), sub_apply]
  change ENNReal.ofReal (1 / 2 * ∑ i, (D (f + g) i) ^ 2) +
      ENNReal.ofReal (1 / 2 * ∑ i, (D (f - g) i) ^ 2) =
    2 * ENNReal.ofReal (1 / 2 * ∑ i, (D f i) ^ 2) +
      2 * ENNReal.ofReal (1 / 2 * ∑ i, (D g i) ^ 2)
  simp_rw [hdadd, hdsub]
  have hreal : (1 / 2 * ∑ i, (D f i + D g i) ^ 2) +
      (1 / 2 * ∑ i, (D f i - D g i) ^ 2) =
      2 * (1 / 2 * ∑ i, (D f i) ^ 2) + 2 * (1 / 2 * ∑ i, (D g i) ^ 2) := by
    have hs : (∑ i, (D f i + D g i) ^ 2) + (∑ i, (D f i - D g i) ^ 2) =
        2 * ((∑ i, (D f i) ^ 2) + ∑ i, (D g i) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    nlinarith only [hs]
  have he := congrArg ENNReal.ofReal hreal
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at he
  norm_num only [ENNReal.ofReal_ofNat] at he
  exact he

@[simp] theorem windowSquare_neg (r : ℝ) (f : Configuration → ℝ) (θ : Configuration) :
    windowSquare r (-f) θ = windowSquare r f θ := by
  simp only [windowSquare, sectorRep_neg, fderiv_neg, neg_apply, neg_sq]

@[simp] theorem squareField_neg (f : Configuration → ℝ) (θ : Configuration) :
    squareField (-f) θ = squareField f θ := by simp only [squareField, windowSquare_neg]

@[simp] theorem preEnergy_neg (μ : Law) (f : Configuration → ℝ) : preEnergy μ (-f) = preEnergy μ f := by
  simp only [preEnergy, squareField_neg]

/-- Stabilisation in a common window transfers the finite parallelogram
identity to the paper's actual square field. -/
theorem squareField_parallelogram {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) (θ : Configuration) :
    squareField (f + g) θ + squareField (f - g) θ =
      2 * squareField f θ + 2 * squareField g θ := by
  have ha := hf.add hg
  have hs := hf.sub hg
  obtain ⟨rf, _, hlf⟩ := hf.1
  obtain ⟨rg, _, hlg⟩ := hg.1
  obtain ⟨ra, _, hla⟩ := ha.1
  obtain ⟨rs, _, hls⟩ := hs.1
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max rf rg) (max ra rs))
  let R := (N : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hfR : rf < R := by
    have := (le_max_left rf rg).trans (le_max_left (max rf rg) (max ra rs))
    dsimp [R]
    linarith
  have hgR : rg < R := by
    have := (le_max_right rf rg).trans (le_max_left (max rf rg) (max ra rs))
    dsimp [R]
    linarith
  have haR : ra < R := by
    have := (le_max_left ra rs).trans (le_max_right (max rf rg) (max ra rs))
    dsimp [R]
    linarith
  have hsR : rs < R := by
    have := (le_max_right ra rs).trans (le_max_right (max rf rg) (max ra rs))
    dsimp [R]
    linarith
  rw [squareField_eq_windowSquare_of_local ha hR haR hla θ,
    squareField_eq_windowSquare_of_local hs hR hsR hls θ,
    squareField_eq_windowSquare_of_local hf hR hfR hlf θ,
    squareField_eq_windowSquare_of_local hg hR hgR hlg θ]
  exact windowSquare_parallelogram hf hg hR θ

/-- Parallelogram law for the actual pre-energy, without any external closed
form input and allowing infinite values. -/
theorem preEnergy_parallelogram (μ : Law) {f g : Configuration → ℝ}
    (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    preEnergy μ (f + g) + preEnergy μ (f - g) =
      2 * preEnergy μ f + 2 * preEnergy μ g := by
  have hmf := measurable_squareField hf
  have hmg := measurable_squareField hg
  have hma := measurable_squareField (hf.add hg)
  change (∫⁻ θ, squareField (f + g) θ ∂(μ : Measure Configuration)) +
    (∫⁻ θ, squareField (f - g) θ ∂(μ : Measure Configuration)) = _
  rw [← lintegral_add_left hma]
  calc
    _ = ∫⁻ θ, 2 * squareField f θ + 2 * squareField g θ ∂(μ : Measure Configuration) :=
      lintegral_congr (squareField_parallelogram hf hg)
    _ = _ := by
      rw [lintegral_add_left (show Measurable (fun θ => (2 : ℝ≥0∞) * squareField f θ) from measurable_const.mul hmf),
        lintegral_const_mul _ hmf, lintegral_const_mul _ hmg]
      rfl

/-- The finite-energy bound needed to close the core under addition. -/
theorem preEnergy_add_le (μ : Law) {f g : Configuration → ℝ}
    (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    preEnergy μ (f + g) ≤ 2 * preEnergy μ f + 2 * preEnergy μ g := by
  calc
    _ ≤ preEnergy μ (f + g) + preEnergy μ (f - g) := le_self_add
    _ = _ := preEnergy_parallelogram μ hf hg

/-- The finite-energy bound needed to close the core under subtraction. -/
theorem preEnergy_sub_le (μ : Law) {f g : Configuration → ℝ}
    (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    preEnergy μ (f - g) ≤ 2 * preEnergy μ f + 2 * preEnergy μ g := by
  calc
    _ ≤ preEnergy μ (f + g) + preEnergy μ (f - g) := le_add_self
    _ = _ := preEnergy_parallelogram μ hf hg

theorem IsCore.add {μ : Law} {f g : Configuration → ℝ} (hf : IsCore μ f) (hg : IsCore μ g) :
    IsCore μ (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  exact (preEnergy_add_le μ hf.1 hg.1).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hf.2.2, ENNReal.mul_lt_top (by norm_num) hg.2.2⟩)

theorem IsCore.sub {μ : Law} {f g : Configuration → ℝ} (hf : IsCore μ f) (hg : IsCore μ g) :
    IsCore μ (f - g) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  exact (preEnergy_sub_le μ hf.1 hg.1).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hf.2.2, ENNReal.mul_lt_top (by norm_num) hg.2.2⟩)

theorem IsCore.neg {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f) : IsCore μ (-f) :=
  ⟨hf.1.neg, hf.2.1.neg, by simpa only [preEnergy_neg] using hf.2.2⟩

theorem isLocalSmooth_zero : IsLocalSmooth (0 : Configuration → ℝ) := by
  refine ⟨⟨1, by norm_num, measurable_const⟩, ⟨0, fun _ => by simp⟩, ?_⟩
  intro r hr η n
  exact contDiffOn_const

@[simp] theorem windowSquare_zero (r : ℝ) (θ : Configuration) :
    windowSquare r (0 : Configuration → ℝ) θ = 0 := by
  simp [windowSquare, sectorRep_zero]

@[simp] theorem squareField_zero (θ : Configuration) : squareField (0 : Configuration → ℝ) θ = 0 := by
  simp [squareField]

@[simp] theorem preEnergy_zero (μ : Law) : preEnergy μ (0 : Configuration → ℝ) = 0 := by
  simp [preEnergy]

theorem isCore_zero (μ : Law) : IsCore μ (0 : Configuration → ℝ) :=
  ⟨isLocalSmooth_zero, MemLp.zero, by simp⟩

/-- Constant scalar multiplication preserves the locality window. -/
theorem IsLocal.smul {f : Configuration → ℝ} (hf : IsLocal f) (c : ℝ) : IsLocal (c • f) := by
  obtain ⟨r, hr, hfr⟩ := hf
  exact ⟨r, hr, hfr.const_smul c⟩

theorem IsLocalSmooth.smul {f : Configuration → ℝ} (hf : IsLocalSmooth f) (c : ℝ) :
    IsLocalSmooth (c • f) := by
  obtain ⟨M, hM⟩ := hf.2.1
  refine ⟨hf.1.smul c, ⟨|c| * M, fun θ => ?_⟩, fun r hr η n => ?_⟩
  · change |c * f θ| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM θ) (abs_nonneg c)
  · exact ContDiffOn.const_smul c (hf.2.2 r hr η n)

@[simp] theorem sectorRep_smul (r : ℝ) (η : Configuration) (c : ℝ)
    (f : Configuration → ℝ) (n : ℕ) : sectorRep r η (c • f) (n := n) = c • sectorRep r η f := rfl

theorem sectorPartial_smul {f : Configuration → ℝ} (hf : IsLocalSmooth f) (c : ℝ)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (i : Fin n) (p : Configuration × Tuple n) :
    sectorPartial r (c • f) i p = c * sectorPartial r f i p := by
  by_cases hp : p.2 ∈ windowTuples r n
  · simp only [sectorPartial, ite_eq_left hp, sectorRep_smul,
      fderiv_const_smul (differentiableAt_sectorRep hf hr p.1 hp) c,
      smul_apply, smul_eq_mul]
  · simp [sectorPartial, hp]

/-- Exact quadratic homogeneity of the finite-window energy. -/
theorem windowSquare_smul {f : Configuration → ℝ} (hf : IsLocalSmooth f) (c : ℝ)
    {r : ℝ} (hr : 0 < r) (θ : Configuration) :
    windowSquare r (c • f) θ = ENNReal.ofReal (c ^ 2) * windowSquare r f θ := by
  have hx := (windowCoordinates_spec r θ).2
  have hd (i : Fin (θ.count (window r))) :
      fderiv ℝ (sectorRep r θ (c • f)) (windowCoordinates r θ) (Pi.single i 1) =
        c * fderiv ℝ (sectorRep r θ f) (windowCoordinates r θ) (Pi.single i 1) := by
    rw [sectorRep_smul, fderiv_const_smul (differentiableAt_sectorRep hf hr θ hx) c,
      smul_apply, smul_eq_mul]
  simp only [windowSquare]
  simp_rw [hd, mul_pow]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  ring

/-- Exact quadratic homogeneity of the intrinsic square field. -/
theorem squareField_smul {f : Configuration → ℝ} (hf : IsLocalSmooth f) (c : ℝ)
    (θ : Configuration) : squareField (c • f) θ = ENNReal.ofReal (c ^ 2) * squareField f θ := by
  unfold squareField
  have heq (m : ℕ) := windowSquare_smul hf c (r := (m : ℝ) + 1) (by positivity) θ
  simp_rw [heq]
  exact (ENNReal.mul_iSup _ _).symm

/-- Exact quadratic homogeneity of the actual pre-energy. -/
theorem preEnergy_smul (μ : Law) {f : Configuration → ℝ} (hf : IsLocalSmooth f) (c : ℝ) :
    preEnergy μ (c • f) = ENNReal.ofReal (c ^ 2) * preEnergy μ f := by
  simp only [preEnergy, squareField_smul hf c]
  exact lintegral_const_mul _ (measurable_squareField hf)

theorem IsCore.smul {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f) (c : ℝ) :
    IsCore μ (c • f) := by
  refine ⟨hf.1.smul c, hf.2.1.const_smul c, ?_⟩
  rw [preEnergy_smul μ hf.1 c]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2

end
end CollisionNoncollision

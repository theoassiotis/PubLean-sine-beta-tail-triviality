module

public import CollisionNoncollision.WindowChart
public import CollisionNoncollision.FactorialChart
public import CollisionNoncollision.Disintegration
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! The square field (1.3) is intrinsic to the points and their
multiplicities. Reindexing the chart permutes the coordinate derivatives. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Finset
open scoped Classical ContDiff ENNReal Topology

noncomputable section

/-- Reindexing the tuple along a bijection is a continuous linear equivalence. -/
private def tupleReindex {m n : ℕ} (e : Fin m ≃ Fin n) : Tuple n ≃L[ℝ] Tuple m :=
  (ContinuousLinearEquiv.piCongrLeft (R := ℝ) (fun _ : Fin n => ℝ) e).symm

private theorem tupleReindex_apply {m n : ℕ} (e : Fin m ≃ Fin n) (u : Tuple n) :
    tupleReindex e u = u ∘ e := by
  funext j
  exact Equiv.piCongrLeft_symm_apply (P := fun _ : Fin n => ℝ) (e := e) u j

private theorem tupleReindex_single {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin m) :
    tupleReindex e (Pi.single (M := fun _ : Fin n => ℝ) (e i) 1) =
      Pi.single (M := fun _ : Fin m => ℝ) i 1 := by
  rw [tupleReindex_apply]
  funext j
  simp only [Function.comp_apply]
  by_cases h : j = i
  · subst j
    simp
  · have he : e j ≠ e i := fun hj => h (e.injective hj)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne he]

theorem differentiableAt_sectorRep {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) {r : ℝ} (hr : 0 < r) (η : Configuration)
    {n : ℕ} {x : Tuple n} (hx : x ∈ windowTuples r n) :
    DifferentiableAt ℝ (sectorRep r η f (n := n)) x :=
  ((hf.2.2 r hr η n).differentiableOn (by simp)).differentiableAt
    ((isOpen_windowTuples r n).mem_nhds hx)

set_option backward.isDefEq.respectTransparency false in
/-- The sum of squared coordinate derivatives is unchanged by a bijection
of the enumerated labels. -/
theorem sum_sectorRep_fderiv_sq_eq_ofTuple_eq {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) {r : ℝ} (hr : 0 < r) (η : Configuration)
    {n m : ℕ} {u : Tuple n} {v : Tuple m} (hv : v ∈ windowTuples r m)
    (h : SineBetaDLR.Configuration.ofTuple u = SineBetaDLR.Configuration.ofTuple v) :
    (∑ i, (fderiv ℝ (sectorRep r η f (n := n)) u (Pi.single i 1)) ^ 2) =
      ∑ j, (fderiv ℝ (sectorRep r η f (n := m)) v (Pi.single j 1)) ^ 2 := by
  obtain ⟨e, he⟩ := exists_equiv_of_ofTuple_eq u v h
  have hpt : tupleReindex e u = v := (tupleReindex_apply e u).trans he.symm
  have hcomp : (sectorRep r η f (n := m)) ∘ tupleReindex e =
      sectorRep r η f (n := n) := by
    funext x
    simp only [Function.comp_apply, tupleReindex_apply, sectorRep, ofTuple_comp_equiv]
  have hdiff : DifferentiableAt ℝ (sectorRep r η f (n := m)) (tupleReindex e u) := by
    rw [hpt]
    exact differentiableAt_sectorRep hf hr η hv
  have hderiv (j : Fin m) :
      fderiv ℝ (sectorRep r η f (n := n)) u (Pi.single (e j) 1) =
        fderiv ℝ (sectorRep r η f (n := m)) v (Pi.single j 1) := by
    rw [← hcomp, fderiv_comp u hdiff (tupleReindex e).differentiableAt,
      ContinuousLinearMap.comp_apply, (tupleReindex e).hasFDerivAt.fderiv]
    change fderiv ℝ (sectorRep r η f (n := m)) (tupleReindex e u)
      (tupleReindex e (Pi.single (e j) 1)) = _
    rw [hpt, tupleReindex_single]
  rw [← Equiv.sum_comp e (fun i => (fderiv ℝ (sectorRep r η f (n := n)) u (Pi.single i 1)) ^ 2)]
  exact sum_congr rfl fun j _ => congrArg (fun a : ℝ => a ^ 2) (hderiv j)

/-- The definition of the window square field agrees with any chart for the
same configuration, including charts whose index cardinality is stated
independently. -/
theorem windowSquare_eq_of_chart {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {r : ℝ} (hr : 0 < r) (θ : Configuration) {n : ℕ} {x : Tuple n}
    (hx : x ∈ windowTuples r n) (hchart : SineBetaDLR.Configuration.ofTuple x = interior r θ) :
    windowSquare r f θ =
      ENNReal.ofReal (1 / 2 * ∑ i, (fderiv ℝ (sectorRep r θ f (n := n)) x (Pi.single i 1)) ^ 2) := by
  change ENNReal.ofReal (1 / 2 * ∑ i,
    (fderiv ℝ (sectorRep r θ f) (windowCoordinates r θ) (Pi.single i 1)) ^ 2) = _
  rw [sum_sectorRep_fderiv_sq_eq_ofTuple_eq hf hr θ hx
    ((windowCoordinates_spec r θ).1.trans hchart.symm)]

private theorem exterior_exterior {r R : ℝ} (hrR : r ≤ R) (θ : Configuration) :
    exterior R (exterior r θ) = exterior R θ := by
  apply SineBetaDLR.Configuration.ext_measure
  change (θ.measure.restrict (window r)ᶜ).restrict (window R)ᶜ = _
  rw [Measure.restrict_restrict (measurableSet_window R).compl,
    inter_eq_left.mpr (compl_subset_compl.mpr (window_subset_of_le hrR))]
  rfl

private theorem sectorRep_append_frozen {f : Configuration → ℝ} {r R : ℝ} (hrR : r ≤ R)
    (θ : Configuration) {m n : ℕ} (y : Tuple m)
    (hy : SineBetaDLR.Configuration.ofTuple y = interior R (exterior r θ)) :
    (fun x : Tuple n => sectorRep R θ f (Fin.append y x)) = sectorRep r θ f := by
  have hsplit := exterior_add_interior R (exterior r θ)
  rw [exterior_exterior hrR] at hsplit
  funext x
  unfold sectorRep
  rw [ofTuple_append, hy]
  apply congrArg f
  calc
    _ = ((exterior R θ).add (interior R (exterior r θ))).add
          (SineBetaDLR.Configuration.ofTuple x) := by
      apply SineBetaDLR.Configuration.ext_measure
      exact (add_assoc _ _ _).symm
    _ = _ := by rw [hsplit]

private theorem append_mem_windowTuples {r R : ℝ} (hrR : r ≤ R) {m n : ℕ}
    {y : Tuple m} {x : Tuple n} (hy : y ∈ windowTuples R m) (hx : x ∈ windowTuples r n) :
    Fin.append y x ∈ windowTuples R (m + n) := by
  intro i _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hy j trivial
  · rw [Fin.append_right]
    exact window_subset_of_le hrR (hx j trivial)

/-- Enlarging a window adds exactly the squared derivatives of the newly
included labels. The original derivatives are evaluated with those labels fixed. -/
theorem windowSquare_eq_add_annulus {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (θ : Configuration) {m : ℕ}
    (y : Tuple m) (hy : SineBetaDLR.Configuration.ofTuple y = interior R (exterior r θ))
    (hyR : y ∈ windowTuples R m) :
    windowSquare R f θ = windowSquare r f θ + ENNReal.ofReal (1 / 2 * ∑ i : Fin m,
      (fderiv ℝ (sectorRep R θ f) (Fin.append y (windowCoordinates r θ))
        (Pi.single (Fin.castAdd (θ.count (window r)) i) 1)) ^ 2) := by
  let x := windowCoordinates r θ
  let z := Fin.append y x
  have hx := windowCoordinates_spec r θ
  have hz : z ∈ windowTuples R (m + θ.count (window r)) := append_mem_windowTuples hrR hyR hx.2
  have hzchart : SineBetaDLR.Configuration.ofTuple z = interior R θ := by
    dsimp only [z]
    rw [ofTuple_append, hy, ← interior_add_ofTuple hrR hx.2, hx.1, exterior_add_interior]
  have hG := differentiableAt_sectorRep hf (hr.trans_le hrR) θ hz
  have hcomp := sectorRep_append_frozen (f := f) hrR θ (n := θ.count (window r)) y hy
  rw [windowSquare_eq_of_chart hf (hr.trans_le hrR) θ hz hzchart, Fin.sum_univ_add]
  have hright (i : Fin (θ.count (window r))) :
      fderiv ℝ (sectorRep R θ f) z (Pi.single (Fin.natAdd m i) 1) =
        fderiv ℝ (sectorRep r θ f) x (Pi.single i 1) := by
    rw [← hcomp]
    exact (fderiv_append_right_single y x hG i).symm
  simp_rw [hright]
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  rfl

theorem windowSquare_mono {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (θ : Configuration) :
    windowSquare r f θ ≤ windowSquare R f θ := by
  obtain ⟨hy, hyR⟩ := windowCoordinates_spec R (exterior r θ)
  rw [windowSquare_eq_add_annulus hf hr hrR θ _ hy hyR]
  exact le_self_add

theorem measurable_of_isLocal {f : Configuration → ℝ} (hf : IsLocal f) : Measurable f := by
  obtain ⟨r, _, hf⟩ := hf
  exact Measurable.of_comap_le (hf.comap_le.trans
    (SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r)).comap_le)

/-- A function measurable from the window restriction has the same value on
any two configurations with identical interiors. -/
theorem eq_of_interior_eq {f : Configuration → ℝ} {r : ℝ}
    (hf : @Measurable Configuration ℝ (MeasurableSpace.comap (interior r) inferInstance)
      inferInstance f) {θ η : Configuration} (he : interior r θ = interior r η) : f θ = f η := by
  obtain ⟨U, _, hU⟩ := MeasurableSpace.measurableSet_comap.mp
    (hf (measurableSet_singleton (f η)))
  have hη : interior r η ∈ U := by
    change η ∈ interior r ⁻¹' U
    rw [hU]
    simp
  have hθ : θ ∈ interior r ⁻¹' U := show interior r θ ∈ U from he.symm ▸ hη
  rw [hU] at hθ
  exact hθ

private theorem restrict_ofTuple_measure_eq_zero {r : ℝ} {n : ℕ} {y : Tuple n}
    (hy : ∀ i, y i ∉ window r) : (SineBetaDLR.Configuration.ofTuple y).measure.restrict (window r) = 0 := by
  apply Measure.ext
  intro U hU
  rw [Measure.restrict_apply hU]
  change (∑ i, Measure.dirac (y i)) (U ∩ window r) = 0
  rw [Measure.finsetSum_apply]
  apply sum_eq_zero
  intro i _
  have hi : y i ∉ U ∩ window r := fun hs => hy i hs.2
  simp [Measure.dirac_apply', hU.inter (measurableSet_window r), hi]

private theorem outside_of_annulus_chart {r R : ℝ} {θ : Configuration} {m : ℕ} {y : Tuple m}
    (hy : SineBetaDLR.Configuration.ofTuple y = interior R (exterior r θ)) (i : Fin m) :
    y i ∉ window r := by
  intro hi
  have he : (exterior r θ).measure (window r) = 0 := by
    change (θ.measure.restrict (window r)ᶜ) (window r) = 0
    rw [Measure.restrict_apply (measurableSet_window r)]
    simp
  have hle : (SineBetaDLR.Configuration.ofTuple y).measure (window r) ≤ 0 := by
    rw [hy]
    change ((exterior r θ).measure.restrict (window R)) (window r) ≤ 0
    exact (Measure.le_iff'.mp Measure.restrict_le_self _).trans_eq he
  change (∑ j, Measure.dirac (y j)) (window r) ≤ 0 at hle
  rw [Measure.finsetSum_apply] at hle
  have hpos := (single_le_sum (f := fun j => (Measure.dirac (y j)) (window r))
    (fun _ _ => bot_le) (mem_univ i)).trans hle
  simp [Measure.dirac_apply', measurableSet_window r, hi] at hpos

private theorem sectorRep_append_eq_of_outside {f : Configuration → ℝ} {r₀ R : ℝ}
    (hf : @Measurable Configuration ℝ (MeasurableSpace.comap (interior r₀) inferInstance)
      inferInstance f) (θ : Configuration) {m n : ℕ} (x : Tuple n) {y₁ y₂ : Tuple m}
    (hy₁ : ∀ i, y₁ i ∉ window r₀) (hy₂ : ∀ i, y₂ i ∉ window r₀) :
    sectorRep R θ f (Fin.append y₁ x) = sectorRep R θ f (Fin.append y₂ x) := by
  unfold sectorRep
  rw [ofTuple_append, ofTuple_append]
  apply eq_of_interior_eq hf
  apply SineBetaDLR.Configuration.ext_measure
  change ((exterior R θ).measure + ((SineBetaDLR.Configuration.ofTuple y₁).measure +
    (SineBetaDLR.Configuration.ofTuple x).measure)).restrict (window r₀) =
    ((exterior R θ).measure + ((SineBetaDLR.Configuration.ofTuple y₂).measure +
      (SineBetaDLR.Configuration.ofTuple x).measure)).restrict (window r₀)
  simp only [Measure.restrict_add, restrict_ofTuple_measure_eq_zero hy₁,
    restrict_ofTuple_measure_eq_zero hy₂]

set_option backward.isDefEq.respectTransparency false in
/-- For a window strictly containing the locality window, further enlargement
adds only zero coordinate derivatives. -/
theorem windowSquare_eq_of_local {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {r₀ r R : ℝ} (hr : 0 < r) (h₀r : r₀ < r) (hrR : r ≤ R)
    (hloc : @Measurable Configuration ℝ (MeasurableSpace.comap (interior r₀) inferInstance)
      inferInstance f) (θ : Configuration) : windowSquare R f θ = windowSquare r f θ := by
  let y := windowCoordinates R (exterior r θ)
  let x := windowCoordinates r θ
  let m := (exterior r θ).count (window R)
  let z := Fin.append y x
  let G := sectorRep R θ f (n := m + θ.count (window r))
  have hy := windowCoordinates_spec R (exterior r θ)
  have hx := windowCoordinates_spec r θ
  have hG : DifferentiableAt ℝ G z := differentiableAt_sectorRep hf (hr.trans_le hrR) θ
    (append_mem_windowTuples hrR hy.2 hx.2)
  have hdist (i : Fin m) : r₀ < |y i| := by
    apply h₀r.trans_le
    apply le_of_not_gt
    exact fun hi => outside_of_annulus_chart hy.1 i (abs_lt.mp hi)
  have hy₀ (i : Fin m) : y i ∉ window r₀ := fun hi =>
    (not_lt_of_ge (hdist i).le) (abs_lt.mpr hi)
  have hzero (i : Fin m) : fderiv ℝ G z (Pi.single (Fin.castAdd _ i) 1) = 0 := by
    let j := Fin.castAdd (θ.count (window r)) i
    have hzy : z j = y i := Fin.append_left _ _ _
    have hG' : DifferentiableAt ℝ G (Function.update z j (z j)) := by simpa using hG
    have hd := hG'.hasFDerivAt.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
    simp only [Function.update_eq_self] at hd
    have hne : ∀ᶠ t in 𝓝 (z j), t ∉ window r₀ := by
      rw [hzy]
      have ht : ∀ᶠ t in 𝓝 (y i), r₀ < |t| :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds (hdist i)
      exact ht.mono fun t ht' hs => (not_lt_of_ge ht'.le) (abs_lt.mpr hs)
    have heq : G ∘ Function.update z j =ᶠ[𝓝 (z j)] fun _ => G z := by
      filter_upwards [hne] with t ht
      change G (Function.update z j t) = G z
      rw [← update_append_left y x i t]
      apply sectorRep_append_eq_of_outside hloc θ x _ hy₀
      intro k
      by_cases hk : k = i
      · subst k
        simpa using ht
      · simpa [Function.update_of_ne hk] using hy₀ k
    exact hd.unique ((hasDerivAt_const (z j) (G z)).congr_of_eventuallyEq heq)
  rw [windowSquare_eq_add_annulus hf hr hrR θ y hy.1 hy.2]
  change windowSquare r f θ + ENNReal.ofReal (1 / 2 * ∑ i : Fin m,
    (fderiv ℝ G z (Pi.single (Fin.castAdd (θ.count (window r)) i) 1)) ^ 2) = _
  simp [hzero]

/-- The supremum defining the square field is the paper's common window
value beyond the locality window. -/
theorem squareField_eq_windowSquare_of_local {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {r₀ r : ℝ} (hr : 0 < r) (h₀r : r₀ < r)
    (hloc : @Measurable Configuration ℝ (MeasurableSpace.comap (interior r₀) inferInstance)
      inferInstance f) (θ : Configuration) : squareField f θ = windowSquare r f θ := by
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases hnr : (n : ℝ) + 1 ≤ r
    · exact windowSquare_mono hf (by positivity) hnr θ
    · exact (windowSquare_eq_of_local hf hr h₀r (le_of_not_ge hnr) hloc θ).le
  · obtain ⟨n, hn⟩ := exists_nat_gt r
    exact (windowSquare_mono hf hr (by linarith) θ).trans
      (le_iSup (fun k : ℕ => windowSquare ((k : ℝ) + 1) f θ) n)

end

end CollisionNoncollision

end

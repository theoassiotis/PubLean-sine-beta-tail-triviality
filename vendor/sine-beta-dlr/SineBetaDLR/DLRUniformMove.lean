module

public import SineBetaDLR.DLRUniformMovePotential
public import SineBetaDLR.FiniteBoundaryBackground
public import SineBetaDLR.ExteriorUniform

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The exact finite exterior row of Definition 2.1 with a constant
subtracted. The subtracted row cancels on a fixed particle-count fibre. -/
def dlrAnchoredCutoffRow (Λ : Window) (γ : Configuration) (p : ℕ) (x : ℝ) : ℝ :=
  ∫ y in cutoff p \ Λ.carrier, dlrAnchoredExteriorRow x y ∂γ.measure

def dlrNearCenteredRow (Λ : Window) (A : ℝ) (γ : Configuration) (x : ℝ) : ℝ :=
  (∫ y in Icc (-A) A \ Λ.carrier, dlrAnchoredExteriorRow x y ∂γ.measure) -
    ∫ y in Icc (-A) A, dlrAnchoredExteriorRow x y

/-- The limiting anchored exterior row after the symmetric cutoff. -/
def dlrAnchoredCutoffRowLimit (Λ : Window) (A : ℝ) (γ : Configuration) (x : ℝ) : ℝ :=
  dlrNearCenteredRow Λ A γ x + dlrFarCenteredRowLimit .left A γ x +
    dlrFarCenteredRowLimit .right A γ x

private theorem cutoff_diff_split {Λ : Window} {A R : ℝ} (hA : 0 < A) (hAR : A ≤ R)
    (hΛ : Λ.carrier ⊆ Ioo (-A) A) :
    Icc (-R) R \ Λ.carrier = (Icc (-A) A \ Λ.carrier) ∪
      (dlrFarSide .left A (R-A) ∪ dlrFarSide .right A (R-A)) := by
  rw [dlrFarSide, dlrFarSide]
  rw [show -A - (R-A) = -R by ring, add_sub_cancel]
  ext y
  constructor
  · rintro ⟨hy, hyΛ⟩
    by_cases hleft : y ≤ -A
    · exact Or.inr (Or.inl ⟨hy.1, hleft⟩)
    by_cases hright : A ≤ y
    · exact Or.inr (Or.inr ⟨hright, hy.2⟩)
    exact Or.inl ⟨⟨(le_of_not_ge hleft), le_of_not_ge hright⟩, hyΛ⟩
  · have hL : Icc (-R) (-A) ⊆ Icc (-R) R \ Λ.carrier := by
      intro y hy
      refine ⟨⟨hy.1, by linarith [hy.2]⟩, fun h => ?_⟩
      exact ((hΛ h).1.not_ge) hy.2
    have hR : Icc A R ⊆ Icc (-R) R \ Λ.carrier := by
      intro y hy
      refine ⟨⟨by linarith [hy.1], hy.2⟩, fun h => ?_⟩
      exact ((hΛ h).2.not_ge) hy.1
    rintro (⟨hy, hyΛ⟩ | (hy | hy))
    · exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hyΛ⟩
    · exact hL hy
    · exact hR hy

private theorem cutoff_row_split {μ : Measure ℝ} {f : ℝ → ℝ}
    {A R : ℝ} (hA : 0 < A) {B : Set ℝ}
    (hB : B ⊆ Icc (-A) A)
    (hNegAtom : μ {-A} = 0) (hPosAtom : μ {A} = 0)
    (hN : IntegrableOn f B μ)
    (hL : IntegrableOn f (dlrFarSide .left A (R-A)) μ)
    (hR : IntegrableOn f (dlrFarSide .right A (R-A)) μ) :
    (∫ y in B ∪ (dlrFarSide .left A (R-A) ∪ dlrFarSide .right A (R-A)), f y ∂μ) =
      (∫ y in B, f y ∂μ) + (∫ y in dlrFarSide .left A (R-A), f y ∂μ) +
        ∫ y in dlrFarSide .right A (R-A), f y ∂μ := by
  let L := dlrFarSide .left A (R-A)
  let U := dlrFarSide .right A (R-A)
  have hSides : Disjoint L U := Set.disjoint_left.mpr (fun y hy hy' => by
    exact (not_le_of_gt (show -A < A by linarith)).elim (hy'.1.trans hy.2))
  have hNull : AEDisjoint μ B (L ∪ U) := by
    change μ (B ∩ (L ∪ U)) = 0
    have hInt : B ∩ (L ∪ U) ⊆ {(-A : ℝ)} ∪ {A} := by
      rintro y ⟨hy, hy'⟩
      have hyB := hB hy
      rcases hy' with hy' | hy'
      · left
        exact le_antisymm hy'.2 hyB.1
      · right
        exact le_antisymm hyB.2 hy'.1
    refine le_antisymm ((measure_mono hInt).trans ?_) bot_le
    exact (measure_union_le _ _).trans_eq (by rw [hNegAtom, hPosAtom, add_zero])
  have hLU : MeasurableSet (L ∪ U) :=
    (measurableSet_dlrFarSide .left A (R-A)).union (measurableSet_dlrFarSide .right A (R-A))
  rw [setIntegral_union₀ hNull hLU.nullMeasurableSet hN (hL.union hR),
    setIntegral_union hSides (measurableSet_dlrFarSide .right A (R-A)) hL hR, add_assoc]

theorem dlrAnchoredCutoffRow_eq_split {Λ : Window} {γ : Configuration} {p : ℕ} {A : ℝ}
    (hA : 0 < A) (hΛ : Λ.carrier ⊆ Ioo (-A) A) (hR : A ≤ (p : ℝ)/2)
    (hNegAtom : γ.measure {-A} = 0) (hPosAtom : γ.measure {A} = 0) (x : ℝ) :
    let T := (p : ℝ)/2 - A
    dlrAnchoredCutoffRow Λ γ p x =
      dlrNearCenteredRow Λ A γ x + dlrFarCenteredRow .left A γ T x +
        dlrFarCenteredRow .right A γ T x +
      (cutoffBackground ((p : ℝ)/2) x - cutoffBackground ((p : ℝ)/2) 0) := by
  let R := (p : ℝ)/2
  let f := dlrAnchoredExteriorRow x
  have hAR : A ≤ R := hR
  have hγ := cutoff_row_split (μ := γ.measure) (f := f) (R := R) (B := Icc (-A) A \ Λ.carrier)
    hA sdiff_subset hNegAtom hPosAtom
    (γ.integrable_restrict_bounded (measurableSet_Icc.diff Λ.measurable)
      ((Metric.isBounded_Icc _ _).subset sdiff_subset) f)
    (γ.integrable_restrict_bounded (measurableSet_dlrFarSide .left A (R-A))
      (isBounded_dlrFarSide .left A (R-A)) f)
    (γ.integrable_restrict_bounded (measurableSet_dlrFarSide .right A (R-A))
      (isBounded_dlrFarSide .right A (R-A)) f)
  have hVI (a b : ℝ) : IntegrableOn f (Icc a b) := by
    dsimp [f, dlrAnchoredExteriorRow]
    exact (integrableOn_logKernel_sub_Icc x a b).sub (by simpa only [zero_sub] using
      (integrableOn_logKernel_sub_Icc 0 a b))
  have hBgSplit := cutoff_row_split (μ := (volume : Measure ℝ)) (f := f) (R := R)
    (B := Icc (-A) A) hA Subset.rfl (measure_singleton (-A)) (measure_singleton A)
    (hVI _ _) (hVI _ _) (hVI _ _)
  have hBgS : Icc (-R) R = Icc (-A) A ∪
      (dlrFarSide .left A (R-A) ∪ dlrFarSide .right A (R-A)) := by
    rw [dlrFarSide, dlrFarSide]
    rw [show -A - (R-A) = -R by ring, add_sub_cancel]
    ext y
    simp only [mem_union, mem_Icc]
    constructor
    · intro hy
      by_cases hm : y < -A
      · exact Or.inr (Or.inl ⟨hy.1, hm.le⟩)
      by_cases hm' : A < y
      · exact Or.inr (Or.inr ⟨hm'.le, hy.2⟩)
      exact Or.inl ⟨le_of_not_gt hm, le_of_not_gt hm'⟩
    · rintro (hy | (hy | hy)) <;> constructor <;> linarith [hAR, hy.1, hy.2]
  have hBg :
      cutoffBackground R x - cutoffBackground R 0 =
        (∫ y in Icc (-R) R, f y) := by
    unfold cutoffBackground
    dsimp [f, dlrAnchoredExteriorRow]
    simp only [zero_sub]
    have hI : IntegrableOn (fun y => logKernel (-y)) (Icc (-R) R) := by
      simpa only [zero_sub] using (integrableOn_logKernel_sub_Icc 0 (-R) R)
    exact (integral_sub (integrableOn_logKernel_sub_Icc x (-R) R) hI).symm
  dsimp only [dlrAnchoredCutoffRow, cutoff, dlrNearCenteredRow, dlrFarCenteredRow]
  rw [show -(p : ℝ)/2 = -R from by dsimp [R]; ring]
  change (∫ y in Icc (-R) R \ Λ.carrier, f y ∂γ.measure) =
    ((∫ y in Icc (-A) A \ Λ.carrier, f y ∂γ.measure) - ∫ y in Icc (-A) A, f y) +
      ((∫ y in dlrFarSide .left A (R-A), f y ∂γ.measure) - ∫ y in dlrFarSide .left A (R-A), f y) +
      ((∫ y in dlrFarSide .right A (R-A), f y ∂γ.measure) - ∫ y in dlrFarSide .right A (R-A), f y) +
      (cutoffBackground R x - cutoffBackground R 0)
  rw [cutoff_diff_split hA hR hΛ, hγ, hBg, hBgS, hBgSplit]
  ring

theorem cutoffBackground_centered_bound_symmetric {B R x : ℝ}
    (hB : 0 < B) (hR : 2*B ≤ R) (hx : x ∈ Icc (-B) B) :
    |cutoffBackground R x - cutoffBackground R 0| ≤ (4*B/R)*B := by
  have hp : 0 < R := by linarith
  have habs : |x| ∈ Icc (0 : ℝ) B := ⟨abs_nonneg _, abs_le.mpr hx⟩
  have hsymm : cutoffBackground R |x| = cutoffBackground R x := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, cutoffBackground_eq hp, cutoffBackground_eq hp]
      rw [show R + -x = R-x by ring, show R - -x = R+x by ring]
      ring
  rw [← hsymm]
  exact cutoffBackground_centered_bound hB hR habs

/-- Uniform convergence of the anchored exterior on a bounded Borel window.
The auxiliary radius is chosen strictly outside the window and both side
discrepancies are controlled at that radius. -/
theorem tendstoUniformlyOn_dlrAnchoredCutoffRow
    (Λ : Window) (γ : Configuration) {A B : ℝ} (hB : 0 < B) (hA : B+1 ≤ A)
    (hΛ : Λ.carrier ⊆ Icc (-B) B)
    (hNegAtom : γ.measure {-A} = 0) (hPosAtom : γ.measure {A} = 0)
    (hI : ∀ side, IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)|/(1+t)^2) (Ioi 0)) :
    TendstoUniformlyOn (dlrAnchoredCutoffRow Λ γ)
      (dlrAnchoredCutoffRowLimit Λ A γ) atTop Λ.carrier := by
  have hA₀ : 0 < A := by linarith
  have hΛ' : Λ.carrier ⊆ Ioo (-A) A := fun x hx =>
    ⟨by linarith [(hΛ hx).1], by linarith [(hΛ hx).2]⟩
  have hSides (side : BoundarySide) := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_dlrFarCenteredRow side γ hB.le hA (hI side)
      (tendsto_relative_discrepancy_of_integrable (monotone_dlrFarSideCount side A γ) (hI side)))
  have hR : Tendsto (fun p : ℕ => (p : ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hT : Tendsto (fun p : ℕ => (p : ℝ)/2-A) atTop atTop :=
    tendsto_atTop_add_const_right _ (-A) hR
  have hBg : Tendsto (fun p : ℕ => (4*B)/((p : ℝ)/2)*B) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hR.const_div_atTop (4*B)).mul_const B
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε₃ : 0 < ε/3 := by positivity
  filter_upwards [hR.eventually (eventually_ge_atTop (max A (2*B))),
    hT.eventually (hSides .left (ε/3) hε₃), hT.eventually (hSides .right (ε/3) hε₃),
    hBg.eventually (gt_mem_nhds hε₃)] with p hp hLeft hRight hBack x hx
  have hxB := hΛ hx
  have hL := hLeft x hxB
  have hU := hRight x hxB
  have hBgErr := cutoffBackground_centered_bound_symmetric hB
    ((le_max_right A (2*B)).trans hp) hxB
  rw [dist_comm, Real.dist_eq] at hL hU ⊢
  rw [dlrAnchoredCutoffRow_eq_split hA₀ hΛ' ((le_max_left A (2*B)).trans hp) hNegAtom hPosAtom,
    dlrAnchoredCutoffRowLimit]
  calc
    _ = |(dlrFarCenteredRow .left A γ ((p : ℝ)/2-A) x - dlrFarCenteredRowLimit .left A γ x) +
      (dlrFarCenteredRow .right A γ ((p : ℝ)/2-A) x - dlrFarCenteredRowLimit .right A γ x) +
      (cutoffBackground ((p : ℝ)/2) x - cutoffBackground ((p : ℝ)/2) 0)| := by
        congr 1; ring
    _ ≤ |dlrFarCenteredRow .left A γ ((p : ℝ)/2-A) x - dlrFarCenteredRowLimit .left A γ x| +
      |dlrFarCenteredRow .right A γ ((p : ℝ)/2-A) x - dlrFarCenteredRowLimit .right A γ x| +
      |cutoffBackground ((p : ℝ)/2) x - cutoffBackground ((p : ℝ)/2) 0| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

private theorem integral_anchoredCutoffRow {Λ : Window} (γ ζ : Configuration) (p : ℕ) :
    (∫ x in Λ.carrier, dlrAnchoredCutoffRow Λ γ p x ∂ζ.measure) =
      (∫ x in Λ.carrier, ∫ y in cutoff p \ Λ.carrier, logKernel (x-y) ∂γ.measure ∂ζ.measure) -
        (ζ.measure Λ.carrier).toReal * ∫ y in cutoff p \ Λ.carrier, logKernel (-y) ∂γ.measure := by
  let E := cutoff p \ Λ.carrier
  have hE : MeasurableSet E := measurableSet_Icc.diff Λ.measurable
  have hB : Bornology.IsBounded E := (Metric.isBounded_Icc _ _).subset sdiff_subset
  let F := fun x => ∫ y in E, logKernel (x-y) ∂γ.measure
  let c := ∫ y in E, logKernel (-y) ∂γ.measure
  have hRow (x : ℝ) : dlrAnchoredCutoffRow Λ γ p x = F x - c := by
    exact integral_sub (γ.integrable_restrict_bounded hE hB _) (γ.integrable_restrict_bounded hE hB _)
  simp_rw [hRow]
  rw [integral_sub (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded F)
    (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded (fun _ : ℝ => c)), setIntegral_const,
    smul_eq_mul, measureReal_def]

/-- The exact finite move function expressed in anchored rows. The values
subtracted at the anchor cancel because both configurations have the
same number of particles in the window. -/
theorem truncatedMove_eq_dlrAnchoredCutoffRow {Λ : Window} {γ η : Configuration}
    (p : ℕ) (hη : η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    truncatedMove Λ p η γ =
      (∫ x in Λ.carrier, dlrAnchoredCutoffRow Λ γ p x ∂η.measure) -
        ∫ x in Λ.carrier, dlrAnchoredCutoffRow Λ γ p x ∂γ.measure := by
  rw [integral_anchoredCutoffRow, integral_anchoredCutoffRow,
    hη.2, γ.measure_eq_count Λ.measurable Λ.bounded]
  unfold truncatedMove
  dsimp only
  ring

private theorem integral_error_le_of_uniform_bound (Λ : Window) (ζ : Configuration)
    {F G : ℝ → ℝ} {δ : ℝ} (h : ∀ x ∈ Λ.carrier, |F x - G x| ≤ δ) :
    |(∫ x in Λ.carrier, F x ∂ζ.measure) - ∫ x in Λ.carrier, G x ∂ζ.measure| ≤
      δ * (ζ.measure Λ.carrier).toReal := by
  have hfin : ζ.measure Λ.carrier < ⊤ := by
    rw [ζ.measure_eq_count Λ.measurable Λ.bounded]
    exact ENNReal.natCast_lt_top _
  rw [← integral_sub (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded F)
    (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded G), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (f := fun x => F x-G x) hfin fun x hx => by
    rw [Real.norm_eq_abs]
    exact h x hx

/-- Uniform convergence of the actual move function on the entire
fixed-count fibre, with the original sequence of symmetric cutoffs. -/
theorem isMoveLimit_of_dlrAnchoredCutoffRow (Λ : Window) (γ : Configuration) {G : ℝ → ℝ}
    (hG : TendstoUniformlyOn (dlrAnchoredCutoffRow Λ γ) G atTop Λ.carrier) :
    IsMoveLimit Λ γ (fun η =>
      (∫ x in Λ.carrier, G x ∂η.measure) - ∫ x in Λ.carrier, G x ∂γ.measure) := by
  intro ε hε
  let n := γ.count Λ.carrier
  let δ := ε / (2*(n+1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_window_subset_cutoff Λ, Metric.tendstoUniformlyOn_iff.mp hG δ hδ]
    with p hp hU
  refine ⟨hp.1, hp.2, fun η hη => ?_⟩
  have h' (x : ℝ) (hx : x ∈ Λ.carrier) : |dlrAnchoredCutoffRow Λ γ p x - G x| ≤ δ := by
    have h := (hU x hx).le
    rw [dist_comm, Real.dist_eq] at h
    exact h
  have h₁ := integral_error_le_of_uniform_bound Λ η h'
  have h₂ := integral_error_le_of_uniform_bound Λ γ h'
  rw [hη.2, ENNReal.toReal_natCast] at h₁
  rw [γ.measure_eq_count Λ.measurable Λ.bounded, ENNReal.toReal_natCast] at h₂
  rw [truncatedMove_eq_dlrAnchoredCutoffRow p hη]
  let a := ∫ x in Λ.carrier, dlrAnchoredCutoffRow Λ γ p x ∂η.measure
  let b := ∫ x in Λ.carrier, dlrAnchoredCutoffRow Λ γ p x ∂γ.measure
  let c := ∫ x in Λ.carrier, G x ∂η.measure
  let d := ∫ x in Λ.carrier, G x ∂γ.measure
  change |a-b-(c-d)| < ε
  rw [show a-b-(c-d) = (a-c)+(-(b-d)) by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_neg]
  apply (add_le_add h₁ h₂).trans_lt
  change δ * (n : ℝ) + δ * n < ε
  dsimp [δ]
  have hDen : 0 < 2*(n+1 : ℝ) := by positivity
  apply (mul_lt_mul_iff_of_pos_right hDen).mp
  field_simp
  nlinarith

private theorem exists_dlrAuxiliaryRadius (Λ : Window) :
    ∃ B : ℝ, 0 < B ∧ Λ.carrier ⊆ Icc (-B) B := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp Λ.bounded
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx => ?_⟩
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (hC x hx).trans (le_max_left _ _)

/-- Linear interval variance and unit intensity give the uniform move limit
almost surely on any prescribed bounded Borel window. -/
theorem LinearCountDiscrepancy.ae_exists_isMoveLimit
    {P : PointProcess} (hP : LinearCountDiscrepancy P) (hI : UnitIntensity P) (Λ : Window) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∃ M : Configuration → ℝ, IsMoveLimit Λ γ M := by
  obtain ⟨B, hB, hΛ⟩ := exists_dlrAuxiliaryRadius Λ
  let A := B+1
  filter_upwards [hP.ae_integrable_dlrFarSideDiscrepancy .left A,
    hP.ae_integrable_dlrFarSideDiscrepancy .right A,
    ae_measure_singleton_eq_zero hI (-A), ae_measure_singleton_eq_zero hI A]
    with γ hL hR hNegAtom hPosAtom
  have hS (side : BoundarySide) := show
      IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)|/(1+t)^2) (Ioi 0) from by
    cases side
    · exact hL
    · exact hR
  have h := tendstoUniformlyOn_dlrAnchoredCutoffRow Λ γ hB le_rfl hΛ hNegAtom hPosAtom hS
  exact ⟨_, isMoveLimit_of_dlrAnchoredCutoffRow Λ γ h⟩

end

end SineBetaDLR

end

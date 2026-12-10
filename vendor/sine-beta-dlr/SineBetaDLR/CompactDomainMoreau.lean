module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open Set Filter
open scoped Classical Topology

namespace SineBetaDLR
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- A proper lower semicontinuous potential with a real lower bound and a
compact effective-domain container. No convexity is imposed here. -/
structure CompactDomainPotential (V : E → EReal) (K : Set E) (M : ℝ) : Prop where
  compact : IsCompact K
  lowerSemicontinuous : LowerSemicontinuous V
  lower_bound : ∀ w, (M : EReal) ≤ V w
  outside : ∀ w ∉ K, V w = ⊤
  finite_somewhere : ∃ w : E, ∃ v : ℝ, V w = (v : EReal)

/-- Quadratic infimal-convolution objective with the normalization in (72). -/
def moreauObjective (V : E → EReal) (m : ℝ) (z w : E) : EReal :=
  V w + (((m/2)*‖z-w‖^2 : ℝ) : EReal)

/-- The orthogonal Moreau envelope. The same definition works on every
normed additive group, and in particular on the paper's Euclidean subspace. -/
def compactMoreauEnvelope (V : E → EReal) (m : ℝ) (z : E) : EReal :=
  ⨅ w : E, moreauObjective V m z w

@[simp] theorem moreauObjective_self (V : E → EReal) (m : ℝ) (z : E) :
    moreauObjective V m z z = V z := by
  simp [moreauObjective]

theorem compactMoreauEnvelope_le (V : E → EReal) (m : ℝ) (z w : E) :
    compactMoreauEnvelope V m z ≤ moreauObjective V m z w := iInf_le _ w

theorem compactMoreauEnvelope_le_self (V : E → EReal) (m : ℝ) (z : E) :
    compactMoreauEnvelope V m z ≤ V z := by
  simpa only [moreauObjective_self] using compactMoreauEnvelope_le V m z z

theorem moreauObjective_lower_bound {V : E → EReal} {M m : ℝ}
    (hM : ∀ w, (M : EReal) ≤ V w) (hm : 0 ≤ m) (z w : E) :
    (M : EReal) ≤ moreauObjective V m z w := by
  have hq : (0 : EReal) ≤ (((m/2)*‖z-w‖^2 : ℝ) : EReal) := by
    exact_mod_cast (mul_nonneg (by positivity : 0 ≤ m/2) (sq_nonneg ‖z-w‖))
  exact (hM w).trans (by simpa only [moreauObjective,add_zero] using add_le_add (le_refl (V w)) hq)

theorem compactMoreauEnvelope_lower_bound {V : E → EReal} {M m : ℝ}
    (hM : ∀ w, (M : EReal) ≤ V w) (hm : 0 ≤ m) (z : E) :
    (M : EReal) ≤ compactMoreauEnvelope V m z :=
  le_iInf (moreauObjective_lower_bound hM hm z)

theorem lowerSemicontinuous_moreauObjective {V : E → EReal}
    (hV : LowerSemicontinuous V) (m : ℝ) (z : E) :
    LowerSemicontinuous (moreauObjective V m z) := by
  have hq : Continuous (fun w : E => (m/2)*‖z-w‖^2) := by fun_prop
  have hqE : Continuous (fun w : E => (((m/2)*‖z-w‖^2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp hq
  exact hV.add' hqE.lowerSemicontinuous (fun w =>
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))

/-- Compact-domain lower semicontinuity gives an attained global infimum. -/
theorem CompactDomainPotential.exists_minimizer {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M) (m : ℝ) (z : E) :
    ∃ p ∈ K, moreauObjective V m z p = compactMoreauEnvelope V m z := by
  obtain ⟨w,v,hw⟩ := hV.finite_somewhere
  have hwK : w ∈ K := by
    by_contra hn
    have htop := hV.outside w hn
    rw [hw] at htop
    exact EReal.coe_ne_top v htop
  obtain ⟨p,hp,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨w,hwK⟩ hV.compact
    ((lowerSemicontinuous_moreauObjective hV.lowerSemicontinuous m z).lowerSemicontinuousOn K)
  refine ⟨p,hp,le_antisymm ?_ (compactMoreauEnvelope_le V m z p)⟩
  apply le_iInf
  intro u
  by_cases hu : u ∈ K
  · exact hmin hu
  · simp only [moreauObjective,hV.outside u hu,EReal.top_add_coe,le_top]

/-- The envelope has a finite real value everywhere for nonnegative
regularization parameter. -/
theorem CompactDomainPotential.envelope_finite {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 ≤ m) (z : E) :
    ∃ v : ℝ, compactMoreauEnvelope V m z = (v : EReal) := by
  have hl := compactMoreauEnvelope_lower_bound hV.lower_bound hm z
  have hb : compactMoreauEnvelope V m z ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) hl
  obtain ⟨w,v,hw⟩ := hV.finite_somewhere
  have hu := compactMoreauEnvelope_le V m z w
  rw [moreauObjective,hw,← EReal.coe_add] at hu
  have ht : compactMoreauEnvelope V m z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hu
  exact ⟨(compactMoreauEnvelope V m z).toReal,(EReal.coe_toReal ht hb).symm⟩

/-- Larger quadratic penalties increase the Moreau envelope. -/
theorem compactMoreauEnvelope_monotone (V : E → EReal) (z : E) :
    Monotone (fun m : ℝ => compactMoreauEnvelope V m z) := by
  intro m n hmn
  apply iInf_mono
  intro w
  change V w + _ ≤ V w + _
  apply add_le_add le_rfl
  exact_mod_cast (show (m/2)*‖z-w‖^2 ≤ (n/2)*‖z-w‖^2 from
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Every competitor no worse than the diagonal has the proximal distance
bound, including every attained minimizer. -/
theorem moreauObjective_dist_sq_le {V : E → EReal} {M m v : ℝ}
    (hM : ∀ w, (M : EReal) ≤ V w) (hm : 0 < m) {z p : E}
    (hz : V z = (v : EReal)) (hp : moreauObjective V m z p ≤ V z) :
    ‖p-z‖^2 ≤ 2*(v-M)/m := by
  have hl : ((M+(m/2)*‖z-p‖^2 : ℝ) : EReal) ≤ moreauObjective V m z p := by
    rw [EReal.coe_add]
    change (M : EReal) + _ ≤ V p + _
    exact add_le_add (hM p) le_rfl
  have hreal : M+(m/2)*‖z-p‖^2 ≤ v := by
    exact_mod_cast (hl.trans (hp.trans_eq hz))
  rw [norm_sub_rev] at hreal
  apply (le_div_iff₀ hm).mpr
  nlinarith

/-- A chosen attained minimizer; no uniqueness claim is needed. -/
def CompactDomainPotential.prox {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M) (m : ℝ) (z : E) : E :=
  (hV.exists_minimizer m z).choose

theorem CompactDomainPotential.prox_mem {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M) (m : ℝ) (z : E) : hV.prox m z ∈ K :=
  (hV.exists_minimizer m z).choose_spec.1

theorem CompactDomainPotential.objective_prox_eq {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M) (m : ℝ) (z : E) :
    moreauObjective V m z (hV.prox m z) = compactMoreauEnvelope V m z :=
  (hV.exists_minimizer m z).choose_spec.2

theorem CompactDomainPotential.prox_dist_sq_le {V : E → EReal} {K : Set E} {M m v : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 < m) {z : E} (hz : V z = (v : EReal)) :
    ‖hV.prox m z-z‖^2 ≤ 2*(v-M)/m := by
  apply moreauObjective_dist_sq_le hV.lower_bound hm hz
  rw [hV.objective_prox_eq]
  exact compactMoreauEnvelope_le_self V m z

/-- Lower semicontinuity and a uniform real lower bound force every strict
sublevel of `V(z)` below the envelopes once the penalty is sufficiently large.
This approximation fact does not require compactness or convexity. -/
theorem eventually_le_compactMoreauEnvelope {V : E → EReal} {M : ℝ}
    (hV : LowerSemicontinuous V) (hM : ∀ w, (M : EReal) ≤ V w)
    (z : E) {a : ℝ} (ha : (a : EReal) < V z) :
    ∀ᶠ m : ℝ in atTop, (a : EReal) ≤ compactMoreauEnvelope V m z := by
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (hV z a ha)
  let m₀ := max (0 : ℝ) (2*(a-M)/r^2)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hm₀ : 0 ≤ m := (le_max_left _ _).trans hm
  have hmr : 2*(a-M) ≤ m*r^2 :=
    (div_le_iff₀ (sq_pos_of_pos hr)).mp ((le_max_right _ _).trans hm)
  apply le_iInf
  intro w
  by_cases hnear : ‖z-w‖ < r
  · have hwa : (a : EReal) ≤ V w := by
      apply le_of_lt
      apply hrsub
      simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hnear
    have hq : (0 : EReal) ≤ (((m/2)*‖z-w‖^2 : ℝ) : EReal) := by
      exact_mod_cast (mul_nonneg (by positivity : 0 ≤ m/2) (sq_nonneg ‖z-w‖))
    simpa only [moreauObjective,add_zero] using add_le_add hwa hq
  · have hsq : r^2 ≤ ‖z-w‖^2 :=
      (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (le_of_not_gt hnear)
    have hreal : a ≤ M+(m/2)*‖z-w‖^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ m/2)]
    have hl : ((M+(m/2)*‖z-w‖^2 : ℝ) : EReal) ≤ moreauObjective V m z w := by
      rw [EReal.coe_add]
      exact add_le_add (hM w) le_rfl
    exact (EReal.coe_le_coe_iff.mpr hreal).trans hl

/-- Moreau envelopes ascend pointwise to the extended-real potential,
including points where that potential is infinite. -/
theorem tendsto_compactMoreauEnvelope {V : E → EReal} {M : ℝ}
    (hV : LowerSemicontinuous V) (hM : ∀ w, (M : EReal) ≤ V w) (z : E) :
    Tendsto (fun m : ℝ => compactMoreauEnvelope V m z) atTop (𝓝 (V z)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := EReal.exists_between_coe_real ha
    exact (eventually_le_compactMoreauEnvelope hV hM z hb).mono (fun m hm => hab.trans_le hm)
  · intro b hb
    exact Eventually.of_forall (fun m => (compactMoreauEnvelope_le_self V m z).trans_lt hb)

theorem CompactDomainPotential.tendsto_envelope {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M) (z : E) :
    Tendsto (fun m : ℝ => compactMoreauEnvelope V m z) atTop (𝓝 (V z)) :=
  tendsto_compactMoreauEnvelope hV.lowerSemicontinuous hV.lower_bound z

/-- The potential is the pointwise supremum of its envelopes. -/
theorem iSup_compactMoreauEnvelope_eq {V : E → EReal} {M : ℝ}
    (hV : LowerSemicontinuous V) (hM : ∀ w, (M : EReal) ≤ V w) (z : E) :
    (⨆ m : ℝ, compactMoreauEnvelope V m z) = V z :=
  tendsto_nhds_unique (tendsto_atTop_iSup (compactMoreauEnvelope_monotone V z))
    (tendsto_compactMoreauEnvelope hV hM z)

/-- Proximal minimizers converge to every finite-potential point as the
penalty tends to infinity. -/
theorem CompactDomainPotential.tendsto_prox {V : E → EReal} {K : Set E} {M v : ℝ}
    (hV : CompactDomainPotential V K M) {z : E} (hz : V z = (v : EReal)) :
    Tendsto (fun m : ℝ => hV.prox m z) atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Tendsto (fun m : ℝ => Real.sqrt (2*(v-M)/m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,Real.sqrt_zero] using
      Real.continuous_sqrt.tendsto 0 |>.comp (tendsto_id.const_div_atTop (2*(v-M)))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hu
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  exact Real.le_sqrt_of_sq_le (hV.prox_dist_sq_le hm hz)

/-- The finite-value formulation directly in terms of `EReal.toReal`. -/
theorem CompactDomainPotential.prox_dist_sq_le_toReal {V : E → EReal} {K : Set E} {M m : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 < m) {z : E} (hz : V z ≠ ⊤) :
    ‖hV.prox m z-z‖^2 ≤ 2*((V z).toReal-M)/m := by
  have hzbot : V z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hV.lower_bound z)
  exact hV.prox_dist_sq_le hm (EReal.coe_toReal hz hzbot).symm

/-- A compact effective domain gives an explicit quadratic lower bound on
the finite envelope, the coercivity ingredient for later Gibbs moment bounds. -/
theorem CompactDomainPotential.envelope_quadratic_lower_bound
    {V : E → EReal} {K : Set E} {M m R : ℝ}
    (hV : CompactDomainPotential V K M) (hm : 0 ≤ m)
    (hK : ∀ p ∈ K, ‖p‖ ≤ R) (z : E) :
    ((M+(m/2)*(max 0 (‖z‖-R))^2 : ℝ) : EReal) ≤ compactMoreauEnvelope V m z := by
  let p := hV.prox m z
  have hp : ‖p‖ ≤ R := hK p (hV.prox_mem m z)
  have htri := norm_add_le (z-p) p
  rw [sub_add_cancel] at htri
  have hdist : max 0 (‖z‖-R) ≤ ‖z-p‖ :=
    max_le (norm_nonneg _) (by linarith)
  have hsq : (max 0 (‖z‖-R))^2 ≤ ‖z-p‖^2 :=
    (sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr hdist
  have hreal : M+(m/2)*(max 0 (‖z‖-R))^2 ≤ M+(m/2)*‖z-p‖^2 := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ m/2))
  have hl : ((M+(m/2)*‖z-p‖^2 : ℝ) : EReal) ≤ moreauObjective V m z p := by
    rw [EReal.coe_add]
    exact add_le_add (hV.lower_bound p) le_rfl
  exact (EReal.coe_le_coe_iff.mpr hreal).trans (hl.trans_eq (hV.objective_prox_eq m z))

/-- Positive integer penalties give the same pointwise monotone approximation. -/
theorem CompactDomainPotential.tendsto_envelope_nat {V : E → EReal} {K : Set E} {M : ℝ}
    (hV : CompactDomainPotential V K M) (z : E) :
    Tendsto (fun n : ℕ => compactMoreauEnvelope V ((n : ℝ)+1) z) atTop (𝓝 (V z)) :=
  (hV.tendsto_envelope z).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

end
end SineBetaDLR
end

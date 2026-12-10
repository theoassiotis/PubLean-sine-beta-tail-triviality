module

public import SineBetaDLR.LocalFieldCoordinates
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (b : ℕ)

def localFieldDenseFamily : ℕ → LocalFieldCoordinate q b := denseSeq _

def localFieldApproxRadius (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

theorem localFieldApproxRadius_pos (n : ℕ) : 0 < localFieldApproxRadius n := by
  unfold localFieldApproxRadius
  positivity

theorem exists_localFieldApprox (f : LocalFieldCoordinate q b) (n : ℕ) :
    ∃ i : ℕ, dist f (localFieldDenseFamily q b i) < localFieldApproxRadius n := by
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (LocalFieldCoordinate q b))
    f (localFieldApproxRadius n) (localFieldApproxRadius_pos n)
  exact ⟨i, hi⟩

def localFieldApproxIndex (f : LocalFieldCoordinate q b) (n : ℕ) : ℕ :=
  Nat.find (exists_localFieldApprox q b f n)

theorem measurable_localFieldApproxIndex (n : ℕ) :
    Measurable (fun f : LocalFieldCoordinate q b => localFieldApproxIndex q b f n) := by
  apply measurable_find (exists_localFieldApprox q b · n)
  intro i
  exact measurableSet_lt (measurable_id.dist measurable_const) measurable_const

def localFieldLpApprox (f : LocalFieldCoordinate q b) (n : ℕ) : LocalFieldCoordinate q b :=
  localFieldDenseFamily q b (localFieldApproxIndex q b f n)

theorem dist_localFieldLpApprox (f : LocalFieldCoordinate q b) (n : ℕ) :
    dist (localFieldLpApprox q b f n) f < localFieldApproxRadius n := by
  rw [dist_comm]
  exact Nat.find_spec (exists_localFieldApprox q b f n)

def localFieldApproxValue (n : ℕ) (p : LocalFieldCoordinate q b × Plane) : Plane :=
  localFieldLpApprox q b p.1 n p.2

theorem measurable_localFieldApproxValue (n : ℕ) :
    Measurable (localFieldApproxValue q b n) := by
  have heval : Measurable (fun p : ℕ × Plane => localFieldDenseFamily q b p.1 p.2) :=
    measurable_from_prod_countable_right (fun i => (Lp.stronglyMeasurable
      (localFieldDenseFamily q b i)).measurable)
  exact heval.comp (((measurable_localFieldApproxIndex q b n).comp measurable_fst).prodMk measurable_snd)

theorem tendsto_localFieldLpApprox (f : LocalFieldCoordinate q b) :
    Tendsto (localFieldLpApprox q b f) atTop (𝓝 f) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg) (fun n => (dist_localFieldLpApprox q b f n).le)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private def localFieldCauchyBound (n : ℕ) : ℝ≥0∞ := 3 * (2⁻¹ : ℝ≥0∞) ^ n

private theorem localFieldCauchyBound_summable : (∑' n, localFieldCauchyBound n) ≠ ⊤ := by
  norm_num [localFieldCauchyBound, ENNReal.tsum_mul_left]

private theorem localFieldApprox_control (f : LocalFieldCoordinate q b) (N n m : ℕ)
    (hn : N ≤ n) (hm : N ≤ m) :
    eLpNorm (fun X => localFieldApproxValue q b n (f, X) - localFieldApproxValue q b m (f, X))
      (ENNReal.ofReal q) (volume.restrict (localFieldBall b)) < localFieldCauchyBound N := by
  have hnrad : localFieldApproxRadius n ≤ localFieldApproxRadius N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hmrad : localFieldApproxRadius m ≤ localFieldApproxRadius N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hd : dist (localFieldLpApprox q b f n) (localFieldLpApprox q b f m) <
      3 * localFieldApproxRadius N := by
    have htri := dist_triangle (localFieldLpApprox q b f n) f (localFieldLpApprox q b f m)
    have hn' := dist_localFieldLpApprox q b f n
    have hm' := dist_localFieldLpApprox q b f m
    rw [dist_comm f] at htri
    nlinarith [localFieldApproxRadius_pos N]
  change eLpNorm (⇑(localFieldLpApprox q b f n) - ⇑(localFieldLpApprox q b f m)) _ _ < _
  rw [← Lp.edist_def, Lp.edist_dist]
  have he : ENNReal.ofReal (3 * localFieldApproxRadius N) = localFieldCauchyBound N := by
    simp [localFieldApproxRadius, localFieldCauchyBound, ENNReal.ofReal_mul,
      ENNReal.ofReal_pow, ENNReal.inv_pow]
  rw [← he]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (localFieldApproxRadius_pos N))).mpr hd

/-- A total Borel representative of a single Lp coordinate. `limUnder` assigns
a fixed default wherever the displayed measurable approximants do not converge. -/
def borelLpFieldRepresentative (p : LocalFieldCoordinate q b × Plane) : Plane :=
  limUnder atTop (fun n => localFieldApproxValue q b n p)

theorem measurable_borelLpFieldRepresentative : Measurable (borelLpFieldRepresentative q b) :=
  (StronglyMeasurable.limUnder
    (fun n => (measurable_localFieldApproxValue q b n).stronglyMeasurable)).measurable

theorem borelLpFieldRepresentative_ae (f : LocalFieldCoordinate q b) :
    (fun X => borelLpFieldRepresentative q b (f, X)) =ᵐ[volume.restrict (localFieldBall b)] f := by
  let μ := (volume : Measure Plane).restrict (localFieldBall b)
  let F := fun n X => localFieldApproxValue q b n (f, X)
  let g := fun X => borelLpFieldRepresentative q b (f, X)
  have hF : ∀ n, MemLp (F n) (ENNReal.ofReal q) μ := fun n => Lp.memLp (localFieldLpApprox q b f n)
  have hc := localFieldApprox_control q b f
  have ha := Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hF n).aestronglyMeasurable)
    (Fact.out : 1 ≤ ENNReal.ofReal q) localFieldCauchyBound_summable hc
  have hlim : ∀ᵐ X ∂μ, Tendsto (fun n => F n X) atTop (𝓝 (g X)) := by
    filter_upwards [ha] with X hX
    obtain ⟨l, hl⟩ := hX
    have he : g X = l := hl.limUnder_eq
    rw [he]
    exact hl
  have ht := Lp.cauchy_tendsto_of_tendsto (fun n => (hF n).aestronglyMeasurable) g
    localFieldCauchyBound_summable hc hlim
  have hg : MemLp g (ENNReal.ofReal q) μ := Lp.memLp_of_cauchy_tendsto Fact.out hF g ht
  have hLp : Tendsto (localFieldLpApprox q b f) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hg).mpr ht
  have heq : hg.toLp g = f := tendsto_nhds_unique hLp (tendsto_localFieldLpApprox q b f)
  exact hg.coeFn_toLp.symm.trans (heq ▸ Filter.EventuallyEq.rfl)

theorem measurable_localFieldBallIndex : Measurable localFieldBallIndex :=
  measurable_find mem_some_localFieldBall measurableSet_localFieldBall

/-- A jointly Borel representative of every compatible local Lq field code.
Each spatial point uses its least containing ball. -/
def borelLocalFieldRepresentative (p : CompatibleLocalFieldCode q × Plane) : Plane :=
  borelLpFieldRepresentative q (localFieldBallIndex p.2)
    (p.1.val (localFieldBallIndex p.2), p.2)

theorem measurable_borelLocalFieldRepresentative :
    Measurable (borelLocalFieldRepresentative q) := by
  have hf (n : ℕ) : Measurable (fun p : CompatibleLocalFieldCode q × Plane =>
      borelLpFieldRepresentative q n (p.1.val n, p.2)) := by
    exact (measurable_borelLpFieldRepresentative q n).comp
      (((measurable_localFieldCode_coordinate q n).comp measurable_fst).prodMk measurable_snd)
  exact Measurable.find hf (fun n => measurable_snd (measurableSet_localFieldBall n))
    (fun p => mem_some_localFieldBall p.2)

/-- The Borel representative is the same global AE field as the earlier
least-ball gluing; no null set uniform in the code is asserted. -/
theorem borelLocalFieldRepresentative_ae_glue (ξ : CompatibleLocalFieldCode q) :
    (fun X => borelLocalFieldRepresentative q (ξ, X)) =ᵐ[volume]
      glueLocalFieldCoordinates q ξ.val := by
  have hm (m : ℕ) : ∀ᵐ X ∂(volume : Measure Plane), X ∈ localFieldBall m →
      borelLpFieldRepresentative q m (ξ.val m, X) = ξ.val m X :=
    (ae_restrict_iff' (measurableSet_localFieldBall m)).mp
      (borelLpFieldRepresentative_ae q m (ξ.val m))
  filter_upwards [ae_all_iff.mpr hm] with X hX
  exact hX (localFieldBallIndex X) (mem_localFieldBallIndex X)

theorem locallyLq_borelLocalFieldRepresentative (ξ : CompatibleLocalFieldCode q) :
    LocallyLq q (fun X => borelLocalFieldRepresentative q (ξ, X)) :=
  (locallyLq_glueLocalFieldCoordinates q ξ.val ξ.property).congr_ae
    (borelLocalFieldRepresentative_ae_glue q ξ).symm

theorem code_borelLocalFieldRepresentative (ξ : CompatibleLocalFieldCode q) :
    codeLocalField q (fun X => borelLocalFieldRepresentative q (ξ, X))
      (locallyLq_borelLocalFieldRepresentative q ξ) = ξ := by
  calc
    _ = codeLocalField q (glueLocalFieldCoordinates q ξ.val)
        (locallyLq_glueLocalFieldCoordinates q ξ.val ξ.property) :=
      (codeLocalField_eq_iff q _ _).mpr (borelLocalFieldRepresentative_ae_glue q ξ)
    _ = ξ := codeLocalField_glue q ξ

/-- On a code arising from a field, the Borel representative equals the
original field almost everywhere for plane Lebesgue measure. -/
theorem borelLocalFieldRepresentative_code_ae (E : Plane → Plane) (hE : LocallyLq q E) :
    (fun X => borelLocalFieldRepresentative q (codeLocalField q E hE, X)) =ᵐ[volume] E :=
  (borelLocalFieldRepresentative_ae_glue q (codeLocalField q E hE)).trans
    (glue_codeLocalField_ae q E hE)

end
end SineBetaDLR
end

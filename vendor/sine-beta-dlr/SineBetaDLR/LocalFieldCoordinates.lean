module

public import SineBetaDLR.EnergyPairing
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal

namespace SineBetaDLR
noncomputable section

/-- The countable compact-ball exhaustion used to code a local field. -/
def localFieldBall (n : ℕ) : Set Plane := Metric.closedBall 0 ((n : ℝ) + 1)

theorem measurableSet_localFieldBall (n : ℕ) : MeasurableSet (localFieldBall n) :=
  measurableSet_closedBall

theorem localFieldBall_mono {n m : ℕ} (hnm : n ≤ m) : localFieldBall n ⊆ localFieldBall m :=
  Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hnm 1)

theorem mem_some_localFieldBall (X : Plane) : ∃ n : ℕ, X ∈ localFieldBall n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖X‖
  refine ⟨n, ?_⟩
  change dist X 0 ≤ (n : ℝ) + 1
  rw [dist_zero_right]
  linarith

theorem iUnion_localFieldBall : (⋃ n, localFieldBall n) = univ := by
  ext X
  simp only [mem_iUnion, mem_univ, iff_true]
  exact mem_some_localFieldBall X

abbrev LocalFieldCoordinate (q : ℝ) (n : ℕ) :=
  Lp Plane (ENNReal.ofReal q) (volume.restrict (localFieldBall n))

abbrev LocalFieldCoordinates (q : ℝ) := ∀ n : ℕ, LocalFieldCoordinate q n

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- Restriction from a larger ball is a continuous linear contraction. -/
def localFieldRestrict {n m : ℕ} (hnm : n ≤ m) :
    LocalFieldCoordinate q m →L[ℝ] LocalFieldCoordinate q n :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using (Measure.restrict_mono_set (μ := (volume : Measure Plane))
      (localFieldBall_mono hnm)))

theorem localFieldRestrict_ae {n m : ℕ} (hnm : n ≤ m) (f : LocalFieldCoordinate q m) :
    localFieldRestrict q hnm f =ᵐ[volume.restrict (localFieldBall n)] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

theorem continuous_localFieldRestrict {n m : ℕ} (hnm : n ≤ m) :
    Continuous (localFieldRestrict q hnm) := (localFieldRestrict q hnm).continuous

theorem norm_localFieldRestrict_le {n m : ℕ} (hnm : n ≤ m) :
    ‖localFieldRestrict q hnm‖ ≤ 1 := by
  have h := Lp.norm_LpToLpOfMeasureLeSMul_le (E := Plane)
    (p := ENNReal.ofReal q) (c := 1) (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    (show volume.restrict (localFieldBall n) ≤ (1 : ℝ≥0∞) • volume.restrict (localFieldBall m) by
      simpa using (Measure.restrict_mono_set (μ := (volume : Measure Plane))
        (localFieldBall_mono hnm)))
  simpa [localFieldRestrict] using h

theorem localFieldRestrict_self (n : ℕ) (f : LocalFieldCoordinate q n) :
    localFieldRestrict q le_rfl f = f := by
  apply Lp.ext
  exact localFieldRestrict_ae q le_rfl f

theorem localFieldRestrict_comp {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l)
    (f : LocalFieldCoordinate q l) :
    localFieldRestrict q hnm (localFieldRestrict q hml f) =
      localFieldRestrict q (hnm.trans hml) f := by
  apply Lp.ext
  exact ((localFieldRestrict_ae q hnm _).trans
    (ae_restrict_of_ae_restrict_of_subset (localFieldBall_mono hnm)
      (localFieldRestrict_ae q hml f))).trans (localFieldRestrict_ae q (hnm.trans hml) f).symm

/-- The compatible coordinates form the inverse limit of the ball restrictions. -/
def CompatibleLocalFieldCoordinates (ξ : LocalFieldCoordinates q) : Prop :=
  ∀ (n m : ℕ) (hnm : n ≤ m), localFieldRestrict q hnm (ξ m) = ξ n

abbrev CompatibleLocalFieldCode := {ξ : LocalFieldCoordinates q // CompatibleLocalFieldCoordinates q ξ}

def localFieldCoordinates (E : Plane → Plane) (hE : LocallyLq q E) : LocalFieldCoordinates q :=
  fun n => (hE ((n : ℝ) + 1) (by positivity)).toLp E

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem localFieldCoordinates_ae (E : Plane → Plane) (hE : LocallyLq q E) (n : ℕ) :
    localFieldCoordinates q E hE n =ᵐ[volume.restrict (localFieldBall n)] E :=
  MemLp.coeFn_toLp _

theorem localFieldCoordinates_compatible (E : Plane → Plane) (hE : LocallyLq q E) :
    CompatibleLocalFieldCoordinates q (localFieldCoordinates q E hE) := by
  intro n m hnm
  apply Lp.ext
  exact ((localFieldRestrict_ae q hnm _).trans
    (ae_restrict_of_ae_restrict_of_subset (localFieldBall_mono hnm)
      (localFieldCoordinates_ae q E hE m))).trans (localFieldCoordinates_ae q E hE n).symm

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem localFieldCoordinates_eq_iff {E F : Plane → Plane}
    (hE : LocallyLq q E) (hF : LocallyLq q F) :
    localFieldCoordinates q E hE = localFieldCoordinates q F hF ↔ E =ᵐ[volume] F := by
  constructor
  · intro he
    have hn (n : ℕ) : E =ᵐ[volume.restrict (localFieldBall n)] F := by
      have hc := congrFun he n
      exact (localFieldCoordinates_ae q E hE n).symm.trans
        (hc ▸ localFieldCoordinates_ae q F hF n)
    have ha := (ae_restrict_iUnion_iff localFieldBall (fun X => E X = F X)).mpr hn
    change ∀ᵐ X ∂(volume : Measure Plane), E X = F X
    simpa only [iUnion_localFieldBall, Measure.restrict_univ] using ha
  · intro he
    funext n
    apply Lp.ext
    exact ((localFieldCoordinates_ae q E hE n).trans (ae_restrict_of_ae he)).trans
      (localFieldCoordinates_ae q F hF n).symm

/-- A field is reconstructed using the least ball containing the point. -/
def localFieldBallIndex (X : Plane) : ℕ := Nat.find (mem_some_localFieldBall X)

theorem mem_localFieldBallIndex (X : Plane) : X ∈ localFieldBall (localFieldBallIndex X) :=
  Nat.find_spec (mem_some_localFieldBall X)

theorem localFieldBallIndex_le {X : Plane} {n : ℕ} (hX : X ∈ localFieldBall n) :
    localFieldBallIndex X ≤ n := Nat.find_min' (mem_some_localFieldBall X) hX

def glueLocalFieldCoordinates (ξ : LocalFieldCoordinates q) (X : Plane) : Plane :=
  ξ (localFieldBallIndex X) X

theorem glueLocalFieldCoordinates_ae (ξ : LocalFieldCoordinates q)
    (hξ : CompatibleLocalFieldCoordinates q ξ) (n : ℕ) :
    glueLocalFieldCoordinates q ξ =ᵐ[volume.restrict (localFieldBall n)] ξ n := by
  have hp (m : ℕ) : ∀ᵐ X ∂(volume : Measure Plane),
      m ≤ n → X ∈ localFieldBall m → ξ m X = ξ n X := by
    by_cases hmn : m ≤ n
    · have ha : ξ m =ᵐ[volume.restrict (localFieldBall m)] ξ n := by
        rw [← hξ m n hmn]
        exact localFieldRestrict_ae q hmn (ξ n)
      exact ((ae_restrict_iff' (measurableSet_localFieldBall m)).mp ha).mono
        (fun X hX _ hm => hX hm)
    · exact Eventually.of_forall (fun _ hm => (hmn hm).elim)
  have hall : ∀ᵐ X ∂(volume : Measure Plane), ∀ m : ℕ,
      m ≤ n → X ∈ localFieldBall m → ξ m X = ξ n X := ae_all_iff.mpr hp
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem (measurableSet_localFieldBall n)] with X hX hXn
  exact hX (localFieldBallIndex X) (localFieldBallIndex_le hXn) (mem_localFieldBallIndex X)

theorem locallyLq_glueLocalFieldCoordinates (ξ : LocalFieldCoordinates q)
    (hξ : CompatibleLocalFieldCoordinates q ξ) : LocallyLq q (glueLocalFieldCoordinates q ξ) := by
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hm : MemLp (glueLocalFieldCoordinates q ξ) (ENNReal.ofReal q)
      (volume.restrict (localFieldBall n)) :=
    (Lp.memLp (ξ n)).ae_eq (glueLocalFieldCoordinates_ae q ξ hξ n).symm
  exact hm.mono_measure (Measure.restrict_mono_set (μ := (volume : Measure Plane))
    (Metric.closedBall_subset_closedBall (by linarith : r ≤ (n : ℝ) + 1)))

theorem localFieldCoordinates_glue (ξ : LocalFieldCoordinates q)
    (hξ : CompatibleLocalFieldCoordinates q ξ) :
    localFieldCoordinates q (glueLocalFieldCoordinates q ξ)
      (locallyLq_glueLocalFieldCoordinates q ξ hξ) = ξ := by
  funext n
  apply Lp.ext
  exact (localFieldCoordinates_ae q _ _ n).trans (glueLocalFieldCoordinates_ae q ξ hξ n)

/-- A local field determines a compatible code, independent of changes on a
single global Lebesgue null set. -/
def codeLocalField (E : Plane → Plane) (hE : LocallyLq q E) : CompatibleLocalFieldCode q :=
  ⟨localFieldCoordinates q E hE, localFieldCoordinates_compatible q E hE⟩

theorem codeLocalField_eq_iff {E F : Plane → Plane}
    (hE : LocallyLq q E) (hF : LocallyLq q F) :
    codeLocalField q E hE = codeLocalField q F hF ↔ E =ᵐ[volume] F := by
  rw [Subtype.ext_iff]
  exact localFieldCoordinates_eq_iff q hE hF

theorem codeLocalField_glue (ξ : CompatibleLocalFieldCode q) :
    codeLocalField q (glueLocalFieldCoordinates q ξ.val)
      (locallyLq_glueLocalFieldCoordinates q ξ.val ξ.property) = ξ := by
  apply Subtype.ext
  exact localFieldCoordinates_glue q ξ.val ξ.property

theorem glue_codeLocalField_ae (E : Plane → Plane) (hE : LocallyLq q E) :
    glueLocalFieldCoordinates q (codeLocalField q E hE).val =ᵐ[volume] E := by
  apply (codeLocalField_eq_iff q _ hE).mp
  exact codeLocalField_glue q (codeLocalField q E hE)

/-- The local-field quotient identifies exactly global almost-everywhere
equality, rather than pointwise equality of chosen representatives. -/
def localLqFieldSetoid : Setoid {E : Plane → Plane // LocallyLq q E} where
  r E F := E.val =ᵐ[volume] F.val
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h h' => h.trans h'⟩

abbrev LocalLqFieldClass := Quotient (localLqFieldSetoid q)

def localLqFieldClassToCode : LocalLqFieldClass q → CompatibleLocalFieldCode q :=
  Quotient.lift (fun E => codeLocalField q E.val E.property)
    (fun E F hEF => (codeLocalField_eq_iff q E.property F.property).mpr hEF)

theorem localLqFieldClassToCode_bijective : Function.Bijective (localLqFieldClassToCode q) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro E F hEF
    apply Quotient.sound
    exact (codeLocalField_eq_iff q E.property F.property).mp hEF
  · intro ξ
    refine ⟨Quotient.mk _ ⟨glueLocalFieldCoordinates q ξ.val,
      locallyLq_glueLocalFieldCoordinates q ξ.val ξ.property⟩, ?_⟩
    exact codeLocalField_glue q ξ

/-- The compatible Lp coordinates are an exact coding of local Lq fields
modulo almost-everywhere equality. This is a set-theoretic equivalence. -/
def localLqFieldClassEquivCode : LocalLqFieldClass q ≃ CompatibleLocalFieldCode q :=
  Equiv.ofBijective (localLqFieldClassToCode q) (localLqFieldClassToCode_bijective q)

instance localFieldCoordinateSecondCountable (n : ℕ) :
    SecondCountableTopology (LocalFieldCoordinate q n) := by
  let : Fact (ENNReal.ofReal q ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  infer_instance

instance localFieldCoordinatePolish (n : ℕ) : PolishSpace (LocalFieldCoordinate q n) := by
  infer_instance

instance localFieldCoordinateMeasurableSpace (n : ℕ) : MeasurableSpace (LocalFieldCoordinate q n) :=
  borel _

instance localFieldCoordinateBorelSpace (n : ℕ) : BorelSpace (LocalFieldCoordinate q n) := ⟨rfl⟩

instance localFieldCoordinateStandardBorel (n : ℕ) : StandardBorelSpace (LocalFieldCoordinate q n) :=
  inferInstance

theorem isClosed_compatibleLocalFieldCoordinates :
    IsClosed {ξ : LocalFieldCoordinates q | CompatibleLocalFieldCoordinates q ξ} := by
  have he : {ξ : LocalFieldCoordinates q | CompatibleLocalFieldCoordinates q ξ} =
      ⋂ n : ℕ, ⋂ m : ℕ, ⋂ hnm : n ≤ m,
        {ξ : LocalFieldCoordinates q | localFieldRestrict q hnm (ξ m) = ξ n} := by
    ext ξ
    simp [CompatibleLocalFieldCoordinates]
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun hnm =>
    isClosed_eq ((continuous_localFieldRestrict q hnm).comp (continuous_apply m)) (continuous_apply n)

instance compatibleLocalFieldCodePolish : PolishSpace (CompatibleLocalFieldCode q) :=
  (isClosed_compatibleLocalFieldCoordinates q).polishSpace

instance compatibleLocalFieldCodeStandardBorel : StandardBorelSpace (CompatibleLocalFieldCode q) :=
  inferInstance

theorem measurable_localFieldRestrict {n m : ℕ} (hnm : n ≤ m) :
    Measurable (localFieldRestrict q hnm) := (continuous_localFieldRestrict q hnm).measurable

theorem measurableSet_compatibleLocalFieldCoordinates :
    MeasurableSet {ξ : LocalFieldCoordinates q | CompatibleLocalFieldCoordinates q ξ} :=
  (isClosed_compatibleLocalFieldCoordinates q).measurableSet

theorem continuous_localFieldCode_coordinate (n : ℕ) :
    Continuous (fun ξ : CompatibleLocalFieldCode q => ξ.val n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem measurable_localFieldCode_coordinate (n : ℕ) :
    Measurable (fun ξ : CompatibleLocalFieldCode q => ξ.val n) :=
  (continuous_localFieldCode_coordinate q n).measurable

end
end SineBetaDLR
end

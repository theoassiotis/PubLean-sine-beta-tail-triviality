module

public import CollisionNoncollision.RationalMarkovPastMarginal
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! The coordinate past sigma-field and finite-past deterministic Markov identity. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal
noncomputable section
variable {E : Type*} [MeasurableSpace E]

def rationalPastMap (r : ℚ≥0) (ω : ℚ≥0 → E) : Iic r → E := fun q => ω q.val

@[instance_reducible]
def rationalPastFiltration (r : ℚ≥0) : MeasurableSpace (ℚ≥0 → E) :=
  MeasurableSpace.comap (rationalPastMap (E := E) r) inferInstance

theorem rationalPastFiltration_eq_iSup (r : ℚ≥0) :
    rationalPastFiltration (E := E) r =
      ⨆ q : Iic r, MeasurableSpace.comap (fun ω : ℚ≥0 → E => ω q.val) inferInstance := by
  simp only [rationalPastFiltration, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

theorem rationalPastFiltration_le (r : ℚ≥0) :
    rationalPastFiltration (E := E) r ≤ (inferInstance : MeasurableSpace (ℚ≥0 → E)) :=
  measurable_iff_comap_le.mp (Measurable.of_eval fun q => measurable_pi_apply q.val)

theorem measurable_rationalPastMap (r : ℚ≥0) : Measurable (rationalPastMap (E := E) r) :=
  Measurable.of_eval fun q => measurable_pi_apply q.val

theorem rationalPastFiltration_mono : Monotone (rationalPastFiltration (E := E)) := by
  intro r s hrs
  rw [rationalPastFiltration_eq_iSup, rationalPastFiltration_eq_iSup]
  apply iSup_le
  intro q
  exact le_iSup_of_le ⟨q.val, q.property.trans hrs⟩ le_rfl

variable [StandardBorelSpace E] [Nonempty E]

/-- Every measurable test of finitely many observations before `r` obeys
exact deterministic restart at time `r`, for positive rational increments. -/
theorem lintegral_rationalMarkovKernel_finite_past (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (r : ℚ≥0) {s : ℚ≥0} (hs : 0 < s) (x : E) (I : Finset (Iic r))
    {F : (I → E) → ℝ≥0∞} (hF : Measurable F) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, F (fun i : I => ω i.val.val) * f (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω, F (fun i : I => ω i.val.val) * (∫⁻ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x := by
  let J : Finset ℚ≥0 := insert r (I.image (fun q => q.val))
  have hJnonempty : J.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hJnonempty)
  let t : Fin (n + 1) → ℚ≥0 := J.orderEmbOfFin hn
  have ht : StrictMono t := (J.orderEmbOfFin hn).strictMono
  have hJbound (q : ℚ≥0) (hq : q ∈ J) : q ≤ r := by
    rcases Finset.mem_insert.mp hq with hr | hq
    · exact hr.le
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hq
      exact hp ▸ p.property
  let iR : Fin (n + 1) := (J.orderIsoOfFin hn).symm ⟨r, Finset.mem_insert_self _ _⟩
  have hiR : t iR = r := congrArg Subtype.val ((J.orderIsoOfFin hn).apply_symm_apply ⟨r, Finset.mem_insert_self _ _⟩)
  have hlast : t (Fin.last n) = r := by
    apply le_antisymm
    · exact hJbound _ ((J.orderIsoOfFin hn) (Fin.last n)).property
    · rw [← hiR]
      exact ht.monotone (Fin.le_last iR)
  let j (i : I) : J := ⟨i.val.val, Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩)⟩
  let index (i : I) : Fin (n + 1) := (J.orderIsoOfFin hn).symm (j i)
  have hindex (i : I) : t (index i) = i.val.val :=
    congrArg Subtype.val ((J.orderIsoOfFin hn).apply_symm_apply (j i))
  let select (z : Fin (n + 1) → E) : I → E := fun i => z (index i)
  have hselect : Measurable select := Measurable.of_eval fun i => measurable_pi_apply (index i)
  have htest : Measurable (fun p : (Fin (n + 1) → E) × E => F (select p.1) * f p.2) :=
    (hF.comp (hselect.comp measurable_fst)).mul (hf.comp measurable_snd)
  have h := lintegral_rationalMarkovKernel_tuple_future K hK t ht hlast hs x htest
  have hselectω (ω : ℚ≥0 → E) : select (fun i => ω (t i)) = (fun i : I => ω i.val.val) := by
    funext i
    exact congrArg ω (hindex i)
  simp only [hselectω, lintegral_const_mul _ hf] at h
  exact h

end
end CollisionNoncollision

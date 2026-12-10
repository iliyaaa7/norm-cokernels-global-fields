import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin

/-!
# Norm cokernels and finite-coordinate approximation

The local-to-global proof, residue-degree transfer, and quotient argument for
MathOverflow 507309. The field-specific inputs are parameters. In particular,
`local_norm_detection` describes norm membership in a restricted product after
assembly of local lifts. The manuscript justifies that assembly for the
finite-exception splitting argument and invokes the class field norm theorem.
-/

namespace MO507309

section NormIndex

variable {V I K : Type*} {L : V → Type*}
variable [CommGroup I] [CommGroup K] [∀ v, CommGroup (L v)]
variable [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]

/-- Density on a finite product allows a principal element to meet a finite list of
open local norm-coset conditions. -/
theorem approximate_local_norm_cosets
    (S : Finset V) (coord : ∀ v, I →* L v) (principal : K →* I)
    (localNorm : ∀ v, Subgroup (L v))
    (openNorm : ∀ v, IsOpen (localNorm v : Set (L v)))
    (approx : DenseRange (fun (b : K) (v : S) => coord v (principal b)))
    (x : I) :
    ∃ b : K, ∀ v ∈ S, coord v (x * (principal b)⁻¹) ∈ localNorm v := by
  let U : Set ((v : S) → L v) :=
    ⋂ v : S, {y | coord v x * (y v)⁻¹ ∈ localNorm v}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro v
    exact (openNorm v).preimage (continuous_const.mul (continuous_apply v).inv)
  have hx : (fun (v : S) => coord v x) ∈ U := by
    apply Set.mem_iInter.mpr
    intro v
    simp
  obtain ⟨b, hb⟩ := approx.exists_mem_open hU ⟨_, hx⟩
  refine ⟨b, fun v hv => ?_⟩
  have hvb := Set.mem_iInter.mp hb ⟨v, hv⟩
  change coord v x * (coord v (principal b))⁻¹ ∈ localNorm v at hvb
  simpa only [map_mul, map_inv] using hvb

/-- Finite exceptions to local surjectivity force norm surjectivity modulo the principal group. -/
theorem norm_sup_principal_eq_top_of_finite_exceptions
    (coord : ∀ v, I →* L v) (principal : K →* I) (norm : Subgroup I)
    (localNorm : ∀ v, Subgroup (L v))
    (openNorm : ∀ v, IsOpen (localNorm v : Set (L v)))
    (approx : ∀ S : Finset V,
      DenseRange (fun (b : K) (v : S) => coord v (principal b)))
    (local_norm_detection : ∀ x : I, (∀ v, coord v x ∈ localNorm v) → x ∈ norm)
    (finiteExceptions : {v | localNorm v ≠ ⊤}.Finite) :
    norm ⊔ principal.range = ⊤ := by
  classical
  apply top_unique
  intro x _
  let S := finiteExceptions.toFinset
  obtain ⟨b, hb⟩ := approximate_local_norm_cosets S coord principal
    localNorm openNorm (approx S) x
  have hn : x * (principal b)⁻¹ ∈ norm := by
    apply local_norm_detection
    intro v
    by_cases h : v ∈ S
    · exact hb v h
    · have htop : localNorm v = ⊤ := by
        by_contra hne
        exact h (finiteExceptions.mem_toFinset.mpr hne)
      simp [htop]
  have hleN : norm ≤ norm ⊔ principal.range := le_sup_left
  have hleP : principal.range ≤ norm ⊔ principal.range := le_sup_right
  have hn' : x * (principal b)⁻¹ ∈ norm ⊔ principal.range := hleN hn
  have hb' : principal b ∈ norm ⊔ principal.range := hleP ⟨b, rfl⟩
  simpa [mul_assoc] using (norm ⊔ principal.range).mul_mem hn' hb'

/-- A nontrivial norm cokernel modulo principal elements forces infinitely many exceptional places. -/
theorem infinite_norm_exceptions
    (coord : ∀ v, I →* L v) (principal : K →* I) (norm : Subgroup I)
    (localNorm : ∀ v, Subgroup (L v))
    (openNorm : ∀ v, IsOpen (localNorm v : Set (L v)))
    (approx : ∀ S : Finset V,
      DenseRange (fun (b : K) (v : S) => coord v (principal b)))
    (local_norm_detection : ∀ x : I, (∀ v, coord v x ∈ localNorm v) → x ∈ norm)
    (nontrivialCokernel : norm ⊔ principal.range ≠ ⊤) :
    {v | localNorm v ≠ ⊤}.Infinite := by
  intro hfinite
  exact nontrivialCokernel (norm_sup_principal_eq_top_of_finite_exceptions
    coord principal norm localNorm openNorm approx local_norm_detection hfinite)

end NormIndex

/-- Infinitely many upper places with a divisibility witness give infinitely many lower
places where the degree of every upper place is divisible by the same integer. -/
theorem infinite_places_with_divisible_degrees
    {W V : Type*} (restrict : W → V) (witness : Set W)
    (upperDegree lowerDegree totalDegree : W → ℕ) (p : ℕ)
    (infiniteWitness : witness.Infinite)
    (finiteFibers : ∀ v : V, (restrict ⁻¹' {v}).Finite)
    (tower : ∀ w, totalDegree w = upperDegree w * lowerDegree w)
    (divWitness : ∀ w ∈ witness, p ∣ upperDegree w)
    (uniformDegree : ∀ w w', restrict w = restrict w' → totalDegree w = totalDegree w') :
    {v | ∀ w, restrict w = v → p ∣ totalDegree w}.Infinite := by
  have himage : (restrict '' witness).Infinite := by
    intro hfinite
    exact infiniteWitness ((hfinite.preimage' (fun v _ => finiteFibers v)).subset
      (fun w hw => ⟨w, hw, rfl⟩))
  apply himage.mono
  rintro v ⟨w, hw, rfl⟩ w' heq
  rw [uniformDegree w' w heq, tower w]
  exact dvd_mul_of_dvd_left (divWitness w hw) _

/-- Finite-coordinate approximation constructs infinitely many distinct norm classes.
The valuation of the nth representative at an earlier chosen place is zero. -/
theorem infinite_quotient_of_coordinate_approximation
    {A M J : Type*} [AddCommGroup A] [AddCommGroup M] [Infinite J]
    (N : AddSubgroup A) (value : J → A →+ M) (nonzero : M) (hnz : nonzero ≠ 0)
    (vanishes : ∀ j, N ≤ (value j).ker)
    (approx : ∀ (S : Finset J) (requested : J → M),
      ∃ a : A, ∀ j ∈ S, value j a = requested j) :
    Infinite (A ⧸ N) := by
  classical
  let e := Infinite.natEmbedding J
  let request (n : ℕ) (j : J) : M := if j = e n then nonzero else 0
  let sample (n : ℕ) := (Finset.range (n + 1)).map e
  let repr (n : ℕ) := Classical.choose (approx (sample n) (request n))
  have hrepr (n j : ℕ) (hj : j ≤ n) : value (e j) (repr n) = request n (e j) := by
    apply Classical.choose_spec (approx (sample n) (request n))
    exact Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  let π (n : ℕ) : A ⧸ N := QuotientAddGroup.mk (repr n)
  let test (j : J) := QuotientAddGroup.lift N (value j) (vanishes j)
  have hne (i j : ℕ) (hij : i < j) : π i ≠ π j := by
    intro heq
    have hv : value (e i) (repr i) = value (e i) (repr j) := congrArg (test (e i)) heq
    rw [hrepr i i (Nat.le_refl i), hrepr j i (Nat.le_of_lt hij)] at hv
    exact hnz (by simpa [request, e.injective.ne (Nat.ne_of_lt hij)] using hv)
  refine Infinite.of_injective π ?_
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (hne i j hij h).elim
  · rfl
  · exact (hne j i hij h.symm).elim

end MO507309

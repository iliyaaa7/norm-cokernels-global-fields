-- Adapted from Left to Solve, statements/mo-507309.lean (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-507309.lean
-- Upstream Git blob 2abaa98392a07252a80d2282039518d1a1513bb5. See upstream/NOTICE.
-- Narrowed imports and replaced the target stub with a proof named verified.
-- Proof developed with OpenAI Codex for Iliya Ravesh.
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin

/-!
# Norm cokernels over global function fields

Source: https://mathoverflow.net/questions/507309

The statement uses additive notation for the multiplicative groups of local
fields, ideles and principal ideles. At a place of the lower field the source
local group is the product over the places above it. Its valuation is the
sum of their normalized valuations. Complete splitting is detected at
unramified places by residue degree one.

The input from arithmetic is the local norm and valuation formula, openness
of local norm cosets, weak approximation on finite sets, and the usual
properties of ramification and splitting in towers. The class field theory
input is the finiteness assertion for the base extension and the norm-index
isomorphism for the cyclic extensions over the fixed fields of individual
Galois automorphisms. The statement concludes infinitude of the nonsplit
places and of all three norm cokernels in the question.
-/

namespace OMA.S_mo_507309

/-- Families satisfying the restricted-product condition. -/
def restricted {V : Type} {A : V → Type} [∀ v, AddCommGroup (A v)]
    (U : ∀ v, AddSubgroup (A v)) : AddSubgroup (∀ v, A v) where
  carrier := {x | {v | x v ∉ U v}.Finite}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change {v | a v ∉ U v}.Finite at ha
    change {v | b v ∉ U v}.Finite at hb
    change {v | a v + b v ∉ U v}.Finite
    apply (ha.union hb).subset
    intro v hv
    by_contra h
    have h' : a v ∈ U v ∧ b v ∈ U v := by simpa using h
    exact hv ((U v).add_mem h'.1 h'.2)
  neg_mem' := by
    intro a ha
    change {v | a v ∉ U v}.Finite at ha
    change {v | -a v ∉ U v}.Finite
    simpa using ha

/-- A coordinatewise map of restricted products. -/
def restrictedMap {V : Type} {A B : V → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, AddCommGroup (B v)]
    {U : ∀ v, AddSubgroup (A v)} {W : ∀ v, AddSubgroup (B v)}
    (f : ∀ v, A v →+ B v) (hf : ∀ v x, x ∈ U v → f v x ∈ W v) :
    restricted U →+ restricted W where
  toFun x := ⟨fun v => f v (x.1 v), x.2.subset (fun v hv hx => hv (hf v (x.1 v) hx))⟩
  map_zero' := Subtype.ext (funext (fun v => (f v).map_zero))
  map_add' x y := Subtype.ext (funext (fun v => (f v).map_add (x.1 v) (y.1 v)))

/-- Divisors are integer families of finite support. -/
abbrev Divisor (V : Type) := restricted (fun _ : V => (⊥ : AddSubgroup ℤ))

/-- Multiplication by the local residue degree on each lower divisor coordinate.
For a Galois extension all places above a given place have the same residue
degree. Each lower place has a place above it, so the range of this map is
the image of the usual divisor pushforward. -/
def divisorNorm {V : Type} (f : V → ℕ) : Divisor V →+ Divisor V :=
  restrictedMap (fun v => ({
    toFun := fun n : ℤ => (f v : ℤ) * n
    map_zero' := mul_zero _
    map_add' := mul_add _
  } : ℤ →+ ℤ)) (fun v x hx => by
    have h : x = 0 := hx
    simp [h])

/-- Local arithmetic data for one finite Galois extension. -/
structure NormData where
  Place : Type
  Lower : Place → Type
  Upper : Place → Type
  lowerGroup : ∀ v, AddCommGroup (Lower v)
  upperGroup : ∀ v, AddCommGroup (Upper v)
  lowerUnit : ∀ v, @AddSubgroup (Lower v) (lowerGroup v).toAddGroup
  upperUnit : ∀ v, @AddSubgroup (Upper v) (upperGroup v).toAddGroup
  norm : ∀ v, @AddMonoidHom (Upper v) (Lower v)
    (upperGroup v).toAddZero (lowerGroup v).toAddZero
  norm_unit : ∀ v x, x ∈ upperUnit v → norm v x ∈ lowerUnit v
  lowerVal : ∀ v, @AddMonoidHom (Lower v) ℤ (lowerGroup v).toAddZero inferInstance
  upperVal : ∀ v, @AddMonoidHom (Upper v) ℤ (upperGroup v).toAddZero inferInstance
  lowerVal_unit : ∀ v x, x ∈ lowerUnit v → lowerVal v x = 0
  upperVal_unit : ∀ v x, x ∈ upperUnit v → upperVal v x = 0
  lowerVal_surjective : ∀ v, Function.Surjective (lowerVal v)
  residueDegree : Place → ℕ
  degree_positive : ∀ v, 0 < residueDegree v
  norm_valuation : ∀ v x, lowerVal v (norm v x) = (residueDegree v : ℤ) * upperVal v x
  ramified : Set Place
  ramified_finite : ramified.Finite
  localNorm_split : ∀ v, v ∉ ramified → residueDegree v = 1 →
    Function.Surjective (norm v)
  unitNorm_split : ∀ v, v ∉ ramified → residueDegree v = 1 →
    ∀ x ∈ lowerUnit v, ∃ y ∈ upperUnit v, norm v y = x
  lowerTopology : ∀ v, TopologicalSpace (Lower v)

instance (E : NormData) (v : E.Place) : AddCommGroup (E.Lower v) := E.lowerGroup v
instance (E : NormData) (v : E.Place) : AddCommGroup (E.Upper v) := E.upperGroup v
instance (E : NormData) (v : E.Place) : TopologicalSpace (E.Lower v) := E.lowerTopology v

namespace NormData

variable (E : NormData)

abbrev LowerIdele := restricted E.lowerUnit
abbrev UpperIdele := restricted E.upperUnit

def ideleNorm : E.UpperIdele →+ E.LowerIdele :=
  restrictedMap E.norm E.norm_unit

def lowerDivisor : E.LowerIdele →+ Divisor E.Place :=
  restrictedMap E.lowerVal (fun v x hx => E.lowerVal_unit v x hx)

def upperDivisor : E.UpperIdele →+ Divisor E.Place :=
  restrictedMap E.upperVal (fun v x hx => E.upperVal_unit v x hx)

/-- Places that do not split completely. -/
def nonsplit : Set E.Place := {v | v ∈ E.ramified ∨ E.residueDegree v ≠ 1}

abbrev IdeleCokernel := E.LowerIdele ⧸ E.ideleNorm.range
abbrev DivisorCokernel := Divisor E.Place ⧸ (divisorNorm E.residueDegree).range

/-- Principal ideles in the two restricted products and their norm compatibility. -/
structure Principal where
  lower : AddSubgroup E.LowerIdele
  upper : AddSubgroup E.UpperIdele
  norm_mem : ∀ x ∈ upper, E.ideleNorm x ∈ lower

namespace Principal

variable {E} (P : E.Principal)

def principalNorm : P.upper →+ P.lower :=
  (E.ideleNorm.comp P.upper.subtype).codRestrict P.lower (fun x => P.norm_mem x x.2)

abbrev PrincipalCokernel := P.lower ⧸ P.principalNorm.range

/-- Quotienting the ideles by principal ideles and idelic norms gives the
idele-class norm cokernel by the third isomorphism theorem. -/
abbrev ClassCokernel := E.LowerIdele ⧸ (P.lower ⊔ E.ideleNorm.range)

/-- Weak approximation in the lower field on finitely many places. -/
def WeakApproximation : Prop :=
  ∀ (s : Finset E.Place) (O : ∀ v, Set (E.Lower v)),
    (∀ v ∈ s, IsOpen (O v)) → (∀ v ∈ s, (O v).Nonempty) →
      ∃ x : P.lower, ∀ v ∈ s, x.1.1 v ∈ O v

end Principal

/-- Openness of local field norm cosets. -/
def OpenNormCosets (E : NormData) : Prop :=
  ∀ v (a : E.Lower v), IsOpen {b : E.Lower v | a - b ∈ (E.norm v).range}

/-- Data for the extension over an intermediate field. Each place has
finitely many places above it. If a place splits completely in the full
extension, every place above it in the intermediate field splits completely
in the extension from that field to the top field. -/
structure Intermediate (E : NormData) where
  extension : NormData
  principal : extension.Principal
  approximation : principal.WeakApproximation
  open_norm : extension.OpenNormCosets
  below : extension.Place → E.Place
  finite_fiber : ∀ v, (below ⁻¹' {v}).Finite
  nonsplit_below : ∀ v ∈ extension.nonsplit, below v ∈ E.nonsplit

end NormData

private theorem collapse {E : NormData} (P : E.Principal)
    (ha : P.WeakApproximation) (ho : E.OpenNormCosets)
    (hf : E.nonsplit.Finite) (q : P.ClassCokernel) : q = 0 := by
  classical
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  apply (QuotientAddGroup.eq_zero_iff x).2
  obtain ⟨p,hp⟩ := ha hf.toFinset (fun v => {b | x.val v - b ∈ (E.norm v).range})
    (fun v _ => ho v _) (fun v _ => ⟨x.val v, 0, by simp⟩)
  let z := x - p.val
  have hz : {v | z.val v ∉ E.lowerUnit v}.Finite := z.property
  have lift (v : E.Place) : ∃ y, E.norm v y = z.val v ∧
      (v ∉ E.nonsplit → z.val v ∈ E.lowerUnit v → y ∈ E.upperUnit v) := by
    by_cases h : v ∈ E.nonsplit
    · obtain ⟨y,hy⟩ := hp v (hf.mem_toFinset.mpr h)
      exact ⟨y,hy,fun hn => (hn h).elim⟩
    have a : v ∉ E.ramified := fun hv => h (Or.inl hv)
    have b : E.residueDegree v = 1 := by by_contra hn; exact h (Or.inr hn)
    by_cases u : z.val v ∈ E.lowerUnit v
    · obtain ⟨y,hy,he⟩ := E.unitNorm_split v a b _ u
      exact ⟨y,he,fun _ _ => hy⟩
    obtain ⟨y,hy⟩ := E.localNorm_split v a b (z.val v)
    exact ⟨y,hy,fun _ hu => (u hu).elim⟩
  choose y hy hu using lift
  have fin : {v | y v ∉ E.upperUnit v}.Finite := by
    apply (hf.union hz).subset
    intro v hv
    by_contra hn
    exact hv (hu v (fun h => hn (Or.inl h)) (by by_contra h; exact hn (Or.inr h)))
  exact AddSubgroup.mem_sup.mpr ⟨p.val,p.property,z,⟨⟨y,fin⟩,Subtype.ext (funext hy)⟩,
    add_sub_cancel _ _⟩

private theorem reps {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    [Finite (A ⧸ H)] : ∃ s : Set A, s.Finite ∧ ∀ x : A, ∃ a ∈ s, x - a ∈ H := by
  choose f hf using QuotientAddGroup.mk'_surjective H
  refine ⟨Set.range f,Set.finite_range _,fun x => ⟨_,⟨(x : A ⧸ H),rfl⟩,?_⟩⟩
  rw [sub_eq_neg_add]
  exact QuotientAddGroup.eq.mp (hf _)

private theorem large (E : NormData) (h : E.nonsplit.Infinite)
    {A : Type} [AddCommGroup A] (H : AddSubgroup A) (v : A →+ Divisor E.Place)
    (hit : ∀ i, ∃ x, (v x).val i = 1)
    (dvd : ∀ x ∈ H, ∀ i, (E.residueDegree i : ℤ) ∣ (v x).val i) :
    Infinite (A ⧸ H) := by
  classical
  constructor
  intro hf
  obtain ⟨s,hs,ha⟩ := reps H
  have hs' := hs.biUnion (t := fun a => {i | (v a).val i ∉ (⊥ : AddSubgroup ℤ)})
    (fun a _ => (v a).property)
  apply h
  apply (E.ramified_finite.union hs').subset
  intro i hi
  rcases hi with hr|hne
  · exact Or.inl hr
  obtain ⟨x,hx⟩ := hit i
  obtain ⟨a,has,he⟩ := ha x
  right
  apply Set.mem_biUnion has
  intro hz
  change (v a).val i = 0 at hz
  have d := dvd _ he i
  rw [map_sub] at d
  change (E.residueDegree i : ℤ) ∣ (v x).val i - (v a).val i at d
  rw [hx,hz,sub_zero] at d
  exact hne (Int.ofNat_inj.mp (Int.eq_one_of_dvd_one (Int.natCast_nonneg _) d))

private theorem principalLarge (E : NormData) (P : E.Principal)
    [Finite P.ClassCokernel] [Infinite E.IdeleCokernel] :
    Infinite P.PrincipalCokernel := by
  constructor
  intro hf
  obtain ⟨s,hs,ha⟩ := reps (P.lower ⊔ E.ideleNorm.range)
  obtain ⟨t,ht,hb⟩ := reps P.principalNorm.range
  let q := QuotientAddGroup.mk' E.ideleNorm.range
  apply (Set.infinite_univ (α := E.IdeleCokernel))
  apply ((hs.prod ht).image (fun p => q (p.1 + p.2.val))).subset
  intro z _
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨a,ha',h⟩ := ha x
  obtain ⟨b,hb',_,⟨c,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨d,hd,u,hd'⟩ := hb ⟨b,hb'⟩
  have hu : E.ideleNorm u.val = b - d.val := congrArg Subtype.val hd'
  refine ⟨(a,d),⟨ha',hd⟩,?_⟩
  apply QuotientAddGroup.eq.mpr
  refine ⟨c + u.val,?_⟩
  rw [map_add,hu]
  have hc := eq_sub_of_add_eq' he
  rw [hc]
  abel
theorem verified :
    ∀ (G : Type) [Group G] [Finite G] [Nontrivial G]
      (E : NormData) (P : E.Principal)
      (M : G → E.Intermediate),
      Finite P.ClassCokernel →
      (∀ g : G, Nonempty ((M g).principal.ClassCokernel ≃ Subgroup.zpowers g)) →
      E.nonsplit.Infinite ∧ Infinite E.DivisorCokernel ∧
        Infinite E.IdeleCokernel ∧ Infinite P.PrincipalCokernel := by
  classical
  intro G _ _ _ E P M hf he
  have hin : E.nonsplit.Infinite := by
    intro fin
    obtain ⟨g,hg⟩ := exists_ne (1 : G)
    let D := M g
    have hd : D.extension.nonsplit.Finite :=
      (fin.preimage' (fun v _ => D.finite_fiber v)).subset D.nonsplit_below
    obtain ⟨e⟩ := he g
    have hz := collapse D.principal D.approximation D.open_norm hd
    let a : Subgroup.zpowers g := ⟨g,Subgroup.mem_zpowers g⟩
    exact hg (congrArg Subtype.val (e.symm.injective ((hz (e.symm a)).trans
      (hz (e.symm 1)).symm)))
  have hi : Infinite E.IdeleCokernel := by
    apply large E hin E.ideleNorm.range E.lowerDivisor
    · intro i
      obtain ⟨x,hx⟩ := E.lowerVal_surjective i 1
      let y : ∀ j, E.Lower j := Function.update 0 i x
      have hy : {j | y j ∉ E.lowerUnit j}.Finite := by
        apply (Set.finite_singleton i).subset
        intro j hj
        by_contra hn
        have ne : j ≠ i := hn
        exact hj (by simp [y,ne])
      exact ⟨⟨y,hy⟩,show E.lowerVal i (y i) = 1 by simp [y,hx]⟩
    · rintro _ ⟨x,rfl⟩ i
      exact ⟨_, E.norm_valuation i (x.val i)⟩
  refine ⟨hin,?_,hi,principalLarge E P⟩
  apply large E hin (divisorNorm E.residueDegree).range (AddMonoidHom.id _)
  · intro i
    let y : E.Place → ℤ := Function.update 0 i 1
    have hy : {j | y j ∉ (⊥ : AddSubgroup ℤ)}.Finite := by
      apply (Set.finite_singleton i).subset
      intro j hj
      by_contra hn
      have ne : j ≠ i := hn
      exact hj (by simp [y,ne])
    exact ⟨⟨y,hy⟩,show y i = 1 by simp [y]⟩
  · rintro _ ⟨x,rfl⟩ i
    exact ⟨x.val i,rfl⟩

#print axioms verified
end OMA.S_mo_507309

module

public import Concatenation.FirstOrder.Concatenation.F.Basic
public import Concatenation.FirstOrder.Concatenation.Semantics.Relativization
public import Concatenation.FirstOrder.Concatenation.TC.Empty
public import Concatenation.FirstOrder.LK.Interpretation.BiInterpretation
import OpenProblem

/-!
# Mutual interpretability of $\mathsf{F}$ and $\mathsf{TC}$

$\mathsf{F}$ interprets $\mathsf{TC}$ with the empty string on the hereditarily tame strings, and is
interpreted in it on the hereditarily radical strings; hence $\mathsf{F}$ is essentially
undecidable.
-/

@[expose] public section

namespace FFL.FirstOrder.Concatenation

open DirectTranslation

section

variable {V : Type*} [ConcatenationEmptyStructure V] {x y z w : V}

/--
`x` is tame: every suffix of a string that ends with `x` is comparable with `x`.
- [Hor11, §2, Theorem 2.12]
- [Gan09, §4, Lemma 8]
-/
def IsTame (x : V) : Prop := ∀ u y, u ++ x ◧ y → x ◧ y ∨ y ◧ x

/--
`x` is tame: every suffix of a string that ends with `x` is comparable with `x`.
- [Hor11, §2, Theorem 2.12]
- [Gan09, §4, Lemma 8]
-/
def isTame : Semisentence ℒ⌢ₑ 1 :=
  “x. ∀ u y, !isSuffix y (u ⌢ x) → !isSuffix y x ∨ !isSuffix x y”

instance isTame_defined : ℒ⌢ₑ-predicate[V] IsTame via isTame := ⟨fun v ↦ by simp [isTame, IsTame]⟩

instance isTame_definable : ℒ⌢ₑ-predicate[V] IsTame := isTame_defined.to_definable

/-- Every suffix of `x` is tame. -/
def IsHereditarilyTame (x : V) : Prop := ∀ y, x ◧ y → IsTame y

/-- Every suffix of `x` is tame. -/
def isHereditarilyTame : Semisentence ℒ⌢ₑ 1 := “x. ∀ y, !isSuffix y x → !isTame y”

instance isHereditarilyTame_defined : ℒ⌢ₑ-predicate[V] IsHereditarilyTame via isHereditarilyTame :=
  ⟨fun v ↦ by simp [isHereditarilyTame, IsHereditarilyTame]⟩

instance isHereditarilyTame_definable : ℒ⌢ₑ-predicate[V] IsHereditarilyTame :=
  isHereditarilyTame_defined.to_definable

lemma IsHereditarilyTame.isTame (hx : IsHereditarilyTame x) : IsTame x := hx x (IsSuffix.refl x)

end

namespace F

variable {V : Type*} [ConcatenationEmptyStructure V] [V↓[ℒ⌢ₑ] ⊧* 𝗙] {x y z w : V}

lemma isSuffix_iff : y ◧ x ↔ ∃ u, y = u ++ x := by
  constructor
  · rintro (rfl | h)
    · use ∅
      simp
    · exact h
  · exact Or.inr

lemma isSuffix_trans (hxy : z ◧ y) (hyx : y ◧ x) : z ◧ x := by
  obtain ⟨u, rfl⟩ := isSuffix_iff.mp hxy
  obtain ⟨v, rfl⟩ := isSuffix_iff.mp hyx
  simp [← F.append_assoc]

@[simp]
lemma isSuffix_empty (x : V) : x ◧ ∅ := isSuffix_iff.mpr ⟨x, by simp⟩

lemma isSuffix_append_right_iff : y ++ z ◧ x ++ z ↔ y ◧ x := by
  simp only [isSuffix_iff, ← F.append_assoc]
  exact exists_congr fun u ↦ ⟨F.append_right_cancel, congrArg (· ++ z)⟩

lemma isTame_empty : IsTame (∅ : V) := fun _ y _ ↦ Or.inr <| isSuffix_empty y

lemma isTame_of_isAtom (hx : IsAtom x) : IsTame x := by
  intro u y h
  rcases eq_empty_or_exists_eq_append y with rfl | ⟨v, c, hc, rfl⟩
  · simp
  · obtain ⟨w, hw⟩ := isSuffix_iff.mp h
    obtain rfl : x = c := (eq_of_append_eq_append hx hc <| hw.trans (F.append_assoc ..).symm).2
    simp

/--
The concatenation of tame strings is tame.
- [Gan09, §4, Lemma 8]
-/
lemma isTame_append (hx : IsTame x) (hy : IsTame y) : IsTame (x ++ y) := by
  intro u z hz
  rw [← F.append_assoc] at hz
  rcases hy (u ++ x) z hz with h | h
  · exact Or.inl <| isSuffix_trans (isSuffix_append x y) h
  · obtain ⟨v, rfl⟩ := isSuffix_iff.mp h
    simpa only [isSuffix_append_right_iff] using hx u v (isSuffix_append_right_iff.mp hz)

lemma isHereditarilyTame_of_isSuffix (hx : IsHereditarilyTame x) (h : x ◧ y) :
    IsHereditarilyTame y := fun z hz ↦ hx z <| isSuffix_trans h hz

lemma isHereditarilyTame_empty : IsHereditarilyTame (∅ : V) := by
  intro y hy
  obtain ⟨u, hu⟩ := isSuffix_iff.mp hy
  simpa [eq_empty_of_append_eq_empty hu.symm] using isTame_empty

lemma isHereditarilyTame_of_isAtom (hx : IsAtom x) : IsHereditarilyTame x := by
  intro y hy
  obtain ⟨u, rfl⟩ := isSuffix_iff.mp hy
  rcases eq_empty_of_append_isAtom hx with rfl | rfl
  · simpa using isTame_of_isAtom hx
  · exact isTame_empty

lemma isHereditarilyTame_append (hx : IsHereditarilyTame x) (hy : IsHereditarilyTame y) :
    IsHereditarilyTame (x ++ y) := by
  intro z hz
  rcases hy.isTame x z hz with h | h
  · exact hy z h
  · obtain ⟨v, rfl⟩ := isSuffix_iff.mp h
    exact isTame_append (hx v <| isSuffix_append_right_iff.mp hz) hy.isTame

lemma isConcatenationClosed_isHereditarilyTame :
    IsConcatenationClosed fun x : V ↦ V ⊧/![x] isHereditarilyTame where
  zero := by simpa using isHereditarilyTame_of_isAtom isAtom_zero
  one := by simpa using isHereditarilyTame_of_isAtom isAtom_one
  empty := by simpa using isHereditarilyTame_empty
  append hx hy := by simpa using isHereditarilyTame_append (by simpa using hx) (by simpa using hy)

/--
Editor axiom for tame strings.
- [Gan09, §4, Lemma 8]
-/
lemma exists_of_append_eq_append (hy : IsTame y) (h : x ++ y = z ++ w) :
    ∃ u, (x ++ u = z ∧ y = u ++ w) ∨ (x = z ++ u ∧ u ++ y = w) := by
  rcases hy x w <| isSuffix_iff.mpr ⟨z, h⟩ with h' | h' <;>
    obtain ⟨u, rfl⟩ := isSuffix_iff.mp h' <;> use u
  · exact Or.inl ⟨F.append_right_cancel <| by rw [F.append_assoc, h], rfl⟩
  · exact Or.inr ⟨F.append_right_cancel <| by rw [F.append_assoc, h], rfl⟩

end F

/--
The translation of $\mathsf{TC}$ with the empty string into $\mathsf{F}$, relativized to the
hereditarily tame strings.
- [Gan09, §4, Lemma 8]
-/
abbrev tameTranslation : DirectTranslation 𝗙 ℒ⌢ₑ :=
  relativization 𝗙 isHereditarilyTame fun _ _ _ ↦ F.isConcatenationClosed_isHereditarilyTame

/--
The hereditarily tame strings of a model of $\mathsf{F}$ form a model of $\mathsf{TC}$ with the
empty string.
- [Gan09, §4, Lemma 8]
-/
instance {V : Type} [ConcatenationEmptyStructure V] [V↓[ℒ⌢ₑ] ⊧* 𝗙] :
    (tameTranslation.Model V)↓[ℒ⌢ₑ] ⊧* 𝗧𝗖ₑ := by
  rw [relativization.struc_eq]
  let := relativization.concatenationEmptyStructure 𝗙 isHereditarilyTame
    (fun _ _ _ ↦ F.isConcatenationClosed_isHereditarilyTame) (V := V)
  constructor
  intro σ hσ
  cases hσ
  case equal hφ => exact models_theory_iff.mp inferInstance _ hφ
  case editor =>
    simpa [models_iff, Model.forall_iff, Model.exists_iff] using
      fun (x : V) (hx : IsHereditarilyTame x) (y : V) (hy : IsHereditarilyTame y) (z : V)
        (hz : IsHereditarilyTame z) (w : V) (_ : IsHereditarilyTame w) (h : x ++ y = z ++ w) ↦
      match F.exists_of_append_eq_append hy.isTame h with
      | ⟨u, .inl h'⟩ => ⟨u, F.isHereditarilyTame_of_isSuffix hz <| by simp [← h'.1], .inl h'⟩
      | ⟨u, .inr h'⟩ => ⟨u, F.isHereditarilyTame_of_isSuffix hx <| by simp [h'.1], .inr h'⟩
  case zeroAtom =>
    simpa [models_iff, Model.forall_iff] using fun (x : V) (_ : IsHereditarilyTame x) (y : V)
      (_ : IsHereditarilyTame y) (h : x ++ y = 0) ↦ F.eq_empty_of_append_isAtom (by simp [h])
  case oneAtom =>
    simpa [models_iff, Model.forall_iff] using fun (x : V) (_ : IsHereditarilyTame x) (y : V)
      (_ : IsHereditarilyTame y) (h : x ++ y = 1) ↦ F.eq_empty_of_append_isAtom (by simp [h])
  all_goals simp [models_iff, Model.forall_iff, F.append_assoc, F.isAtom_ne_empty]

/--
$\mathsf{F}$ interprets $\mathsf{TC}$ with the empty string on the hereditarily tame strings.
- [Gan09, §4, Lemma 8]
- [Hor11, §2, Theorem 2.12]
-/
def F.interpretsTCEmpty : 𝗙 ⊳! 𝗧𝗖ₑ where
  trln := tameTranslation
  interpret_theory _ hφ := completeEmpty.{0} _ _ fun _ _ _ ↦
    DirectTranslation.models_translate_of_mem hφ

instance : 𝗙 ⊳ 𝗧𝗖ₑ := ⟨F.interpretsTCEmpty⟩

/--
`x` can be cancelled on both sides.
- [Hor11, §2, Theorem 2.12]
-/
structure IsRadical {V : Type*} [Append V] (x : V) : Prop where
  right {y z : V} : y ++ x = z ++ x → y = z
  left {y z : V} : x ++ y = x ++ z → y = z

section

variable {V : Type*} [ConcatenationEmptyStructure V] {x : V}

/--
`x` can be cancelled on both sides.
- [Hor11, §2, Theorem 2.12]
-/
def isRadical : Semisentence ℒ⌢ₑ 1 :=
  “x. (∀ y z, y ⌢ x = z ⌢ x → y = z) ∧ (∀ y z, x ⌢ y = x ⌢ z → y = z)”

instance isRadical_defined : ℒ⌢ₑ-predicate[V] IsRadical via isRadical := .mk fun v ↦ by
  suffices ((∀ y z, y ++ v 0 = z ++ v 0 → y = z) ∧ ∀ y z, v 0 ++ y = v 0 ++ z → y = z) ↔
      IsRadical (v 0) by simpa [isRadical]
  exact ⟨fun h ↦ ⟨h.1 _ _, h.2 _ _⟩, fun h ↦ ⟨fun _ _ ↦ h.right, fun _ _ ↦ h.left⟩⟩

instance isRadical_definable : ℒ⌢ₑ-predicate[V] IsRadical := isRadical_defined.to_definable

/--
`x` is empty or ends with a letter.
- [Hor11, §2, Theorem 2.12]
-/
def IsEmptyOrAppendAtom (x : V) : Prop := x = ∅ ∨ ∃ u, x = u ++ 0 ∨ x = u ++ 1

/--
`x` is empty or ends with a letter.
- [Hor11, §2, Theorem 2.12]
-/
def isEmptyOrAppendAtom : Semisentence ℒ⌢ₑ 1 :=
  “x. x = ⋆ ∨ ∃ u, x = u ⌢ !!(op(0).const) ∨ x = u ⌢ !!(op(1).const)”

instance isEmptyOrAppendAtom_defined :
    ℒ⌢ₑ-predicate[V] IsEmptyOrAppendAtom via isEmptyOrAppendAtom :=
  ⟨fun v ↦ by simp [isEmptyOrAppendAtom, IsEmptyOrAppendAtom]⟩

instance isEmptyOrAppendAtom_definable : ℒ⌢ₑ-predicate[V] IsEmptyOrAppendAtom :=
  isEmptyOrAppendAtom_defined.to_definable

/-- Every prefix of `x` is radical, and empty or ends with a letter. -/
def IsHereditarilyRadical (x : V) : Prop :=
  ∀ y z, x = y ++ z → IsRadical y ∧ IsEmptyOrAppendAtom y

/-- Every prefix of `x` is radical, and empty or ends with a letter. -/
def isHereditarilyRadical : Semisentence ℒ⌢ₑ 1 :=
  “x. ∀ y z, x = y ⌢ z → !isRadical y ∧ !isEmptyOrAppendAtom y”

instance isHereditarilyRadical_defined :
    ℒ⌢ₑ-predicate[V] IsHereditarilyRadical via isHereditarilyRadical :=
  ⟨fun v ↦ by simp [isHereditarilyRadical, IsHereditarilyRadical]⟩

instance isHereditarilyRadical_definable : ℒ⌢ₑ-predicate[V] IsHereditarilyRadical :=
  isHereditarilyRadical_defined.to_definable

end

namespace TCEmpty

variable {V : Type*} [ConcatenationEmptyStructure V] [V↓[ℒ⌢ₑ] ⊧* 𝗧𝗖ₑ] {x y z : V}

lemma isRadical_empty : IsRadical (∅ : V) where
  right := by simp
  left := by simp

lemma isRadical_of_isAtom (hx : IsAtom x) : IsRadical x where
  right h := by
    obtain ⟨u, ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩ := editor h
    · simp [eq_empty_of_append_eq_right hx h'.symm]
    · simp [eq_empty_of_append_eq_right hx h']
  left h := by
    obtain ⟨u, ⟨h', rfl⟩ | ⟨h', rfl⟩⟩ := editor h
    · simp [eq_empty_of_append_eq_left hx h']
    · simp [eq_empty_of_append_eq_left hx h'.symm]

lemma isRadical_append (hx : IsRadical x) (hy : IsRadical y) : IsRadical (x ++ y) where
  right h := hx.right <| hy.right <| by simpa [TCEmpty.append_assoc] using h
  left h := hy.left <| hx.left <| by simpa [TCEmpty.append_assoc] using h

lemma isEmptyOrAppendAtom_of_isAtom (hx : IsAtom x) : IsEmptyOrAppendAtom x := by
  right
  use ∅
  simpa [IsAtom] using hx

lemma isEmptyOrAppendAtom_append (hx : IsEmptyOrAppendAtom x) (hy : IsEmptyOrAppendAtom y) :
    IsEmptyOrAppendAtom (x ++ y) := by
  rcases hy with rfl | ⟨u, rfl | rfl⟩
  · simpa using hx
  all_goals exact Or.inr ⟨x ++ u, by simp [TCEmpty.append_assoc]⟩

lemma isHereditarilyRadical_left (h : IsHereditarilyRadical (x ++ y)) : IsHereditarilyRadical x :=
  fun z w hw ↦ h z (w ++ y) <| by rw [hw, TCEmpty.append_assoc]

lemma _root_.FFL.FirstOrder.Concatenation.IsHereditarilyRadical.isRadical
    (hx : IsHereditarilyRadical x) : IsRadical x := (hx x ∅ <| by simp).1

lemma _root_.FFL.FirstOrder.Concatenation.IsHereditarilyRadical.isEmptyOrAppendAtom
    (hx : IsHereditarilyRadical x) : IsEmptyOrAppendAtom x := (hx x ∅ <| by simp).2

lemma isHereditarilyRadical_empty : IsHereditarilyRadical (∅ : V) := by
  intro y z h
  obtain ⟨rfl, -⟩ := eq_empty_of_append_eq_empty h.symm
  exact ⟨isRadical_empty, Or.inl rfl⟩

lemma isHereditarilyRadical_of_isAtom (hx : IsAtom x) : IsHereditarilyRadical x := by
  rintro y z rfl
  rcases eq_empty_of_append_isAtom hx with rfl | rfl
  · exact ⟨isRadical_empty, Or.inl rfl⟩
  · rw [append_empty] at hx
    exact ⟨isRadical_of_isAtom hx, isEmptyOrAppendAtom_of_isAtom hx⟩

lemma isHereditarilyRadical_append (hx : IsHereditarilyRadical x) (hy : IsHereditarilyRadical y) :
    IsHereditarilyRadical (x ++ y) := by
  intro z w h
  obtain ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, -⟩⟩ := editor h
  · have hu := isHereditarilyRadical_left hy
    exact ⟨isRadical_append hx.isRadical hu.isRadical,
      isEmptyOrAppendAtom_append hx.isEmptyOrAppendAtom hu.isEmptyOrAppendAtom⟩
  · have hz := isHereditarilyRadical_left hx
    exact ⟨hz.isRadical, hz.isEmptyOrAppendAtom⟩

lemma isConcatenationClosed_isHereditarilyRadical :
    IsConcatenationClosed fun x : V ↦ V ⊧/![x] isHereditarilyRadical where
  zero := by simpa using isHereditarilyRadical_of_isAtom isAtom_zero
  one := by simpa using isHereditarilyRadical_of_isAtom isAtom_one
  empty := by simpa using isHereditarilyRadical_empty
  append hx hy := by
    simpa using isHereditarilyRadical_append (by simpa using hx) (by simpa using hy)

end TCEmpty

/--
The translation of $\mathsf{F}$ into $\mathsf{TC}$ with the empty string, relativized to the
hereditarily radical strings.
- [Hor11, §2, Theorem 2.12]
-/
abbrev radicalTranslation : DirectTranslation 𝗧𝗖ₑ ℒ⌢ₑ :=
  relativization 𝗧𝗖ₑ isHereditarilyRadical
    fun _ _ _ ↦ TCEmpty.isConcatenationClosed_isHereditarilyRadical

/--
The hereditarily radical strings of a model of $\mathsf{TC}$ with the empty string form a model of
$\mathsf{F}$.
- [Hor11, §2, Theorem 2.12]
-/
instance {V : Type} [ConcatenationEmptyStructure V] [V↓[ℒ⌢ₑ] ⊧* 𝗧𝗖ₑ] :
    (radicalTranslation.Model V)↓[ℒ⌢ₑ] ⊧* 𝗙 := by
  rw [relativization.struc_eq]
  let := relativization.concatenationEmptyStructure 𝗧𝗖ₑ isHereditarilyRadical
    (fun _ _ _ ↦ TCEmpty.isConcatenationClosed_isHereditarilyRadical) (V := V)
  constructor
  intro σ hσ
  cases hσ
  case equal hφ => exact models_theory_iff.mp inferInstance _ hφ
  case cancelRight =>
    simpa [models_iff, Model.forall_iff] using fun (x : V) (_ : IsHereditarilyRadical x) (y : V)
      (_ : IsHereditarilyRadical y) (z : V) (hz : IsHereditarilyRadical z) ↦
      hz.isRadical.right (y := x) (z := y)
  case cancelLeft =>
    simpa [models_iff, Model.forall_iff] using fun (x : V) (_ : IsHereditarilyRadical x) (y : V)
      (_ : IsHereditarilyRadical y) (z : V) (hz : IsHereditarilyRadical z) ↦
      hz.isRadical.left (y := x) (z := y)
  case emptyOrConcatLetter =>
    simpa [models_iff, Model.forall_iff, Model.exists_iff] using
      fun (x : V) (hx : IsHereditarilyRadical x) (hx' : x ≠ ∅) ↦
      match hx.isEmptyOrAppendAtom with
      | .inl h => (hx' h).elim
      | .inr ⟨u, .inl h⟩ => ⟨u, TCEmpty.isHereditarilyRadical_left (h ▸ hx), .inl h⟩
      | .inr ⟨u, .inr h⟩ => ⟨u, TCEmpty.isHereditarilyRadical_left (h ▸ hx), .inr h⟩
  all_goals simp [models_iff, Model.forall_iff, TCEmpty.append_assoc,
    TCEmpty.append_zero_ne_append_one]

/--
$\mathsf{TC}$ with the empty string interprets $\mathsf{F}$ on the hereditarily radical strings.
- [Hor11, §2, Theorem 2.12]
-/
def TCEmpty.interpretsF : 𝗧𝗖ₑ ⊳! 𝗙 where
  trln := radicalTranslation
  interpret_theory _ hφ := completeEmpty.{0} _ _ fun _ _ _ ↦
    DirectTranslation.models_translate_of_mem hφ

instance : 𝗧𝗖ₑ ⊳ 𝗙 := ⟨TCEmpty.interpretsF⟩

/--
$\mathsf{F}$ interprets $\mathsf{TC}$.
- [Gan09, §4, Lemma 8]
- [Hor11, §2, Theorem 2.12]
-/
def F.interpretsTC : 𝗙 ⊳! 𝗧𝗖 := TCEmpty.interpretsTC.comp F.interpretsTCEmpty

instance : 𝗙 ⊳ 𝗧𝗖 := ⟨F.interpretsTC⟩

/--
$\mathsf{TC}$ interprets $\mathsf{F}$.
- [Hor11, §2, Theorem 2.12]
-/
def TC.interpretsF : 𝗧𝗖 ⊳! 𝗙 := TCEmpty.interpretsF.comp TC.interpretsTCEmpty

instance : 𝗧𝗖 ⊳ 𝗙 := ⟨TC.interpretsF⟩

/--
$\mathsf{F}$ and $\mathsf{TC}$ with the empty string are mutually interpretable.
- [Hor11, §2, Theorem 2.12]
-/
instance : 𝗙 ⋈ 𝗧𝗖ₑ := ⟨⟨F.interpretsTCEmpty, TCEmpty.interpretsF⟩⟩

/--
$\mathsf{F}$ and $\mathsf{TC}$ are mutually interpretable.
- [Hor11, §2, Theorem 2.12]
- [Gan09, §4, Theorem 6]
-/
instance : 𝗙 ⋈ 𝗧𝗖 := ⟨⟨F.interpretsTC, TC.interpretsF⟩⟩

instance : Entailment.Consistent 𝗙 := TC.interpretsF.consistent

/--
$\mathsf{F}$ is essentially undecidable.
- [Hor11, §2, Theorem 2.12]
- [Gan09, §4]
-/
instance : Entailment.EssentiallyUndecidable 𝗙 :=
  F.interpretsTC.essentiallyUndecidable

/--
Are $\mathsf{F}$ and $\mathsf{TC}$,
which are mutually interpretable by the cited theorem, bi-interpretable?
- [Hor11, §2, Theorem 2.12]
- [Gan09, §4, Theorem 6]
-/
open_problem F_biInterpretable_TC := Nonempty (BiInterpretation 𝗙 𝗧𝗖)

/--
Are $\mathsf{F}$ and $\mathsf{TC}$,
which are mutually interpretable by the cited theorem, definitionally equivalent?
- [Hor11, §2, Theorem 2.12]
- [Gan09, §4, Theorem 6]
-/
open_problem F_definitionallyEquivalent_TC := Nonempty (DefinitionalEquivalence 𝗙 𝗧𝗖)

end FFL.FirstOrder.Concatenation

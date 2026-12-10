import Mathlib

open scoped BigOperators TensorProduct

abbrev BurmesterKuhnAri.Word := FreeMonoid ℕ
abbrev BurmesterKuhnAri.H := MonoidAlgebra ℚ BurmesterKuhnAri.Word

open BurmesterKuhnAri

noncomputable def BurmesterKuhnAri.wordBasis : Module.Basis Word ℚ H :=
  MonoidAlgebra.basis Word ℚ

noncomputable def BurmesterKuhnAri.letter (s : ℕ) : H :=
  wordBasis (FreeMonoid.of s)

def BurmesterKuhnAri.level (k : ℕ) (w : Word) : ℕ :=
  w.countP' (· ≠ k)

/-- The binomial factors of Definition 4.2, including the zero index. -/
def BurmesterKuhnAri.beta : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | a + 1, l + 1 => a.choose l

noncomputable def BurmesterKuhnAri.lowerIndices (A : Word) :
    Finset (Fin A.toList.length → ℕ) :=
  Fintype.piFinset fun i => Finset.range (A.toList.get i + 1)

noncomputable def BurmesterKuhnAri.multiplicity (A : Word) (l : Fin A.toList.length → ℕ) : ℚ :=
  (-1) ^ ((∑ i, A.toList.get i) + ∑ i, l i) *
    ∏ i, (beta (A.toList.get i) (l i) : ℚ)

noncomputable def BurmesterKuhnAri.commutator (p q : H) : H :=
  p * q - q * p

noncomputable def BurmesterKuhnAri.nestedBracket (p : H) : List ℕ → H
  | [] => p
  | l :: ls => BurmesterKuhnAri.nestedBracket (commutator p (letter l)) ls

/-- The enveloping ari action on a generator from the proof of Proposition 4.19. -/
noncomputable def BurmesterKuhnAri.letterAction (A : Word) (s : ℕ) : H := by
  classical
  exact if A = 1 then letter s else if s = 0 then 0 else
    ∑ l ∈ lowerIndices A, multiplicity A l •
      nestedBracket (letter (s + ∑ i, (A.toList.get i - l i))) (List.ofFn l)

/-- Place each input letter into a single slot and extend by multiplication. -/
noncomputable def BurmesterKuhnAri.primitiveUnshuffle (n : ℕ) :
    Word →* MonoidAlgebra ℚ (Fin n → Word) :=
  FreeMonoid.lift fun a => ∑ j : Fin n,
    MonoidAlgebra.single (Function.update (fun _ => 1) j (FreeMonoid.of a)) 1

noncomputable def BurmesterKuhnAri.orderedTerm
    (B : Word) (S : Fin (B.toList.length + 1) → Word) : H :=
  wordBasis (S 0) *
    (List.ofFn fun j : Fin B.toList.length => letterAction (S j.succ) (B.toList.get j)).prod

/-- The Grossman–Larson product for the ari action, using Proposition 2.1. -/
noncomputable def BurmesterKuhnAri.star : H →ₗ[ℚ] H →ₗ[ℚ] H :=
  wordBasis.constr ℚ fun A => wordBasis.constr ℚ fun B =>
    ((MonoidAlgebra.basis (Fin (B.toList.length + 1) → Word) ℚ).constr ℚ (orderedTerm B))
      (primitiveUnshuffle (B.toList.length + 1) A)

noncomputable def BurmesterKuhnAri.tensorBasis :
    Module.Basis (Word × Word) ℚ (H ⊗[ℚ] H) :=
  wordBasis.tensorProduct wordBasis

noncomputable def BurmesterKuhnAri.pairing : H →ₗ[ℚ] H →ₗ[ℚ] ℚ :=
  wordBasis.constr ℚ fun A =>
    (Finsupp.lapply A).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

noncomputable def BurmesterKuhnAri.filtration (k r : ℕ) : Submodule ℚ H :=
  Submodule.span ℚ (wordBasis '' {w | level k w ≤ r})

noncomputable def BurmesterKuhnAri.rightFiltrationImage
    (k r : ℕ) : Submodule ℚ (H ⊗[ℚ] H) :=
  LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[ℚ] H) (filtration k r).subtype)

/-- Conjecture 4.29 with the coproduct specified by its ordinary transpose coefficients. -/
def wishpool_target_prop : Prop :=
  ∃ D : H →ₗ[ℚ] H ⊗[ℚ] H,
    (∀ (P : H) (A B : Word),
      tensorBasis.repr (D P) (A, B) = pairing P (star (wordBasis A) (wordBasis B))) ∧
    ∀ (k r : ℕ) (P : H), P ∈ filtration k r → D P ∈ rightFiltrationImage k r

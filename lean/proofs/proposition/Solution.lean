-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S1.Words.PostLie.AriCoproductFiltration

open scoped BigOperators TensorProduct

private theorem beta_bridge (a l : ℕ) :
    BurmesterKuhnAri.beta a l = D5.S1.Words.PostLie.AriWordOperations.beta a l := by
  rcases a with _ | a <;> rcases l with _ | l <;> rfl

private theorem nestedBracket_bridge (p : BurmesterKuhnAri.H) (ls : List ℕ) :
    BurmesterKuhnAri.nestedBracket p ls =
      D5.S1.Words.PostLie.AriWordOperations.nestedBracket p ls := by
  induction ls generalizing p with
  | nil =>
    rw [BurmesterKuhnAri.nestedBracket, D5.S1.Words.PostLie.AriWordOperations.nestedBracket]
  | cons l ls ih =>
    rw [BurmesterKuhnAri.nestedBracket, D5.S1.Words.PostLie.AriWordOperations.nestedBracket, ih]
    rfl

private theorem multiplicity_bridge :
    BurmesterKuhnAri.multiplicity = D5.S1.Words.PostLie.AriWordOperations.multiplicity := by
  funext A l
  unfold BurmesterKuhnAri.multiplicity D5.S1.Words.PostLie.AriWordOperations.multiplicity
  simp only [beta_bridge]

private theorem letterAction_bridge :
    BurmesterKuhnAri.letterAction = D5.S1.Words.PostLie.AriWordOperations.letterAction := by
  funext A s
  unfold BurmesterKuhnAri.letterAction D5.S1.Words.PostLie.AriWordOperations.letterAction
  simp only [nestedBracket_bridge, multiplicity_bridge]
  rfl

private theorem orderedTerm_bridge :
    BurmesterKuhnAri.orderedTerm = D5.S1.Words.PostLie.AriWordProduct.orderedTerm := by
  funext B S
  unfold BurmesterKuhnAri.orderedTerm D5.S1.Words.PostLie.AriWordProduct.orderedTerm
  rw [letterAction_bridge]
  rfl

private theorem star_bridge :
    BurmesterKuhnAri.star = D5.S1.Words.PostLie.AriWordProduct.star := by
  unfold BurmesterKuhnAri.star D5.S1.Words.PostLie.AriWordProduct.star
  rw [orderedTerm_bridge]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨D5.S1.Words.PostLie.AriCoproductFiltration.delta, ?_, ?_⟩
  · intro P A B
    rw [star_bridge]
    exact D5.S1.Words.PostLie.AriCoproductFiltration.delta_coefficient P A B
  · exact D5.S1.Words.PostLie.AriCoproductFiltration.result

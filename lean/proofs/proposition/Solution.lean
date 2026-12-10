-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S1.Words.PostLie.AriCoproductFiltration

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨D5.S1.Words.PostLie.AriCoproductFiltration.delta, ?_, ?_⟩
  · exact D5.S1.Words.PostLie.AriCoproductFiltration.delta_coefficient
  · exact D5.S1.Words.PostLie.AriCoproductFiltration.result

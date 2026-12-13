import Target
import Erdos1075.Main

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨c, hc, step⟩ := h 5 (by decide)
  obtain ⟨ε, hε, counter⟩ := Erdos1075.erdos1075_counterexamples 5 (by decide) c hc
  obtain ⟨m, hm, N, hN⟩ := step ε hε
  obtain ⟨start, hstart⟩ := hm 1
  obtain ⟨n, hn, H, hdense, hsmall⟩ := counter (max start N)
  obtain ⟨S, hcard, hgrow⟩ :=
    hN n ((le_max_right start N).trans hn) H.edges H.uniform hdense
  have hpos : 0 < S.card := by
    rw [hcard]
    exact hstart n ((le_max_left start N).trans hn)
  exact (not_le_of_gt (hsmall S (Finset.card_pos.mp hpos))) hgrow

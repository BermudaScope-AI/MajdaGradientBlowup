import V10.PaperSP

/-! An interface test, not a disproof of Sobolev well-posedness. To pass this test the
designated manuscript proof must have no uninstantiated local-solution hypothesis. -/

example : V10.Theorem31 := V10.PaperRoute.theorem31_from_local

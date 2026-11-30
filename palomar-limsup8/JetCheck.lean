module

public import CertSum2_0

@[expose] public section

namespace ETJets
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem certificate_negative : rowUpper entryBound row120 < 0 := by decide +kernel

theorem noFiniteModel : ¬Nonempty FiniteModel := by
  rintro ⟨M⟩
  have hp := pos120 M
  have hu := valRow_le M.x row120 M.constant M.bound
  have hn : ((rowUpper entryBound row120 : Int) : ℝ) < 0 := by exact_mod_cast certificate_negative
  exact (not_lt_of_ge hp) (hu.trans_lt hn)

#print axioms noFiniteModel

end ETJets

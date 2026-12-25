module

public import PresencisProofs.Erdos811Cliques.Blowup9CertDefs

@[expose] public section

namespace Erdos811

lemma searchQ9For_2a : searchQ9ForRange 2 3 9 = false := by decide
lemma searchQ9For_2b : searchQ9ForRange 2 12 9 = false := by decide
lemma searchQ9For_2c : searchQ9ForRange 2 21 9 = false := by decide

lemma searchQ9For_2 : searchQ9For 2 = false := by
  change searchQ9ForRange 2 3 (9 + (9 + 9)) = false
  rw [searchQ9ForRange_add, searchQ9ForRange_add, searchQ9For_2a, searchQ9For_2b, searchQ9For_2c]
  rfl

end Erdos811

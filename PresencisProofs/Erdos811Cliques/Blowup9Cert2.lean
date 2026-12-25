module

public import PresencisProofs.Erdos811Cliques.Blowup9CertDefs

@[expose] public section

namespace Erdos811

lemma searchQ9For_3 : searchQ9For 3 = false := by decide
lemma searchQ9For_4 : searchQ9For 4 = false := by decide
lemma searchQ9For_5 : searchQ9For 5 = false := by decide

end Erdos811

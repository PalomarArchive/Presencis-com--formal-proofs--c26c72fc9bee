module

public import PresencisProofs.Erdos811Cliques.Blowup9Cert1
public import PresencisProofs.Erdos811Cliques.Blowup9Cert2
public import PresencisProofs.Erdos811Cliques.Blowup9Cert3
public import PresencisProofs.Erdos811Cliques.Blowup9Cert4

@[expose] public section

/-!
# Erdős Problem 811: Combined `q = 9` Pure-Kernel Certificate (`Blowup9Cert`)
-/

namespace Erdos811

lemma searchQ9For_false (a : ℕ) (h1 : 2 ≤ a) (h2 : a ≤ 15) : searchQ9For a = false := by
  interval_cases a
  · exact searchQ9For_2
  · exact searchQ9For_3
  · exact searchQ9For_4
  · exact searchQ9For_5
  · exact searchQ9For_6
  · exact searchQ9For_7
  · exact searchQ9For_8
  · exact searchQ9For_9
  · exact searchQ9For_10
  · exact searchQ9For_11
  · exact searchQ9For_12
  · exact searchQ9For_13
  · exact searchQ9For_14
  · exact searchQ9For_15

end Erdos811

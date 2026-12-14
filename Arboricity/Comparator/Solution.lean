module

public import Arboricity.Statement.Main
import Arboricity.Full.Assembly

/-!
# Constructive arboricity in almost-linear time: solution

This file proves **Theorem 1** (`Arboricity.theorem_1 : ArboricityStatement`) and **Theorem 2**
(`Arboricity.theorem_2 : PartitionStatement`) of I. Gholami, M. T. Hajiaghayi, M. JafariRaviz,
A. Kaviani, S. Mohammadkhani and A. Shahrezaei, *Constructive Arboricity in Almost-Linear Time*,
instantiating the assembled deterministic word-RAM algorithms from
`Arboricity/Full/Assembly.lean`.
-/

public section

namespace Arboricity

/-- **Theorem 1** (Exact arboricity). -/
theorem theorem_1 : ArboricityStatement :=
  Full.theorem_1_full

/-- **Theorem 2** (Partition into `k` forests). -/
theorem theorem_2 : PartitionStatement :=
  Full.theorem_2_full

end Arboricity

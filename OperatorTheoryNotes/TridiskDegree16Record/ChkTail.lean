import OperatorTheoryNotes.TridiskDegree16Record.Lits

/-!
# Degree-16 tridisc record: kernel checks (Tail)
-/

namespace OperatorTheoryNotes
namespace TridiskDegree16Record

open GaussianIntTridiskCertificate

set_option maxRecDepth 100000 in
theorem tail_ok : cert.tailOK ereLit eimLit betaLit rreLit rimLit = true := by
  decide +kernel

end TridiskDegree16Record
end OperatorTheoryNotes

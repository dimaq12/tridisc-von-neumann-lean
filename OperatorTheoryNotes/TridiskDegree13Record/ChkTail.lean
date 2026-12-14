import OperatorTheoryNotes.TridiskDegree13Record.Lits

/-!
# Degree-13 tridisc record: kernel checks (Tail)
-/

namespace OperatorTheoryNotes
namespace TridiskDegree13Record

open GaussianIntTridiskCertificate

set_option maxRecDepth 100000 in
theorem tail_ok : cert.tailOK ereLit eimLit betaLit rreLit rimLit = true := by
  decide +kernel

end TridiskDegree13Record
end OperatorTheoryNotes

import OperatorTheoryNotes.TridiskDegree13Record.Data

/-!
# Degree-13 tridisc record: kernel checks (Ops)
-/

namespace OperatorTheoryNotes
namespace TridiskDegree13Record

open GaussianIntTridiskCertificate

theorem shape : cert.Shape := by
  refine ⟨?_, colShape_map_decodeCol 13 pbase poff rawAll (by decide +kernel)⟩
  obtain ⟨h1, h2⟩ := shape_flatCol 13 pbase poff 0 qrePacked (by norm_num)
  obtain ⟨h3, h4⟩ := shape_flatCol 13 pbase poff 0 qimPacked (by norm_num)
  exact ⟨h1, h3, h2, h4⟩

set_option maxRecDepth 100000 in
theorem scalar_ok : cert.ScalarOK := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem comm_ok : cert.CommOK := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem contr_ok : cert.ContrOK := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ratio_ok : cert.RatioOK 13837 10000 := by
  decide +kernel

end TridiskDegree13Record
end OperatorTheoryNotes

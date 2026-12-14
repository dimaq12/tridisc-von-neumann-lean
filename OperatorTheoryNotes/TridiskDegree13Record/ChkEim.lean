import OperatorTheoryNotes.TridiskDegree13Record.Sos0
import OperatorTheoryNotes.TridiskDegree13Record.Sos1
import OperatorTheoryNotes.TridiskDegree13Record.Sos2
import OperatorTheoryNotes.TridiskDegree13Record.Sos3
import OperatorTheoryNotes.TridiskDegree13Record.Sos4
import OperatorTheoryNotes.TridiskDegree13Record.Sos5
import OperatorTheoryNotes.TridiskDegree13Record.Sos6
import OperatorTheoryNotes.TridiskDegree13Record.Lits

/-!
# Degree-13 tridisc record: kernel checks (Eim)
-/

namespace OperatorTheoryNotes
namespace TridiskDegree13Record

open GaussianIntTridiskCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem eim_eq : cert.eimZ = eimLit := by
  have hcols : cert.cols = rawAll.map (decodeCol 13 pbase poff) := rfl
  rw [SosCert.eimZ, hcols, show cert.x = kron from rfl]
  simp only [rawAll_map, colsImZ_append, colsIm0, colsIm1, colsIm2, colsIm3, colsIm4, colsIm5, colsIm6, colsIm7, colsIm8, colsIm9, colsIm10, colsIm11, colsIm12, colsIm13, colsIm14, colsIm15, colsIm16, colsIm17, colsIm18, colsIm19, colsIm20, colsIm21, colsIm22, colsIm23, colsIm24, colsIm25, colsIm26, colsIm27, colsIm28, colsIm29, colsIm30, colsIm31, colsIm32, colsIm33, colsIm34, colsIm35, colsIm36, colsIm37, colsIm38, colsIm39, colsIm40, colsIm41, colsIm42, colsIm43, colsIm44, colsIm45, colsIm46, colsIm47, colsIm48, colsIm49, colsIm50, colsIm51, colsIm52, colsIm53, colsIm54, colsIm55, colsIm56, colsIm57, colsIm58, colsIm59, colsIm60, colsIm61, colsIm62, colsIm63, colsIm64, colsIm65, colsIm66, colsIm67, colsIm68, colsIm69, colsIm70, colsIm71, colsIm72, colsIm73, colsIm74, colsIm75, colsIm76, colsIm77, colsIm78, colsIm79, colsIm80, colsIm81, colsIm82, colsIm83, colsIm84, colsIm85, colsIm86, colsIm87, colsIm88, colsIm89, colsIm90, colsIm91, colsIm92, colsIm93, colsIm94, colsIm95, colsIm96, colsIm97, colsIm98, colsIm99, colsIm100, colsIm101, colsIm102, colsIm103, colsIm104, colsIm105, colsIm106, colsIm107, colsIm108, colsIm109, colsIm110, colsIm111, colsIm112, colsIm113, colsIm114, colsIm115, colsIm116, colsIm117, colsIm118, colsIm119, colsIm120, colsIm121, colsIm122, colsIm123, colsIm124, colsIm125, colsIm126, colsIm127, colsIm128, colsIm129, colsIm130, colsIm131, colsIm132, colsIm133, colsIm134, colsIm135, colsIm136, colsIm137, colsIm138, colsIm139, colsIm140, colsIm141, colsIm142, colsIm143, colsIm144, colsIm145, colsIm146, colsIm147, colsIm148, colsIm149, colsIm150, colsIm151, colsIm152, colsIm153, colsIm154, colsIm155, colsIm156, colsIm157, colsIm158, colsIm159, colsIm160, colsIm161, colsIm162, colsIm163, colsIm164, colsIm165, colsIm166, colsIm167, colsIm168, colsIm169, colsIm170, colsIm171, colsIm172, colsIm173, colsIm174, colsIm175, colsIm176, colsIm177, colsIm178, colsIm179, colsIm180, colsIm181, colsIm182, colsIm183, colsIm184, colsIm185, colsIm186, colsIm187, colsIm188, colsIm189, colsIm190, colsIm191, colsIm192, colsIm193, colsIm194, colsIm195]
  decide +kernel

end TridiskDegree13Record
end OperatorTheoryNotes

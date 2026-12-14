import OperatorTheoryNotes.TridiskDegree16Record.Sos0
import OperatorTheoryNotes.TridiskDegree16Record.Sos1
import OperatorTheoryNotes.TridiskDegree16Record.Sos2
import OperatorTheoryNotes.TridiskDegree16Record.Sos3
import OperatorTheoryNotes.TridiskDegree16Record.Sos4
import OperatorTheoryNotes.TridiskDegree16Record.Sos5
import OperatorTheoryNotes.TridiskDegree16Record.Sos6
import OperatorTheoryNotes.TridiskDegree16Record.Sos7
import OperatorTheoryNotes.TridiskDegree16Record.Sos8
import OperatorTheoryNotes.TridiskDegree16Record.Sos9
import OperatorTheoryNotes.TridiskDegree16Record.Sos10
import OperatorTheoryNotes.TridiskDegree16Record.Lits

/-!
# Degree-16 tridisc record: kernel checks (Eim)
-/

namespace OperatorTheoryNotes
namespace TridiskDegree16Record

open GaussianIntTridiskCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem eim_eq : cert.eimZ = eimLit := by
  have hcols : cert.cols = rawAll.map (decodeCol 16 pbase poff) := rfl
  rw [SosCert.eimZ, hcols, show cert.x = kron from rfl]
  simp only [rawAll_map, colsImZ_append, colsIm0, colsIm1, colsIm2, colsIm3, colsIm4, colsIm5, colsIm6, colsIm7, colsIm8, colsIm9, colsIm10, colsIm11, colsIm12, colsIm13, colsIm14, colsIm15, colsIm16, colsIm17, colsIm18, colsIm19, colsIm20, colsIm21, colsIm22, colsIm23, colsIm24, colsIm25, colsIm26, colsIm27, colsIm28, colsIm29, colsIm30, colsIm31, colsIm32, colsIm33, colsIm34, colsIm35, colsIm36, colsIm37, colsIm38, colsIm39, colsIm40, colsIm41, colsIm42, colsIm43, colsIm44, colsIm45, colsIm46, colsIm47, colsIm48, colsIm49, colsIm50, colsIm51, colsIm52, colsIm53, colsIm54, colsIm55, colsIm56, colsIm57, colsIm58, colsIm59, colsIm60, colsIm61, colsIm62, colsIm63, colsIm64, colsIm65, colsIm66, colsIm67, colsIm68, colsIm69, colsIm70, colsIm71, colsIm72, colsIm73, colsIm74, colsIm75, colsIm76, colsIm77, colsIm78, colsIm79, colsIm80, colsIm81, colsIm82, colsIm83, colsIm84, colsIm85, colsIm86, colsIm87, colsIm88, colsIm89, colsIm90, colsIm91, colsIm92, colsIm93, colsIm94, colsIm95, colsIm96, colsIm97, colsIm98, colsIm99, colsIm100, colsIm101, colsIm102, colsIm103, colsIm104, colsIm105, colsIm106, colsIm107, colsIm108, colsIm109, colsIm110, colsIm111, colsIm112, colsIm113, colsIm114, colsIm115, colsIm116, colsIm117, colsIm118, colsIm119, colsIm120, colsIm121, colsIm122, colsIm123, colsIm124, colsIm125, colsIm126, colsIm127, colsIm128, colsIm129, colsIm130, colsIm131, colsIm132, colsIm133, colsIm134, colsIm135, colsIm136, colsIm137, colsIm138, colsIm139, colsIm140, colsIm141, colsIm142, colsIm143, colsIm144, colsIm145, colsIm146, colsIm147, colsIm148, colsIm149, colsIm150, colsIm151, colsIm152, colsIm153, colsIm154, colsIm155, colsIm156, colsIm157, colsIm158, colsIm159, colsIm160, colsIm161, colsIm162, colsIm163, colsIm164, colsIm165, colsIm166, colsIm167, colsIm168, colsIm169, colsIm170, colsIm171, colsIm172, colsIm173, colsIm174, colsIm175, colsIm176, colsIm177, colsIm178, colsIm179, colsIm180, colsIm181, colsIm182, colsIm183, colsIm184, colsIm185, colsIm186, colsIm187, colsIm188, colsIm189, colsIm190, colsIm191, colsIm192, colsIm193, colsIm194, colsIm195, colsIm196, colsIm197, colsIm198, colsIm199, colsIm200, colsIm201, colsIm202, colsIm203, colsIm204, colsIm205, colsIm206, colsIm207, colsIm208, colsIm209, colsIm210, colsIm211, colsIm212, colsIm213, colsIm214, colsIm215, colsIm216, colsIm217, colsIm218, colsIm219, colsIm220, colsIm221, colsIm222, colsIm223, colsIm224, colsIm225, colsIm226, colsIm227, colsIm228, colsIm229, colsIm230, colsIm231, colsIm232, colsIm233, colsIm234, colsIm235, colsIm236, colsIm237, colsIm238, colsIm239, colsIm240, colsIm241, colsIm242, colsIm243, colsIm244, colsIm245, colsIm246, colsIm247, colsIm248, colsIm249, colsIm250, colsIm251, colsIm252, colsIm253, colsIm254, colsIm255, colsIm256, colsIm257, colsIm258, colsIm259, colsIm260, colsIm261, colsIm262, colsIm263, colsIm264, colsIm265, colsIm266, colsIm267, colsIm268, colsIm269, colsIm270, colsIm271, colsIm272, colsIm273, colsIm274, colsIm275, colsIm276, colsIm277, colsIm278, colsIm279, colsIm280, colsIm281, colsIm282, colsIm283, colsIm284, colsIm285, colsIm286, colsIm287, colsIm288]
  decide +kernel

end TridiskDegree16Record
end OperatorTheoryNotes

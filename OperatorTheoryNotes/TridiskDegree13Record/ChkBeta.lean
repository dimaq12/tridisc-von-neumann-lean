import OperatorTheoryNotes.TridiskDegree13Record.Sos0
import OperatorTheoryNotes.TridiskDegree13Record.Sos1
import OperatorTheoryNotes.TridiskDegree13Record.Sos2
import OperatorTheoryNotes.TridiskDegree13Record.Sos3
import OperatorTheoryNotes.TridiskDegree13Record.Sos4
import OperatorTheoryNotes.TridiskDegree13Record.Sos5
import OperatorTheoryNotes.TridiskDegree13Record.Sos6
import OperatorTheoryNotes.TridiskDegree13Record.Lits

/-!
# Degree-13 tridisc record: kernel checks (Beta)
-/

namespace OperatorTheoryNotes
namespace TridiskDegree13Record

open GaussianIntTridiskCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem beta_le : cert.beta ≤ betaLit := by
  have hcols : cert.cols = rawAll.map (decodeCol 13 pbase poff) := rfl
  rw [SosCert.beta, hcols]
  simp only [rawAll_map, colsBeta_append, colsBeta0, colsBeta1, colsBeta2, colsBeta3, colsBeta4, colsBeta5, colsBeta6, colsBeta7, colsBeta8, colsBeta9, colsBeta10, colsBeta11, colsBeta12, colsBeta13, colsBeta14, colsBeta15, colsBeta16, colsBeta17, colsBeta18, colsBeta19, colsBeta20, colsBeta21, colsBeta22, colsBeta23, colsBeta24, colsBeta25, colsBeta26, colsBeta27, colsBeta28, colsBeta29, colsBeta30, colsBeta31, colsBeta32, colsBeta33, colsBeta34, colsBeta35, colsBeta36, colsBeta37, colsBeta38, colsBeta39, colsBeta40, colsBeta41, colsBeta42, colsBeta43, colsBeta44, colsBeta45, colsBeta46, colsBeta47, colsBeta48, colsBeta49, colsBeta50, colsBeta51, colsBeta52, colsBeta53, colsBeta54, colsBeta55, colsBeta56, colsBeta57, colsBeta58, colsBeta59, colsBeta60, colsBeta61, colsBeta62, colsBeta63, colsBeta64, colsBeta65, colsBeta66, colsBeta67, colsBeta68, colsBeta69, colsBeta70, colsBeta71, colsBeta72, colsBeta73, colsBeta74, colsBeta75, colsBeta76, colsBeta77, colsBeta78, colsBeta79, colsBeta80, colsBeta81, colsBeta82, colsBeta83, colsBeta84, colsBeta85, colsBeta86, colsBeta87, colsBeta88, colsBeta89, colsBeta90, colsBeta91, colsBeta92, colsBeta93, colsBeta94, colsBeta95, colsBeta96, colsBeta97, colsBeta98, colsBeta99, colsBeta100, colsBeta101, colsBeta102, colsBeta103, colsBeta104, colsBeta105, colsBeta106, colsBeta107, colsBeta108, colsBeta109, colsBeta110, colsBeta111, colsBeta112, colsBeta113, colsBeta114, colsBeta115, colsBeta116, colsBeta117, colsBeta118, colsBeta119, colsBeta120, colsBeta121, colsBeta122, colsBeta123, colsBeta124, colsBeta125, colsBeta126, colsBeta127, colsBeta128, colsBeta129, colsBeta130, colsBeta131, colsBeta132, colsBeta133, colsBeta134, colsBeta135, colsBeta136, colsBeta137, colsBeta138, colsBeta139, colsBeta140, colsBeta141, colsBeta142, colsBeta143, colsBeta144, colsBeta145, colsBeta146, colsBeta147, colsBeta148, colsBeta149, colsBeta150, colsBeta151, colsBeta152, colsBeta153, colsBeta154, colsBeta155, colsBeta156, colsBeta157, colsBeta158, colsBeta159, colsBeta160, colsBeta161, colsBeta162, colsBeta163, colsBeta164, colsBeta165, colsBeta166, colsBeta167, colsBeta168, colsBeta169, colsBeta170, colsBeta171, colsBeta172, colsBeta173, colsBeta174, colsBeta175, colsBeta176, colsBeta177, colsBeta178, colsBeta179, colsBeta180, colsBeta181, colsBeta182, colsBeta183, colsBeta184, colsBeta185, colsBeta186, colsBeta187, colsBeta188, colsBeta189, colsBeta190, colsBeta191, colsBeta192, colsBeta193, colsBeta194, colsBeta195]
  decide +kernel

end TridiskDegree13Record
end OperatorTheoryNotes

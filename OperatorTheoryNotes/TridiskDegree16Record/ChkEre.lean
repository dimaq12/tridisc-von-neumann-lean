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
# Degree-16 tridisc record: kernel checks (Ere)
-/

namespace OperatorTheoryNotes
namespace TridiskDegree16Record

open GaussianIntTridiskCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ere_eq : cert.ereZ = ereLit := by
  have hcols : cert.cols = rawAll.map (decodeCol 16 pbase poff) := rfl
  rw [SosCert.ereZ, hcols, show cert.x = kron from rfl]
  simp only [rawAll_map, colsReZ_append, colsRe0, colsRe1, colsRe2, colsRe3, colsRe4, colsRe5, colsRe6, colsRe7, colsRe8, colsRe9, colsRe10, colsRe11, colsRe12, colsRe13, colsRe14, colsRe15, colsRe16, colsRe17, colsRe18, colsRe19, colsRe20, colsRe21, colsRe22, colsRe23, colsRe24, colsRe25, colsRe26, colsRe27, colsRe28, colsRe29, colsRe30, colsRe31, colsRe32, colsRe33, colsRe34, colsRe35, colsRe36, colsRe37, colsRe38, colsRe39, colsRe40, colsRe41, colsRe42, colsRe43, colsRe44, colsRe45, colsRe46, colsRe47, colsRe48, colsRe49, colsRe50, colsRe51, colsRe52, colsRe53, colsRe54, colsRe55, colsRe56, colsRe57, colsRe58, colsRe59, colsRe60, colsRe61, colsRe62, colsRe63, colsRe64, colsRe65, colsRe66, colsRe67, colsRe68, colsRe69, colsRe70, colsRe71, colsRe72, colsRe73, colsRe74, colsRe75, colsRe76, colsRe77, colsRe78, colsRe79, colsRe80, colsRe81, colsRe82, colsRe83, colsRe84, colsRe85, colsRe86, colsRe87, colsRe88, colsRe89, colsRe90, colsRe91, colsRe92, colsRe93, colsRe94, colsRe95, colsRe96, colsRe97, colsRe98, colsRe99, colsRe100, colsRe101, colsRe102, colsRe103, colsRe104, colsRe105, colsRe106, colsRe107, colsRe108, colsRe109, colsRe110, colsRe111, colsRe112, colsRe113, colsRe114, colsRe115, colsRe116, colsRe117, colsRe118, colsRe119, colsRe120, colsRe121, colsRe122, colsRe123, colsRe124, colsRe125, colsRe126, colsRe127, colsRe128, colsRe129, colsRe130, colsRe131, colsRe132, colsRe133, colsRe134, colsRe135, colsRe136, colsRe137, colsRe138, colsRe139, colsRe140, colsRe141, colsRe142, colsRe143, colsRe144, colsRe145, colsRe146, colsRe147, colsRe148, colsRe149, colsRe150, colsRe151, colsRe152, colsRe153, colsRe154, colsRe155, colsRe156, colsRe157, colsRe158, colsRe159, colsRe160, colsRe161, colsRe162, colsRe163, colsRe164, colsRe165, colsRe166, colsRe167, colsRe168, colsRe169, colsRe170, colsRe171, colsRe172, colsRe173, colsRe174, colsRe175, colsRe176, colsRe177, colsRe178, colsRe179, colsRe180, colsRe181, colsRe182, colsRe183, colsRe184, colsRe185, colsRe186, colsRe187, colsRe188, colsRe189, colsRe190, colsRe191, colsRe192, colsRe193, colsRe194, colsRe195, colsRe196, colsRe197, colsRe198, colsRe199, colsRe200, colsRe201, colsRe202, colsRe203, colsRe204, colsRe205, colsRe206, colsRe207, colsRe208, colsRe209, colsRe210, colsRe211, colsRe212, colsRe213, colsRe214, colsRe215, colsRe216, colsRe217, colsRe218, colsRe219, colsRe220, colsRe221, colsRe222, colsRe223, colsRe224, colsRe225, colsRe226, colsRe227, colsRe228, colsRe229, colsRe230, colsRe231, colsRe232, colsRe233, colsRe234, colsRe235, colsRe236, colsRe237, colsRe238, colsRe239, colsRe240, colsRe241, colsRe242, colsRe243, colsRe244, colsRe245, colsRe246, colsRe247, colsRe248, colsRe249, colsRe250, colsRe251, colsRe252, colsRe253, colsRe254, colsRe255, colsRe256, colsRe257, colsRe258, colsRe259, colsRe260, colsRe261, colsRe262, colsRe263, colsRe264, colsRe265, colsRe266, colsRe267, colsRe268, colsRe269, colsRe270, colsRe271, colsRe272, colsRe273, colsRe274, colsRe275, colsRe276, colsRe277, colsRe278, colsRe279, colsRe280, colsRe281, colsRe282, colsRe283, colsRe284, colsRe285, colsRe286, colsRe287, colsRe288]
  decide +kernel

end TridiskDegree16Record
end OperatorTheoryNotes

module

public import JetForms
public import JetSparse

@[expose] public section

namespace ETJets
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def row54 : Row := [
  (idOf 0, 0), (idOf 507, 149692606721449), (idOf 574, 61345337515638), (idOf 653, 114646359825973), (idOf 654, 46836296014156),
  (idOf 733, 28485946878116), (idOf 735, 46800031791304), (idOf 825, 100527277889300), (idOf 827, 28724642607136), (idOf 830, 53206809040968),
  (idOf 919, 21329961132120), (idOf 922, 33346530961184), (idOf 926, 53458505259764), (idOf 1025, 94338203314705), (idOf 1028, 23897839765640),
  (idOf 1032, 33320052849816), (idOf 1134, 22445245638678), (idOf 1138, 24036625437976), (idOf 1255, 91729658752150), (idOf 1259, 22698048624544),
  (idOf 1380, 24619878732516), (idOf 1517, 86149724784015)
]

theorem pos54 (M : FiniteModel) : 0 ≤ valRow M.x row54 := by
  have h : sparse (box 54 vectors54) = row54 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 54 (by decide) _

def row55 : Row := [
  (idOf 0, 0), (idOf 573, 107376515205696), (idOf 652, 14722953385536), (idOf 731, 98694194929588), (idOf 732, 13304027851488),
  (idOf 824, 9957757893320), (idOf 826, 15879174802656), (idOf 916, 90898890907276), (idOf 918, 12439409257076), (idOf 921, 18668882792208),
  (idOf 1024, 9269590940516), (idOf 1027, 14213538518772), (idOf 1031, 21487294253040), (idOf 1130, 87063823977390), (idOf 1133, 11399339158332),
  (idOf 1137, 16550488530908), (idOf 1254, 12444462260568), (idOf 1258, 13317109957400), (idOf 1375, 83660903945736), (idOf 1379, 14896111185070),
  (idOf 1516, 16376321214264), (idOf 1653, 81256611913687)
]

theorem pos55 (M : FiniteModel) : 0 ≤ valRow M.x row55 := by
  have h : sparse (box 55 vectors55) = row55 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 55 (by decide) _

def row56 : Row := [
  (idOf 0, 0), (idOf 651, 96037040422801), (idOf 730, 2195675768148), (idOf 822, 91806692842152), (idOf 823, 2136837474752),
  (idOf 915, 1560038702676), (idOf 917, 3992772077768), (idOf 1021, 84659283694706), (idOf 1023, 4236225038520), (idOf 1026, 5453400371822),
  (idOf 1129, 2074760797834), (idOf 1132, 6194305101096), (idOf 1250, 81241421021862), (idOf 1253, 3661119506102), (idOf 1374, 6215320494622),
  (idOf 1511, 78744647281711)
]

theorem pos56 (M : FiniteModel) : 0 ≤ valRow M.x row56 := by
  have h : sparse (box 56 vectors56) = row56 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 56 (by decide) _

def row57 : Row := [
  (idOf 0, 0), (idOf 729, 92524045199364), (idOf 821, 319310398632), (idOf 913, 86641280346829), (idOf 914, 765090646680),
  (idOf 1020, 154475929130), (idOf 1022, 1293382179204), (idOf 1126, 81638674909470), (idOf 1128, 778416893896), (idOf 1131, 2474722921992),
  (idOf 1249, 541430567992), (idOf 1252, 1772272246378), (idOf 1370, 77159555701406), (idOf 1373, 1866276083962), (idOf 1510, 2373544227948),
  (idOf 1647, 74968492034490)
]

theorem pos57 (M : FiniteModel) : 0 ≤ valRow M.x row57 := by
  have h : sparse (box 57 vectors57) = row57 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 57 (by decide) _

def row58 : Row := [
  (idOf 0, 0), (idOf 820, 89028056379024), (idOf 912, (-580790797272)), (idOf 1018, 83676166700785), (idOf 1019, 40572512400),
  (idOf 1125, (-370072138972)), (idOf 1127, 542180862216), (idOf 1246, 79167574704990), (idOf 1248, 238076739546), (idOf 1369, (-31815154610)),
  (idOf 1506, 74621158241302)
]

theorem pos58 (M : FiniteModel) : 0 ≤ valRow M.x row58 := by
  have h : sparse (box 58 vectors58) = row58 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 58 (by decide) _

def row59 : Row := [
  (idOf 0, 0), (idOf 911, 85752452308644), (idOf 1017, (-969419787732)), (idOf 1123, 81481976551874), (idOf 1124, (-171963065340)),
  (idOf 1245, (-317774760010)), (idOf 1247, 208300333428), (idOf 1366, 76986685263050), (idOf 1368, (-21071996782)), (idOf 1505, (-364105505440)),
  (idOf 1642, 72592764066770)
]

theorem pos59 (M : FiniteModel) : 0 ≤ valRow M.x row59 := by
  have h : sparse (box 59 vectors59) = row59 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 59 (by decide) _


end ETJets

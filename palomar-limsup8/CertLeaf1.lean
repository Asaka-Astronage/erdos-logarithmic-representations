module

public import JetForms
public import JetSparse

@[expose] public section

namespace ETJets
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def row6 : Row := [
  (idOf 21, 330799342652100), (idOf 22, (-4322932288566780)), (idOf 23, 28391575428364177), (idOf 24, 1425284433019860), (idOf 25, (-18522441461538118)),
  (idOf 26, 4341182747648019), (idOf 27, 1702009396288740), (idOf 28, (-22307260567983950)), (idOf 29, 5233323219015134), (idOf 30, 5446210764596526)
]

theorem pos6 (M : FiniteModel) : 0 ≤ valRow M.x row6 := by
  have h : sparse (box 6 vectors6) = row6 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 6 (by decide) _

def row7 : Row := [
  (idOf 31, 220875566305689), (idOf 32, (-2410223378728656)), (idOf 33, 25065002219667332), (idOf 34, 379427885698410), (idOf 35, (-2742040792982020)),
  (idOf 36, 6416622022525034), (idOf 37, 984270112185060), (idOf 38, (-24513442133469660)), (idOf 39, (-8773859051765422)), (idOf 40, 10336891387838519)
]

theorem pos7 (M : FiniteModel) : 0 ≤ valRow M.x row7 := by
  have h : sparse (box 7 vectors7) = row7 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 7 (by decide) _

def row8 : Row := [
  (idOf 41, 264549802110169), (idOf 42, (-2460445441137344)), (idOf 43, 14095694585735332), (idOf 44, (-520731333468786)), (idOf 45, 7478545224115416),
  (idOf 46, 6641947974803777), (idOf 47, 811206435102826), (idOf 48, (-9975859055620948)), (idOf 49, (-8138393011816842)), (idOf 50, 3300054109842331),
  (idOf 51, 886421330146354), (idOf 52, (-10468795253130316)), (idOf 53, (-5758555509568534)), (idOf 54, 5214950119132280), (idOf 55, 2439797057690487)
]

theorem pos8 (M : FiniteModel) : 0 ≤ valRow M.x row8 := by
  have h : sparse (box 8 vectors8) = row8 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 8 (by decide) _

def row9 : Row := [
  (idOf 56, 213032093993161), (idOf 57, (-1382762817901990)), (idOf 58, 7968960018431650), (idOf 59, (-643383409361496)), (idOf 60, 9272254549816020),
  (idOf 61, 7634825979205277), (idOf 62, 102620833878146), (idOf 63, (-1429810394760370)), (idOf 64, (-2128105301345834)), (idOf 65, 302229744835678),
  (idOf 66, 988829454773506), (idOf 67, (-12191645989532870)), (idOf 68, (-12028765660376246)), (idOf 69, 1762954664471608), (idOf 70, 6119006129710754)
]

theorem pos9 (M : FiniteModel) : 0 ≤ valRow M.x row9 := by
  have h : sparse (box 9 vectors9) = row9 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 9 (by decide) _

def row10 : Row := [
  (idOf 71, 202256722446601), (idOf 72, (-894766782491196)), (idOf 73, 3681189340464040), (idOf 74, (-989755017612290)), (idOf 75, 7966551254620484),
  (idOf 76, 5458823397040353), (idOf 77, (-146422175733912)), (idOf 78, 1205325922319564), (idOf 79, 1894686138289524), (idOf 80, 336964829024682),
  (idOf 81, 691304443955268), (idOf 82, (-5517328242202368)), (idOf 83, (-6846949160516700)), (idOf 84, (-1145558264346118)), (idOf 85, 2418415953920546),
  (idOf 86, 522687344337394), (idOf 87, (-4198983404788028)), (idOf 88, (-5515193061461190)), (idOf 89, (-973432319061720)), (idOf 90, 3575674256403818),
  (idOf 91, 1506869413637455)
]

theorem pos10 (M : FiniteModel) : 0 ≤ valRow M.x row10 := by
  have h : sparse (box 10 vectors10) = row10 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 10 (by decide) _

def row11 : Row := [
  (idOf 92, 307641777678400), (idOf 93, (-884159184208960)), (idOf 94, 2206512925754105), (idOf 95, (-1775501620426160)), (idOf 96, 3036211542569148),
  (idOf 97, 5654957176260342), (idOf 98, (-582407911015920)), (idOf 99, 1261119144428846), (idOf 100, 3369442459200748), (idOf 101, 672813139229139),
  (idOf 102, 800113160740080), (idOf 103, (-1674072892921654)), (idOf 104, (-4681848194810722)), (idOf 105, (-1469487954200064)), (idOf 106, 1157167360605447),
  (idOf 107, 1593734765869840), (idOf 108, (-3888915087924818)), (idOf 109, (-8806683536279948)), (idOf 110, (-2839595122872898)), (idOf 111, 3909542624523304),
  (idOf 112, 3982771223099188)
]

theorem pos11 (M : FiniteModel) : 0 ≤ valRow M.x row11 := by
  have h : sparse (box 11 vectors11) = row11 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 11 (by decide) _


end ETJets

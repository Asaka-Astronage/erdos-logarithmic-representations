module

public import JetForms
public import JetSparse

@[expose] public section

namespace ETJets
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def row60 : Row := [
  (idOf 0, 0), (idOf 1016, 83385899401744), (idOf 1122, (-954762314928)), (idOf 1243, 79270201809268), (idOf 1244, (-355711878952)),
  (idOf 1365, (-393053208516)), (idOf 1502, 74631931372202)
]

theorem pos60 (M : FiniteModel) : 0 ≤ valRow M.x row60 := by
  have h : sparse (box 60 vectors60) = row60 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 60 (by decide) _

def row61 : Row := [
  (idOf 0, 0), (idOf 1121, 81476781549601), (idOf 1242, (-706012734984)), (idOf 1363, 76950232741345), (idOf 1364, (-414873648938)),
  (idOf 1501, (-199468226808)), (idOf 1638, 72521757561769)
]

theorem pos61 (M : FiniteModel) : 0 ≤ valRow M.x row61 := by
  have h : sparse (box 61 vectors61) = row61 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 61 (by decide) _

def row62 : Row := [
  (idOf 0, 0), (idOf 1241, 79283548865161), (idOf 1362, (-440790101024)), (idOf 1499, 74691310156388)
]

theorem pos62 (M : FiniteModel) : 0 ≤ valRow M.x row62 := by
  have h : sparse (box 62 vectors62) = row62 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 62 (by decide) _

def row63 : Row := [
  (idOf 0, 0), (idOf 1361, 76955089484025), (idOf 1498, (-239205939540)), (idOf 1635, 72469430960725)
]

theorem pos63 (M : FiniteModel) : 0 ≤ valRow M.x row63 := by
  have h : sparse (box 63 vectors63) = row63 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 63 (by decide) _

def row64 : Row := [
  (idOf 0, 0), (idOf 1497, 74642066110096)
]

theorem pos64 (M : FiniteModel) : 0 ≤ valRow M.x row64 := by
  have h : sparse (box 64 vectors64) = row64 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 64 (by decide) _

def row65 : Row := [
  (idOf 0, 0), (idOf 1633, 72383001152400)
]

theorem pos65 (M : FiniteModel) : 0 ≤ valRow M.x row65 := by
  have h : sparse (box 65 vectors65) = row65 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 65 (by decide) _


end ETJets

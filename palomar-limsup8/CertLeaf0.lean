module

public import JetForms
public import JetSparse

@[expose] public section

namespace ETJets
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def row0 : Row := [
  (idOf 1, 99997880011236)
]

theorem pos0 (M : FiniteModel) : 0 ≤ valRow M.x row0 := by
  have h : sparse (box 0 vectors0) = row0 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 0 (by decide) _

def row1 : Row := [
  (idOf 2, 193741484001025)
]

theorem pos1 (M : FiniteModel) : 0 ≤ valRow M.x row1 := by
  have h : sparse (box 1 vectors1) = row1 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 1 (by decide) _

def row2 : Row := [
  (idOf 3, 187677314014369), (idOf 4, 25618134190), (idOf 5, 93815710468426)
]

theorem pos2 (M : FiniteModel) : 0 ≤ valRow M.x row2 := by
  have h : sparse (box 2 vectors2) = row2 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 2 (by decide) _

def row3 : Row := [
  (idOf 6, 181805662162089), (idOf 7, 57520751778), (idOf 8, 181740654928573)
]

theorem pos3 (M : FiniteModel) : 0 ≤ valRow M.x row3 := by
  have h : sparse (box 3 vectors3) = row3 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 3 (by decide) _

def row4 : Row := [
  (idOf 9, 228915114663481), (idOf 10, (-2433016308825050)), (idOf 11, 28206575736814229), (idOf 12, 2112937020711054), (idOf 13, (-48684090874374598)),
  (idOf 14, 21226951851806554)
]

theorem pos4 (M : FiniteModel) : 0 ≤ valRow M.x row4 := by
  have h : sparse (box 4 vectors4) = row4 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 4 (by decide) _

def row5 : Row := [
  (idOf 15, 336992519310736), (idOf 16, (-4308801261457896)), (idOf 17, 28066740289815745), (idOf 18, 3603498646929848), (idOf 19, (-46658402070931966)),
  (idOf 20, 19680406232074523)
]

theorem pos5 (M : FiniteModel) : 0 ≤ valRow M.x row5 := by
  have h : sparse (box 5 vectors5) = row5 := by decide +kernel
  rw [← h,val_sparse]
  exact box_nonneg M 5 (by decide) _


end ETJets

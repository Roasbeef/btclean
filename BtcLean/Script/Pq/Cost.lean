import BtcLean.Script.Pq.Cost.WeightFrame
import BtcLean.Script.Pq.Cost.Reprice
import BtcLean.Script.Pq.Cost.Op
import BtcLean.Script.Pq.Cost.Compressions
import BtcLean.Script.Pq.Cost.Platform
import BtcLean.Script.Pq.Cost.Rules
import BtcLean.Script.Pq.Cost.Commitment
import BtcLean.Script.Pq.Cost.Worst
import BtcLean.Script.Pq.Cost.Attack
import BtcLean.Script.Pq.Cost.Shape

/-!
  # The validation budget of a base-layer leaf

  A model of what signature checks should cost once a leaf has more than one
  signature scheme. `BtcLean/Script/Pq/Cost/README.md` states what is proved
  and what is measured.
-/

import BtcLean.Script.Pq.Wayscript.Checker

/-!
  # Signature budgets and payment sizes

  The examples in `BtcLean/Script/Pq/Wayscript/Costs.md` use Wayscript's
  actual charge and the witness serializer's size function. Hashstone and
  validation-cost supply comparison prices and lengths only. Dummy bytes
  stand in for keys and signatures, so these checks concern sizes and
  budgets only.
-/

namespace Tests.WayscriptCost

open BtcLean.Script BtcLean.Script.Pq.Wayscript BtcLean.Shrincs

set_option linter.hashCommand false

/-- A stateful signature at depth 20 uses three index bytes. -/
private def sf : Nat := 1 + 16 + 3 + 2 + wotsCChainsSize + 16 * 20

/-- A stateless signature includes the mode byte. -/
private def sl : Nat := shrincsSlSignatureSize

-- Each hybrid has a single hash type. Only the SHRINCS body pays by length.
#guard cost 0x03 (64 + 131 + 1) == 181
#guard cost 0x41 (64 + sf + 1) == 904
#guard cost 0x42 (131 + sf + 1) == 985
#guard cost 0x43 (64 + 131 + sl + 1) == 5958
#guard cost 0x40 (shrincsSfSignatureSizeMin + 1) == 548
#guard cost 0x40 (shrincsSfSignatureSizeMax + 1) == 4615
#guard cost 0x44 1 == 0

/-- Each key push has one signature opcode. Threshold scripts end with
a small integer and NUMEQUAL. Each witness has one sibling hash. -/
private def witness (sigs keys : List Nat) (threshold : Bool) : Nat :=
  let bytes := fun n => List.replicate n (0 : UInt8)
  let script := (keys.map fun k => (pushEncoding (bytes k)).length + 1).sum
    + if threshold then 2 else 0
  witnessSerializedSize ((sigs ++ [script, 1 + 32]).map bytes)

/-- Return witness bytes, charge, balance and the number of payments per
four million weight units. A deficit adds that many serialized bytes. -/
private def row (sigs keys : List Nat) (charge : Int) (grant : Nat := 50)
    (threshold : Bool := false) : Nat × Int × Int × Nat :=
  let w := witness sigs keys threshold
  let balance := (w : Int) + grant - charge
  let overhead := 4 * (10 + 41 + 2 * 43) + 2
  (w, charge, balance, 4_000_000 / (overhead + w + (-balance).toNat))

/-- Each Wayscript witness item pays once, including zero for empty slots. -/
private def way (tag : UInt8) (key : Nat) (sigs : List Nat) :=
  row sigs (List.replicate sigs.length key) (sigs.map (cost tag)).sum 0 (sigs.length > 1)

#guard way 1 33 [65] == (137, 50, 87, 5822)
#guard way 2 67 [132] == (238, 131, 107, 5076)
#guard way 2 67 [0, 132, 132] == (512, 262, 250, 3766)
#guard way 2 67 [0, 0, 132, 132, 132] == (786, 393, 393, 2994)
#guard way 0x40 49 [sf + 1] == (945, 854, 91, 2675)
#guard way 0x40 49 [sl + 1] == (5868, 5777, 91, 623)
#guard way 0x42 (1 + 66 + 48) [131 + sf + 1] == (1143, 985, 158, 2362)
#guard way 0x43 (1 + 32 + 66 + 48) [64 + 131 + sl + 1] == (6162, 5958, 204, 595)

-- Hashstone uses default sighashes, untagged keys and separate checks.
#guard row [64] [32] 50 == (135, 50, 135, 5839)
#guard row [132] [66] 201 == (237, 201, 86, 5082)
#guard row [0, 132, 132] (List.replicate 3 66) (2 * 201) 50 true == (509, 402, 157, 3777)
#guard row [0, 0, 132, 132, 132] (List.replicate 5 66) (3 * 201) 50 true ==
  (781, 603, 228, 3005)
#guard row [sf] [48] 250 == (943, 250, 743, 2679)
#guard row [sl] [48] 1000 == (5866, 1000, 4916, 623)
#guard row [sf, 132] [66, 48] (201 + 250) == (1144, 451, 743, 2361)
#guard row [sl, 132, 64] [32, 66, 48] (50 + 201 + 1000) == (6166, 1251, 4965, 595)

/-- Our validation-cost model at b3ed7906b prices 127 compressions at 50. -/
private def work (compressions : Nat) : Nat := (50 * compressions + 126) / 127

#guard [255, 274, 509, 2792].map work == [101, 108, 201, 1100]
#guard row [133] [67] 300 == (239, 300, -11, 5000)
#guard row [0, 133, 133] (List.replicate 3 67) (2 * 300) 50 true == (514, 600, -36, 3636)
#guard row [0, 0, 133, 133, 133] (List.replicate 5 67) (3 * 300) 50 true ==
  (789, 900, -61, 2857)
#guard row [sf + 1] [49] (work 274) == (945, 108, 887, 2675)
#guard row [sl + 1] [49] (work 2792) == (5868, 1100, 4818, 623)
#guard row [sf + 1, 133] [67, 49] (300 + work 274) == (1148, 408, 790, 2355)

-- Compare the earlier flat interpreter and the price and grant alternatives.
#guard row [132] [66] 50 == (237, 50, 237, 5082)
#guard row [133] [67] 300 164 == (239, 300, 103, 5069)
#guard row [133] [67] 731 == (239, 731, -442, 3249)

-- Hold the witness size fixed to isolate the effect of prices and grants.
#guard [131, 854, 5777].map (6000 / ·) == [45, 7, 1]
#guard [201, 250, 1000].map (6050 / ·) == [30, 24, 6]
#guard [300, work 274, work 2792].map (6050 / ·) == [20, 56, 5]
#guard [50, 131, 201, 300, 731].map (4_000_000 / ·) == [80000, 30534, 19900, 13333, 5471]

end Tests.WayscriptCost

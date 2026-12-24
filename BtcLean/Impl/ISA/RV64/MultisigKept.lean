import BtcLean.Impl.ISA.RV64.MultisigWalking

/-!
  # The frame words of the walk of btcd's RV64 opcodeCheckMultiSig

  The walk keeps the values of its registers in the frame while it calls
  another function. After the call it loads them again from these words.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV

/-- The frame words of the walk. The word `j` counts the used keys, and the
other names are those of `Walking`. -/
structure Kept (sp vm src len cap keys sigs n k i left more j : Word) (m : Memory) : Prop where
  /-- The number of signatures. -/
  count : readLE m (sp + 128) 8 = k
  /-- The number of matched signatures. -/
  index : readLE m (sp + 144) 8 = i
  /-- The length of the script code. -/
  length : readLE m (sp + 160) 8 = len
  /-- The capacity of the script code. -/
  room : readLE m (sp + 168) 8 = cap
  /-- The number of keys. -/
  total : readLE m (sp + 184) 8 = n
  /-- The number of used keys. -/
  used : readLE m (sp + 200) 8 = j
  /-- The number of signatures that are left. -/
  left : readLE m (sp + 224) 8 = left
  /-- The number of keys that are left. -/
  more : readLE m (sp + 232) 8 = more
  /-- The table of signatures. -/
  sigs : readLE m (sp + 288) 8 = sigs
  /-- The first byte of the script code. -/
  source : readLE m (sp + 312) 8 = src
  /-- The table of keys. -/
  keys : readLE m (sp + 328) 8 = keys
  /-- The engine. -/
  engine : readLE m (sp + 640) 8 = vm

end BtcLean.Impl.ISA.RV64.Multisig

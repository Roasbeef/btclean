import BtcLean.Impl.ISA.X86.CacheInsertRound

/-!
  # A free place for a new entry of Core's signature cache on x86-64

  The search of a round ends here if one of the eight places is free.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)

/-- The search found the free place `i`. -/
structure Found (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (n : Nat)
    (i : Nat) (t : State) : Prop extends Round p sp fs T I guard back base r P n 880#64 t where
  /-- The place is in the table. -/
  inside : i < T.size
  /-- The place. -/
  index : t.regs 9 = word i
  /-- The offset of its mark. -/
  byte : t.regs 8 = word (i / 8)

end BtcLean.Impl.ISA.X86.CacheInsert

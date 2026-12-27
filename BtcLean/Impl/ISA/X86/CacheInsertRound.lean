import BtcLean.Impl.ISA.X86.CacheInsertScan

/-!
  # A round of the insertion into Core's signature cache on x86-64

  Each round looks for a free place for the current entry. The frame has the
  entry, and the registers have a copy of it.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)

/-- The facts in a round of the insertion. The registers have a copy of the
current entry, and a byte of the frame has the number of moves. -/
structure Round (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (n : Nat)
    (off : Word) (t : State) : Prop extends Placed p sp fs T I guard back base r P off t where
  /-- The first word of the entry. -/
  first : t.regs 16 = readLE t.mem (sp + 32#64) 8
  /-- The second word. -/
  second : t.regs 17 = readLE t.mem (sp + 40#64) 8
  /-- The third word. -/
  third : t.regs 7 = readLE t.mem (sp + 48#64) 8
  /-- The fourth word. -/
  fourth : t.regs 15 = readLE t.mem (sp + 56#64) 8
  /-- The number of moves. -/
  turn : readLE t.mem (sp + 15#64) 1 = word n

end BtcLean.Impl.ISA.X86.CacheInsert

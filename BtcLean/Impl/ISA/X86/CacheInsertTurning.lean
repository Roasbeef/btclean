import BtcLean.Impl.ISA.X86.CacheInsertSwap

/-!
  # The old entry of a swap in Core's signature cache on x86-64

  After the swap the registers have the old entry. The code exchanges the ages
  and stores the old entry in the frame.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)

/-- The code is between the swap and the new places. The registers have the
words of the old entry. -/
structure Turning (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (n i : Nat)
    (w0 w1 w2 w3 : Word) (off : Word) (t : State) : Prop
    extends At p sp fs T I guard back base r off t where
  /-- Every entry of the table meets the condition. -/
  sound : T.Sound P t.mem
  /-- The first place. -/
  array : t.regs 6 = sp + 64#64
  /-- The end of the places. -/
  last : t.regs 0 = sp + 96#64
  /-- The number of moves. -/
  turn : readLE t.mem (sp + 15#64) 1 = word n
  /-- The word with the age of the entry. -/
  age : t.regs 10 = T.epochs + word (8 * (i / 64))
  /-- The first word of the old entry. -/
  first : t.regs 16 = w0
  /-- The second word. -/
  second : t.regs 17 = w1
  /-- The third word. -/
  third : t.regs 7 = w2
  /-- The fourth word. -/
  fourth : t.regs 15 = w3
  /-- The fourth word is in the frame. -/
  kept : readLE t.mem (sp + 56#64) 8 = w3

end BtcLean.Impl.ISA.X86.CacheInsert

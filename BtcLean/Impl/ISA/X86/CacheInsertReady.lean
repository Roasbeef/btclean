import BtcLean.Impl.ISA.X86.CacheInsertCopied

/-!
  # The insertion in front of the new places on x86-64

  The old entry of the swap is now the current entry. The code goes on with the
  computation of its eight places.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)

/-- The code is in front of the new places. -/
structure Ready (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (n : Nat)
    (t : State) : Prop extends Settled p sp fs T I guard back base r P 732#64 t where
  /-- The registers have the current entry. -/
  copied : Copied sp t
  /-- The first place. -/
  array : t.regs 6 = sp + 64#64
  /-- The end of the places. -/
  last : t.regs 0 = sp + 96#64
  /-- The number of moves. -/
  turn : readLE t.mem (sp + 15#64) 1 = word n
  /-- Four of the 32-bit parts of the entry. -/
  low : (t.regs 13).toNat < 2 ^ 32 ∧ (t.regs 12).toNat < 2 ^ 32 ∧ (t.regs 5).toNat < 2 ^ 32 ∧
    (t.regs 8).toNat < 2 ^ 32
  /-- Three others. -/
  high : (t.regs 11).toNat < 2 ^ 32 ∧ (t.regs 9).toNat < 2 ^ 32 ∧ (t.regs 14).toNat < 2 ^ 32

end BtcLean.Impl.ISA.X86.CacheInsert

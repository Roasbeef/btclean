import BtcLean.Impl.ISA.X86.SigHashesFill

/-!
  # The registers of the scan in newTxSigHashes on x86-64

  newTxSigHashes keeps the slices of the inputs and of the spent outputs in
  registers while it looks at the inputs. Its frame holds copies for the time
  of a call.

  Checked claims:
  * The registers for the two flags do not hold the arguments.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that the function keeps during the scan. -/
abbrev scanFields (link tx ptr len cap o table n : Word) : Fields :=
  [(98, 8, 0), (106, 8, 0), (114, 8, 0), (122, 8, 0), (208, 8, n), (256, 8, table), (264, 8, o),
    (288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (280, 8, link)]

/-- The registers that the scan keeps. -/
structure ScanRegs (r : Nat → Word) (sp tx ptr len table n : Word) (k : Nat) : Prop where
  /-- The transaction. -/
  tx : r 1 = tx
  /-- The table of the inputs. -/
  table : r 2 = table
  /-- Their number. -/
  count : r 6 = n
  /-- The number of spent outputs. -/
  len : r 7 = len
  /-- Their table. -/
  ptr : r 8 = ptr
  /-- The zero hash in the frame. -/
  zero : r 3 = sp + 98
  /-- The current input. -/
  index : r 9 = word k

variable {r q : Nat → Word} {sp tx ptr len table n : Word} {k : Nat}

/-- The registers of the scan do not include registers 11 and 12. -/
theorem ScanRegs.kept (h : ScanRegs r sp tx ptr len table n k)
    (same : ∀ i, i ≠ 11 → i ≠ 12 → q i = r i) : ScanRegs q sp tx ptr len table n k where
  tx := (same 1 (by decide) (by decide)).trans h.tx
  table := (same 2 (by decide) (by decide)).trans h.table
  count := (same 6 (by decide) (by decide)).trans h.count
  len := (same 7 (by decide) (by decide)).trans h.len
  ptr := (same 8 (by decide) (by decide)).trans h.ptr
  zero := (same 3 (by decide) (by decide)).trans h.zero
  index := (same 9 (by decide) (by decide)).trans h.index

end BtcLean.Impl.ISA.X86.SigHashes

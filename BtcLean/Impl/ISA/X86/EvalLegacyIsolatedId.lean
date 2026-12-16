import BtcLean.Impl.ISA.X86.EvalLegacyIsolatedHead

/-!
  # The CTxIn stride and first outpoint write

  The isolated path starts with the vector base in RAX and reads
  the selected byte offset from the earlier slot. R12 retains this
  offset for the sequence write.

  Checked claims:
  * The caller passes the exact 32-byte hash slice at the selected
    input's address to the linked SHA writer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The selected index selects the 104-byte input record and the SHA writer
receives the address of its first 32 bytes, with the receiver in RDI. -/
theorem isolatedId {i j : Nat} {vec : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (vecPtr : r 0 = vec) (index : r 14 = word j)
    (saved : readLE m (sp + 72) 8 = word (104 * i))
    (localRead : UserSpan p.readable (sp + 72) 8)
    (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 339, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp - 8) (base + 364) ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = word j ∧ t.regs 3 = r 3 ∧
      t.regs 12 = word (104 * i) ∧ t.regs 13 = r 13 ∧
      t.regs 7 = r 13 ∧ t.regs 5 = vec + word (104 * i) ∧
      t.regs 6 = vec + word (104 * i) ∧ t.regs 2 = 32) := by
  x86_block code
  simp only [top, vecPtr, zeroAdd, addZero, saved]
  exact ⟨localRead, link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, index,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

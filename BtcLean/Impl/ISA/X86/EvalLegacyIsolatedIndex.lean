import BtcLean.Impl.ISA.X86.EvalLegacyModeCount

/-!
  # The output number of the current outpoint

  The next SHA argument is a four-byte local copy of the word
  immediately after the transaction ID.

  Checked claims:
  * The second call passes the output number from the same record.
  * At its return the caller saves the original selected offset.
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

/-- The low word of the output number and the second return link. -/
def isolatedIndexFrame (m : Memory) (sp base record : Word) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 152) (resize false (readLE m (record + 32) 4)))
    (sp - 8) (base + 392)

/-- The actual load, temporary copy and CALL forward four bytes of
the current record's output number to the same writer. -/
theorem isolatedIndex {record : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (item : r 5 = record) (ptr : readLE m (sp + 32) 8 = sp + 152)
    (read : UserSpan p.readable (record + 32) 4) (temp : UserSpan p.readable (sp + 32) 8)
    (save : UserSpan p.writable (sp + 152) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 364, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = isolatedIndexFrame m sp base record ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = record ∧
      t.regs 6 = sp + 152 ∧ t.regs 2 = 4) := by
  x86_block code
  simp only [top, item, zeroAdd, ptr]
  refine ⟨read, temp, save, ?_⟩
  have stored := Eval.mapStore (v := resize false (readLE m (record + 32) 4)) code ex save
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, item, rfl, rfl⟩

/-- The isolated branch places its selected 104-byte offset in the same
local slot that the full-vector path uses for the current offset. -/
theorem isolatedOffset (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (slot : UserSpan p.writable (sp + 16) 8) :
    CheckedArrives p ⟨base + 392, r, f, m, fs⟩ (fun t =>
      t.pc = base + 397 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp + 16) (r 12) ∧
      t.regs = r) := by
  x86_block code
  simp only [top, zeroAdd]
  exact ⟨slot, (ex.2 397 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

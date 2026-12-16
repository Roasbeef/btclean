import BtcLean.Impl.ISA.X86.EvalLegacyAllCount

/-!
  # The output number of the current outpoint

  The next SHA argument is a four-byte local copy of the word
  immediately after the transaction ID.

  Checked claims:
  * The second call passes the output number from the same record.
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
def voutFrame (m : Memory) (sp base record : Word) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 152) (resize false (readLE m (record + 32) 4)))
    (sp - 8) (base + 709)

/-- The actual load, temporary copy and CALL forward four bytes of
the current record's output number to the same writer. -/
theorem voutCall {record : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (item : r 5 = record) (ptr : readLE m (sp + 32) 8 = sp + 152)
    (read : UserSpan p.readable (record + 32) 4) (temp : UserSpan p.readable (sp + 32) 8)
    (save : UserSpan p.writable (sp + 152) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 681, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = voutFrame m sp base record ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = record ∧
      t.regs 6 = sp + 152 ∧ t.regs 2 = 4) := by
  x86_block code
  simp only [top, item, zeroAdd, ptr]
  refine ⟨read, temp, save, ?_⟩
  have stored := Eval.mapStore (v := resize false (readLE m (record + 32) 4)) code ex save
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, item, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

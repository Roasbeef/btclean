import BtcLean.Impl.ISA.X86.EvalLegacyInputIndex

/-!
  # The method-one sequence write

  The next word comes from offset 72 of the same 104-byte record.
  The loop increments R14 before calling the SHA writer.

  Checked claims:
  * The writer receives the sequence copy at offset 144 with
    the next cursor in R14 and the link back to the count test.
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

/-- The four-byte sequence copy and the writer return address. -/
def sequenceFrame (m : Memory) (sp base record : Word) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 144) (resize false (readLE m (record + 72) 4)))
    (sp - 8) (base + 947)

/-- The linked path reads the original sequence, increments the input
index and submits the four-byte local copy to the same receiver. -/
theorem sequenceCall {tx vec off : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (arg : r 15 = tx) (ptr : readLE m tx 8 = vec)
    (step : readLE m (sp + 16) 8 = off) (header : UserSpan p.readable tx 8)
    (slot : UserSpan p.readable (sp + 16) 8) (read : UserSpan p.readable (vec + off + 72) 4)
    (save : UserSpan p.writable (sp + 144) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 903, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = sequenceFrame m sp base (vec + off) ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = tx ∧ t.regs 14 = r 14 + 1 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 6 = sp + 144 ∧ t.regs 2 = 4) := by
  x86_block code
  simp only [top, arg, ptr, zeroAdd, addZero, step]
  rw [← BitVec.add_assoc vec off]
  refine ⟨header, slot, read, save, ?_⟩
  have stored := Eval.mapStore (v := resize false (readLE m (vec + off + 72) 4)) code ex save
  x86_block stored
  simp only [top, BitVec.reduceAdd, ← BitVec.add_assoc vec off]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, arg, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

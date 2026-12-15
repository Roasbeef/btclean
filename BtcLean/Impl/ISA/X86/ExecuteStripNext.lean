import BtcLean.Impl.ISA.X86.ExecuteStripReady

/-!
  # Calling ScriptTokenizer.Next with the local receiver

  Checked claims:
  * Each invocation saves the nil output slice, the cursor and
    the actual +198 return link before entering Next.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The live nil slice, previous position and return link saved at each call. -/
def stripPush (m : Memory) (sp pos : Word) : Memory :=
  let m := storeLE 8 m (sp + 64) 0
  let m := storeLE 8 m (sp + 56) 0
  let m := storeLE 8 m (sp + 176) 0
  let m := storeLE 4 m (sp + 52) pos
  storeLE 8 m sp (btcdAMD64RemoveOpcodeRawBase + 198)

/-- The checked call passes the tokenizer and preserves the nil output. -/
theorem stripNext
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (write : UserSpan p.writable sp 184) (ready : StripReady r sp) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 168, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.mem = stripPush m sp (r 6) ∧
      t.regs 4 = sp ∧ t.regs 0 = sp + 88 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs) := by
  obtain ⟨dest, a, b, c, top⟩ := ready
  have safe := missesText write ex
  x86_block mapped
  simp only [b, top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 0 (safe.storeField 64 8 (by decide))
  x86_block m1
  simp only [c, top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 0 (safe.storeField 56 8 (by decide))
  x86_block m2
  simp only [a, top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 0 (safe.storeField 176 8 (by decide))
  x86_block m3
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m4 := m3.afterStore 4 (r 6) (safe.storeField 52 4 (by decide))
  x86_block m4
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide,
    _, .refl, rfl, rfl, rfl, dest, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute

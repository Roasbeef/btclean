import BtcLean.Impl.ISA.RV64.VerifySplitLibrary

/-!
  # Preserving the OP_DUP dispatch table on RV64

  The verifier protects the linked dispatch table through the
  unlocking interpreter. At the second EvalScript call the table
  must still be separate from the helper and both outer frames.

  Checked claims:
  * The locking invocation sees all original table bytes.
  * The four-byte entry for OP_DUP is readable at offset 156.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

variable {p : Permissions} {live : Word → Prop} {m : Memory}
    {bias base sp low guard : Word} {r : Nat → Word} {s : State}

/-- The caller protects the jump table and permits the word read
used to select OP_DUP in the dispatch block. -/
def DupTable (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp low err : Word) : Prop :=
  let a := bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64
  Text.Mapped a coreRV64EvalDispatch m ∧
    Protected live sp low err a coreRV64EvalDispatch.size ∧
    DataAccess p.readable (a + 156) 4

/-- After the first interpreter returns, the locking invocation
retains the complete table and may read its OP_DUP entry. -/
theorem DupTable.after (h : DupTable p live m bias sp low (r 15))
    (space : child sp = low + 144)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k) :
    let a := bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64
    Text.Mapped a coreRV64EvalDispatch s.mem ∧
      Eval.Numeric.SeparateData s.regs (child sp) a coreRV64EvalDispatch.size ∧
      DisjointRead (child sp + -112) 112 a coreRV64EvalDispatch.size ∧
      DataAccess p.readable (a + 156) 4 := by
  obtain ⟨text, safe, access⟩ := h
  obtain ⟨_, _, _, _, _, _, _, data, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inr data, status⟩
  have outside := safe.2.2
  refine ⟨safe.mapped keep text, ⟨outside.2.1, fields.outside outside⟩, ?_, access⟩
  rw [space, BitVec.add_assoc, show (144 : Word) + -112 = 32 from rfl]
  exact safe.2.1.storeField 32 112 (by decide)

end BtcLean.Impl.ISA.RV64.Verify

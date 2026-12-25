import BtcLean.Impl.ISA.RV64.ExecuteHashCall
import BtcLean.Impl.ISA.RV64.ScriptHashTools

/-!
  # The code of OP_EQUALVERIFY on RV64

  OP_EQUALVERIFY calls OP_EQUAL and abstractVerify, which pops the Boolean. A
  false Boolean leads to an error message that starts with the name of the
  opcode.

  Checked claims:
  * The code and the record of the opcode stay in place while the inputs do.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I J : Word → Prop}
  {m heap : Memory}

/-- The functions of the opcode beside those of OP_EQUAL, and the error text. -/
structure VerifyCode (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- OP_EQUALVERIFY. -/
  outer : Linked p I m (btcdRV64OpcodeEqualVerifyBase, btcdRV64OpcodeEqualVerify)
  /-- abstractVerify. -/
  helper : Linked p I m (btcdRV64AbstractVerifyBase, btcdRV64AbstractVerify)
  /-- PopBool. -/
  pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool)
  /-- nipN. -/
  nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN)
  /-- The jump to concatstring2. -/
  joinJump : Linked p I m (btcdRV64ConcatString2TrampolineBase, btcdRV64ConcatString2Trampoline)
  /-- concatstring2. -/
  join : Linked p I m (btcdRV64ConcatString2Base, btcdRV64ConcatString2)
  /-- The jump to convT. -/
  boxJump : Linked p I m (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline)
  /-- convT. -/
  box : Linked p I m (btcdRV64ConvTBase, btcdRV64ConvT)
  /-- The type of a script error. -/
  error : Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
    Span I btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
    Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType m
  /-- The record of the opcode refers to its name. -/
  record : Span p.readable (Tokenizer.record btcdRV64OpcodesBase 136) 32 ∧
    Span I (Tokenizer.record btcdRV64OpcodesBase 136) 32 ∧
    readLE m (Tokenizer.record btcdRV64OpcodesBase 136 + 8) 8 = btcdRV64EqualVerifyNameBase ∧
    readLE m (Tokenizer.record btcdRV64OpcodesBase 136 + 16) 8 = 14
  /-- The name and the rest of the message can be read. -/
  text : Span p.readable btcdRV64EqualVerifyNameBase 14 ∧
    Span p.readable btcdRV64VerifyFailedBase 7

/-- A later memory with the same inputs, and more inputs. -/
theorem VerifyCode.after (h : VerifyCode p I m) (f : GoFrame p H a g I m heap)
    (wide : ∀ x, I x → J x) : VerifyCode p J heap := by
  have now {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Linked p J heap t :=
    ⟨l.1, l.2.1.mono wide, l.now f⟩
  obtain ⟨read, mine, name, size⟩ := h.record
  exact ⟨now h.outer, now h.helper, now h.pop, now h.nip, now h.joinJump, now h.join,
    now h.boxJump, now h.box,
    ⟨h.error.1, h.error.2.1.mono wide, f.mapped h.error.2.1 h.error.2.2⟩,
    ⟨read, mine.mono wide, (f.read (by simpa using mine.field 8 8 (by decide))).trans name,
      (f.read (by simpa using mine.field 16 8 (by decide))).trans size⟩, h.text⟩

end BtcLean.Impl.ISA.RV64.ScriptHash

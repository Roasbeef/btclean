import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireStack

/-!
  # The checked x86-64 outpoint invocation

  Checked claims:
  * The original encoder mapping contains the outpoint writer.
  * The input slots survive any later store below the input BP.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The outpoint writer occupies index seven in the serializer group. -/
theorem SigningSerial.pointMethod (linked : SigningSerial m) :
    Loaded live old m btcdAMD64WriteOutPointBufBase btcdAMD64WriteOutPointBuf
      (UserSpan permissions.executable btcdAMD64WriteOutPointBufBase
        btcdAMD64WriteOutPointBuf.size) :=
  linked 7 rfl

/-- Every input spill survives changes below the saved input BP. -/
theorem WireInputSlots.keep {row : Word} (saved : WireInputSlots m row)
    (frame : WireFrame m heap n) (hi : n ≤ (wireInputSP + 72).toNat) :
    WireInputSlots heap row := by
  have keep {a : Word} {k : Nat} (lo : (wireInputSP + 72).toNat ≤ a.toNat)
      (high : a.toNat + k ≤ hashPtr.toNat) := frame.upper (hi.trans lo) high
  unfold WireInputSlots
  simp (disch := decide) only [keep]
  exact saved

/-- The outpoint writer receives the actual copied record and the
writer and scratch arguments established by the input invocation. -/
structure PointInvocation (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (t : State) : Prop where
  /-- All encoder state remains live. -/
  held : InputHeld tx i hash sig method ptr q n t.mem
  /-- The hash prefix ends at the preceding record. -/
  ready : WireWriter t.mem (SerializerInputs.bytes held.ctx.effective n)
  /-- The input writer saved its own live words and incoming link. -/
  input : WireInputSlots t.mem (t.regs 6)
  /-- The direct call reached the actual outpoint helper. -/
  pc : t.pc = btcdAMD64WriteOutPointBufBase
  /-- Its stack word points to the helper's immediate error test. -/
  link : readLE t.mem (t.regs 4) 8 = btcdAMD64WriteTxInBufBase + 69
  /-- The frame, thread, segment and zero register agree with the input caller. -/
  caller : t.regs 4 = wireInputSP - 8 ∧ t.regs 5 = wireInputSP + 72 ∧ t.regs 14 = 0x6000 ∧
    t.fsBase = q.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The writer interface continues to select the digest. -/
  writer : t.regs 0 = writerPtr ∧ t.regs 3 = hashPtr
  /-- The input pointer names the effective row. -/
  record : t.regs 6 = TxCopy.row (TxCopy.position i n method.toUInt32)
  /-- The buffer and capacity come from the original input. -/
  slice : t.regs 8 = buffer ∧ t.regs 9 = 8 ∧ t.regs 10 = 8

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

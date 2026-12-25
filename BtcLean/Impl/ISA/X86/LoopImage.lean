import BtcLean.Impl.ISA.X86.AbstractNamed
import BtcLean.Impl.ISA.X86.LoopDispatch
import BtcLean.Impl.ISA.X86.LoopExecuteCode
import BtcLean.Impl.ISA.X86.LoopToken
import BtcLean.Impl.ISA.X86.MultisigImage
import BtcLean.Impl.ISA.X86.SliceCopy
import BtcLean.Impl.ISA.Names
import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.SigAddImages
import BtcLean.Impl.ISA.StackOpcodeImages

/-!
  # The linked image of btcd's script loop on x86-64

  This lists the code and the constants of the whole loop: Execute, Step, the
  dispatcher, every opcode function and the library functions that they enter.

  Checked claims:
  * The opcode table and the names of the opcodes come with the image.
  * The names have at most 22 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (OpcodeTable.width Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Names Permitted amdData record word)

/-- The functions of the loop and of the opcodes. The list leaves out what the
image of the signature opcodes already has. -/
def loopTexts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64ExecuteBase, btcdAMD64Execute),
    (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop),
    (btcdAMD64EngineStepBase, btcdAMD64EngineStep),
    (btcdAMD64ExecuteOpcodeBase, btcdAMD64ExecuteOpcode),
    (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode),
    (btcdAMD64CheckErrorConditionBase, btcdAMD64CheckErrorCondition),
    (btcdAMD64PushIntBase, btcdAMD64PushInt),
    (btcdAMD64PopBoolBase, btcdAMD64PopBool),
    (btcdAMD64PopIfBoolBase, btcdAMD64PopIfBool),
    (btcdAMD64AbstractVerifyBase, btcdAMD64AbstractVerify),
    (btcdAMD64TypedSliceCopyBase, btcdAMD64TypedSliceCopy),
    (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice),
    (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2),
    (btcdAMD64ConcatString4Base, btcdAMD64ConcatString4),
    (btcdAMD64DropNBase, btcdAMD64DropN),
    (btcdAMD64DupNBase, btcdAMD64DupN),
    (btcdAMD64OverNBase, btcdAMD64OverN),
    (btcdAMD64RotNBase, btcdAMD64RotN),
    (btcdAMD64SwapNBase, btcdAMD64SwapN),
    (btcdAMD64TuckBase, btcdAMD64Tuck),
    (btcdAMD64RollNBase, btcdAMD64RollN),
    (btcdAMD64OpIfBase, btcdAMD64OpIf),
    (btcdAMD64OpNotIfBase, btcdAMD64OpNotIf),
    (btcdAMD64OpToAltStackBase, btcdAMD64OpToAltStack),
    (btcdAMD64OpFromAltStackBase, btcdAMD64OpFromAltStack),
    (btcdAMD64OpIfDupBase, btcdAMD64OpIfDup),
    (btcdAMD64OpPickBase, btcdAMD64OpPick),
    (btcdAMD64OpRollBase, btcdAMD64OpRoll),
    (btcdAMD64OpSizeBase, btcdAMD64OpSize),
    (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual),
    (btcdAMD64OpcodeEqualVerifyBase, btcdAMD64OpcodeEqualVerify),
    (btcdAMD64Op1AddBase, btcdAMD64Op1Add),
    (btcdAMD64Op1SubBase, btcdAMD64Op1Sub),
    (btcdAMD64OpNegateBase, btcdAMD64OpNegate),
    (btcdAMD64OpAbsBase, btcdAMD64OpAbs),
    (btcdAMD64OpNotBase, btcdAMD64OpNot),
    (btcdAMD64Op0NotEqualBase, btcdAMD64Op0NotEqual),
    (btcdAMD64OpAddBase, btcdAMD64OpAdd),
    (btcdAMD64OpSubBase, btcdAMD64OpSub),
    (btcdAMD64OpBoolAndBase, btcdAMD64OpBoolAnd),
    (btcdAMD64OpBoolOrBase, btcdAMD64OpBoolOr),
    (btcdAMD64OpNumEqualBase, btcdAMD64OpNumEqual),
    (btcdAMD64OpNumEqualVerifyBase, btcdAMD64OpNumEqualVerify),
    (btcdAMD64OpNumNotEqualBase, btcdAMD64OpNumNotEqual),
    (btcdAMD64OpLessThanBase, btcdAMD64OpLessThan),
    (btcdAMD64OpGreaterThanBase, btcdAMD64OpGreaterThan),
    (btcdAMD64OpLessThanOrEqualBase, btcdAMD64OpLessThanOrEqual),
    (btcdAMD64OpGreaterThanOrEqualBase, btcdAMD64OpGreaterThanOrEqual),
    (btcdAMD64OpMinBase, btcdAMD64OpMin),
    (btcdAMD64OpMaxBase, btcdAMD64OpMax),
    (btcdAMD64OpWithinBase, btcdAMD64OpWithin),
    (btcdAMD64OpRipemd160Base, btcdAMD64OpRipemd160),
    (btcdAMD64OpSha1Base, btcdAMD64OpSha1),
    (btcdAMD64OpSha256Base, btcdAMD64OpSha256),
    (btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160),
    (btcdAMD64OpHash256Base, btcdAMD64OpHash256),
    (btcdAMD64Ripemd160Base, btcdAMD64Ripemd160),
    (btcdAMD64Sha1SumBase, btcdAMD64Sha1Sum),
    (btcdAMD64Hash160Base, btcdAMD64Hash160),
    (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH),
    (btcdAMD64OpCheckSigVerifyBase, btcdAMD64OpCheckSigVerify),
    (btcdAMD64OpCheckMultiSigVerifyBase, btcdAMD64OpCheckMultiSigVerify),
    (btcdAMD64OpCheckLockTimeVerifyBase, btcdAMD64OpCheckLockTimeVerify),
    (btcdAMD64OpCheckSequenceVerifyBase, btcdAMD64OpCheckSequenceVerify),
    (btcdAMD64OpcodeCheckSigAddBase, btcdAMD64OpcodeCheckSigAdd)]

/-- The jump tables of the dispatcher and of executeOpcode, and the type
descriptors that the signature opcodes do not use. -/
def loopTables : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64OpcodeTargetsBase, btcdAMD64OpcodeTargets),
    (btcdAMD64ExecuteTargetsBase, btcdAMD64ExecuteTargets),
    (btcdAMD64ByteSliceTypeBase, btcdAMD64ByteSliceType),
    (btcdAMD64IntTypeBase, btcdAMD64IntType),
    (btcdAMD64DigestTypeBase, btcdAMD64DigestType),
    (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type)]

/-- The code and the constants of the loop are loaded. They are inputs. -/
structure LoopImage (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The image of the signature opcodes. It holds the opcode table. -/
  signing : Multisig.Image p I m
  /-- The other functions. -/
  codes : ∀ t ∈ loopTexts, Linked p I m t
  /-- The other constants. -/
  tables : ∀ t ∈ loopTables, Constant p I m t
  /-- The names of the opcodes lie in the constant data. -/
  names : Names m btcdAMD64OpcodesBase amdData
  /-- The constant data can be read. -/
  data : Permitted p.readable amdData

variable {p : Permissions} {I : Word → Prop} {m : Memory}

/-- A function is linked if its name is in the list. -/
theorem LoopImage.text (h : LoopImage p I m) {t : Word × Array (BitVec 8)}
    (mem : t ∈ loopTexts) : Linked p I m t := h.codes t mem

/-- An opcode byte from its number. -/
theorem byte_name {op : UInt8} {n : Nat} (name : op.toNat = n) : op = .ofNat n := by
  rw [← name, UInt8.ofNat_toNat]

/-- The record of an opcode is a part of the opcode table. -/
theorem record_place (op : UInt8) :
    record btcdAMD64OpcodesBase op = btcdAMD64OpcodesBase + BitVec.ofNat 64 (32 * op.toNat) := by
  have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [record, eq, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

/-- A record can be read, and it is an input. -/
theorem LoopImage.row (h : LoopImage p I m) (op : UInt8) :
    Span (fun x => p.readable x ∧ I x) (record btcdAMD64OpcodesBase op) 32 := by
  have := op.toNat_lt
  rw [record_place]
  exact h.signing.opcodes.records.field _ _ (by omega)

/-- The image holds the opcode table. -/
theorem LoopImage.table (h : LoopImage p I m) : OpTable p I btcdAMD64OpcodesBase m where
  lined := by decide
  read op := (h.row op).mono fun _ one => one.1
  fixed op := (h.row op).mono fun _ one => one.2
  value op := (h.signing.opcodes.live.2 op).1
  width op := (h.signing.opcodes.live.2 op).2.1

/-- The record and the name of an opcode are linked. -/
theorem LoopImage.named (h : LoopImage p I m) (op : UInt8) :
    Named p I m (record btcdAMD64OpcodesBase op) where
  read := (h.row op).mono fun _ one => one.1
  fixed := (h.row op).mono fun _ one => one.2
  name := (h.names op).1.span h.data

/-- A name has at most 22 bytes. -/
theorem LoopImage.short (h : LoopImage p I m) (op : UInt8) :
    (readLE m (record btcdAMD64OpcodesBase op + 16) 8).toNat ≤ 22 := (h.names op).2.2

/-- The write barrier is off. -/
theorem LoopImage.quiet (h : LoopImage p I m) : Quiet p I m :=
  ⟨h.signing.opcodes.barrier, h.signing.opcodes.off⟩

/-- The dispatcher with its tables. -/
theorem LoopImage.dispatches (h : LoopImage p I m) : Dispatches p I m :=
  have jumps := h.tables (btcdAMD64OpcodeTargetsBase, btcdAMD64OpcodeTargets) (.head _)
  ⟨h.text (by simp [loopTexts]), jumps.1, jumps.2.1, jumps.2.2, h.table⟩

/-- executeOpcode with its tables. -/
theorem LoopImage.executes (h : LoopImage p I m) : Executes p I m :=
  have jumps := h.tables (btcdAMD64ExecuteTargetsBase, btcdAMD64ExecuteTargets)
    (.tail _ (.head _))
  ⟨h.text (by simp [loopTexts]), jumps.1, jumps.2.1, jumps.2.2, h.dispatches⟩

/-- Step and the tokenizer. -/
theorem LoopImage.step (h : LoopImage p I m) : StepCode p I m :=
  ⟨h.text (by simp [loopTexts]), h.signing.code _ (by simp [OpCheckSig.texts]),
    h.signing.opcodes⟩

end BtcLean.Impl.ISA.X86.Loop

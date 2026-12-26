import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.LoopTable
import BtcLean.Impl.ISA.Names
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.LoopPush
import BtcLean.Impl.ISA.RV64.MethodEqualNeeds
import BtcLean.Impl.ISA.RV64.SeparatorSite
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.SigAddImages
import BtcLean.Impl.ISA.StackOpcodeImages

/-!
  # The linked image that btcd's script loop on RV64 reads

  The proofs of the loop and of the opcodes name the functions, constants and
  tables that they need one by one. This module collects them. All of them lie
  in the linked image, and no function of the loop writes there.

  Checked claims:
  * The facts depend only on the inputs, and more inputs do no harm.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (LiveTables Names rvData)

/-- The functions of the script loop. -/
def loopTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ExecuteBase, btcdRV64Execute), (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop),
    (btcdRV64EngineStepBase, btcdRV64EngineStep), (btcdRV64NextBase, btcdRV64Next),
    (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode),
    (btcdRV64DispatchOpcodeBase, btcdRV64DispatchOpcode),
    (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition),
    (btcdRV64GetStackBase, btcdRV64GetStack), (btcdRV64SetStackBase, btcdRV64SetStack),
    (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses)]

/-- The functions of the Go runtime. -/
def runtimeTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline), (btcdRV64ConvTBase, btcdRV64ConvT),
    (btcdRV64ConcatString2TrampolineBase, btcdRV64ConcatString2Trampoline),
    (btcdRV64ConcatString2Base, btcdRV64ConcatString2),
    (btcdRV64ConcatString4Tramp0Base, btcdRV64ConcatString4Tramp0),
    (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline),
    (btcdRV64ConcatString4Base, btcdRV64ConcatString4),
    (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline),
    (btcdRV64GrowSliceBase, btcdRV64GrowSlice),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64NewObjectBase, btcdRV64NewObject),
    (btcdRV64TypedSliceCopyTrampolineBase, btcdRV64TypedSliceCopyTrampoline),
    (btcdRV64TypedSliceCopyBase, btcdRV64TypedSliceCopy), (btcdRV64MemmoveBase, btcdRV64Memmove),
    (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline),
    (btcdRV64MemEqualBase, btcdRV64MemEqual)]

/-- The methods of the main stack and the script numbers. -/
def stackTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64PushIntBase, btcdRV64PushInt), (btcdRV64StackPopIntBase, btcdRV64StackPopInt),
    (btcdRV64PopBoolBase, btcdRV64PopBool), (btcdRV64PopIfBoolBase, btcdRV64PopIfBool),
    (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum), (btcdRV64NipNBase, btcdRV64NipN),
    (btcdRV64DropNBase, btcdRV64DropN), (btcdRV64DupNBase, btcdRV64DupN),
    (btcdRV64OverNBase, btcdRV64OverN), (btcdRV64RotNBase, btcdRV64RotN),
    (btcdRV64SwapNBase, btcdRV64SwapN), (btcdRV64TuckBase, btcdRV64Tuck),
    (btcdRV64RollNBase, btcdRV64RollN), (btcdRV64AbstractVerifyBase, btcdRV64AbstractVerify)]

/-- The opcode functions. -/
def opcodeTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64OpIfBase, btcdRV64OpIf), (btcdRV64OpNotIfBase, btcdRV64OpNotIf),
    (btcdRV64OpToAltStackBase, btcdRV64OpToAltStack),
    (btcdRV64OpFromAltStackBase, btcdRV64OpFromAltStack), (btcdRV64OpIfDupBase, btcdRV64OpIfDup),
    (btcdRV64OpPickBase, btcdRV64OpPick), (btcdRV64OpRollBase, btcdRV64OpRoll),
    (btcdRV64OpSizeBase, btcdRV64OpSize), (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual),
    (btcdRV64OpcodeEqualVerifyBase, btcdRV64OpcodeEqualVerify),
    (btcdRV64Op1AddBase, btcdRV64Op1Add), (btcdRV64Op1SubBase, btcdRV64Op1Sub),
    (btcdRV64OpNegateBase, btcdRV64OpNegate), (btcdRV64OpAbsBase, btcdRV64OpAbs),
    (btcdRV64OpNotBase, btcdRV64OpNot), (btcdRV64Op0NotEqualBase, btcdRV64Op0NotEqual),
    (btcdRV64OpAddBase, btcdRV64OpAdd), (btcdRV64OpSubBase, btcdRV64OpSub),
    (btcdRV64OpBoolAndBase, btcdRV64OpBoolAnd), (btcdRV64OpBoolOrBase, btcdRV64OpBoolOr),
    (btcdRV64OpNumEqualBase, btcdRV64OpNumEqual),
    (btcdRV64OpNumEqualVerifyBase, btcdRV64OpNumEqualVerify),
    (btcdRV64OpNumNotEqualBase, btcdRV64OpNumNotEqual),
    (btcdRV64OpLessThanBase, btcdRV64OpLessThan),
    (btcdRV64OpGreaterThanBase, btcdRV64OpGreaterThan),
    (btcdRV64OpLessThanOrEqualBase, btcdRV64OpLessThanOrEqual),
    (btcdRV64OpGreaterThanOrEqualBase, btcdRV64OpGreaterThanOrEqual),
    (btcdRV64OpMinBase, btcdRV64OpMin), (btcdRV64OpMaxBase, btcdRV64OpMax),
    (btcdRV64OpWithinBase, btcdRV64OpWithin),
    (btcdRV64OpCheckLockTimeVerifyBase, btcdRV64OpCheckLockTimeVerify),
    (btcdRV64OpCheckSequenceVerifyBase, btcdRV64OpCheckSequenceVerify),
    (btcdRV64OpCheckSigVerifyBase, btcdRV64OpCheckSigVerify),
    (btcdRV64OpCheckMultiSigVerifyBase, btcdRV64OpCheckMultiSigVerify),
    (btcdRV64OpcodeCheckSigAddBase, btcdRV64OpcodeCheckSigAdd)]

/-- The hash opcodes and the hash functions that they call. -/
def hashTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64OpRipemd160Base, btcdRV64OpRipemd160), (btcdRV64OpSha1Base, btcdRV64OpSha1),
    (btcdRV64OpSha256Base, btcdRV64OpSha256), (btcdRV64OpcodeHash160Base, btcdRV64OpcodeHash160),
    (btcdRV64OpHash256Base, btcdRV64OpHash256), (btcdRV64Ripemd160Base, btcdRV64Ripemd160),
    (btcdRV64Sha1SumTrampolineBase, btcdRV64Sha1SumTrampoline),
    (btcdRV64Sha1SumBase, btcdRV64Sha1Sum),
    (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline), (btcdRV64Sha256Base, btcdRV64Sha256),
    (btcdRV64Hash160Base, btcdRV64Hash160), (btcdRV64DoubleHashHBase, btcdRV64DoubleHashH)]

/-- The type descriptors. -/
def loopTypes : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteTypeBase, btcdRV64ByteType), (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type),
    (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType),
    (btcdRV64DigestTypeBase, btcdRV64DigestType), (btcdRV64IntTypeBase, btcdRV64IntType),
    (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType),
    (btcdRV64TrueTypeBase, btcdRV64TrueType)]

/-- All functions of the loop and of the opcodes, the type descriptors and the
opcode tables are inputs with their linked bytes. The signature opcodes have a
condition of their own. -/
structure LoopImage (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The functions. -/
  texts : ∀ t ∈ loopTexts ++ runtimeTexts ++ stackTexts ++ opcodeTexts ++ hashTexts,
    Linked p I m t
  /-- The type descriptors. -/
  types : ∀ t ∈ loopTypes, Constant p I m t
  /-- The write barrier is off. -/
  barrier : BarrierOff p I m
  /-- The processor flag selects the scalar comparison. -/
  scalar : p.readable Execute.vectorFlag ∧ I Execute.vectorFlag ∧ m Execute.vectorFlag = 0
  /-- The records of the opcodes. -/
  table : OpTable p I btcdRV64OpcodesBase m
  /-- They are inputs. -/
  records : Span I btcdRV64OpcodesBase (256 * 32)
  /-- The names of the opcodes. -/
  names : Names m btcdRV64OpcodesBase rvData
  /-- The pointer to the records. -/
  slot : DataAccess p.readable btcdRV64Slot 8 ∧ Span I btcdRV64Slot 8 ∧
    readLE m btcdRV64Slot 8 = btcdRV64OpcodesBase
  /-- The flags of the success opcodes. -/
  hits : Span I btcdRV64SuccessBase 256
  /-- The tables hold their initial values. -/
  live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem LoopImage.steady (h : LoopImage p I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    LoopImage p J heap := by
  have wide {b : Word} {n : Nat} (s : Span I b n) : Span J b n := s.mono fun x mem => (same x mem).1
  have read {b : Word} {n : Nat} (s : Span I b n) : readLE heap b n = readLE m b n :=
    read_kept (keep := I) (fun x mem => (same x mem).2) s
  have mapped {b : Word} {code : Array (BitVec 8)} (s : Span I b code.size)
      (image : Text.Mapped b code m) : Text.Mapped b code heap := fun i hi =>
    (same _ (s.2 i hi)).2.trans (image i hi)
  have live := Separators.tables_kept (K := I) (fun x mem => (same x mem).2) h.slot.2.1 h.records
    h.hits h.live
  exact {
    texts := fun t mem => by
      obtain ⟨run, span, image⟩ := h.texts t mem
      exact ⟨run, wide span, mapped span image⟩
    types := fun t mem => by
      obtain ⟨load, span, image⟩ := h.types t mem
      exact ⟨load, wide span, mapped span image⟩
    barrier := ⟨h.barrier.1, wide h.barrier.2.1, (read h.barrier.2.1).trans h.barrier.2.2⟩
    scalar := ⟨h.scalar.1, (same _ h.scalar.2.1).1,
      (same _ h.scalar.2.1).2.trans h.scalar.2.2⟩
    table := ⟨h.table.lined, h.table.read, fun op => wide (h.table.fixed op),
      fun op => (live.2 op).1, fun op => (live.2 op).2.1⟩
    records := wide h.records
    names := fun op => by
      have field (o : Nat) (fits : o + 8 ≤ 32) := read ((h.table.fixed op).field o 8 fits)
      have one := field 8 (by decide)
      have two := field 16 (by decide)
      have old := h.names op
      dsimp only at old ⊢
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, show (16 : Word) = BitVec.ofNat 64 16
        from rfl, one, two]
      exact old
    slot := ⟨h.slot.1, wide h.slot.2.1, live.1⟩
    hits := wide h.hits
    live := live }

end BtcLean.Impl.ISA.RV64.Loop

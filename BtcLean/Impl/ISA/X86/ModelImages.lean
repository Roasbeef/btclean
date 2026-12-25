import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.EngineResult
import BtcLean.Impl.ISA.X86.OpCheckSigImage
import BtcLean.Impl.ISA.Spend.TxInstalled

/-!
  # The linked images of one example memory on x86-64

  The theorems about btcd's opcodes and its engine assume that the linked code
  and constants are loaded. This module puts all of them into one address-ordered list. The
  write barrier is off, the counter of the allocator is zero, and so is the stack bound of the
  goroutine.

  Checked claims:
  * The images do not overlap, and they fit below the example transaction.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

/-- The code of the engine, apart from the opcode. -/
def engine : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64NewEngineBase, btcdAMD64NewEngine),
    (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses),
    (btcdAMD64ExecuteBase, btcdAMD64Execute), (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop),
    (btcdAMD64EngineStepBase, btcdAMD64EngineStep),
    (btcdAMD64ExecuteOpcodeBase, btcdAMD64ExecuteOpcode),
    (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode),
    (btcdAMD64DropNBase, btcdAMD64DropN),
    (btcdAMD64CheckErrorConditionBase, btcdAMD64CheckErrorCondition),
    (btcdAMD64PopBoolBase, btcdAMD64PopBool),
    (btcdAMD64BuildWitnessProgramBase, btcdAMD64BuildWitnessProgram),
    (btcdAMD64IsWitnessProgramBase, btcdAMD64IsWitnessProgram)]

/-- The code of opcodeCheckMultiSig that opcodeCheckSig does not use. -/
def multisig : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64OpCheckMultiSigBase, btcdAMD64OpCheckMultiSig),
    (btcdAMD64StackPopIntBase, btcdAMD64StackPopInt),
    (btcdAMD64MakeScriptNumBase, btcdAMD64MakeScriptNum)]

/-- The code of a P2SH spend that the signature checks do not use. -/
def hashing : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160),
    (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual),
    (btcdAMD64OpcodeEqualVerifyBase, btcdAMD64OpcodeEqualVerify),
    (btcdAMD64AbstractVerifyBase, btcdAMD64AbstractVerify),
    (btcdAMD64GetStackBase, btcdAMD64GetStack), (btcdAMD64SetStackBase, btcdAMD64SetStack),
    (btcdAMD64DupNBase, btcdAMD64DupN), (btcdAMD64Hash160Base, btcdAMD64Hash160),
    (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice),
    (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2)]

/-- All code. -/
def code : List (Word × Array (BitVec 8)) :=
  OpCheckSig.texts ++ HashDriver.texts ++ Wire.texts ++ Wire.lendTexts ++ Wire.tagTexts ++
    engine ++ multisig ++ hashing

/-- The constants of the engine and of its opcodes. -/
def constants : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64EngineTypeBase, btcdAMD64EngineType),
    (btcdAMD64ScriptPairTypeBase, btcdAMD64ScriptPairType),
    (btcdAMD64ErrorITabBase, btcdAMD64ErrorITab),
    (btcdAMD64OpcodeTargetsBase, btcdAMD64OpcodeTargets),
    (btcdAMD64SuccessBase, btcdAMD64Success),
    (GoElement.slice.base, GoElement.slice.image),
    (GoElement.parsedPointer.base, GoElement.parsedPointer.image),
    (GoType.parsed.base, GoType.parsed.image),
    (GoType.twenty.base, GoType.twenty.image),
    (btcdAMD64ExecuteTargetsBase, btcdAMD64ExecuteTargets),
    (btcdAMD64EqualVerifyNameBase, btcdAMD64EqualVerifyName),
    (btcdAMD64VerifyFailedBase, btcdAMD64VerifyFailed)]

/-- All constants. -/
def data : List (Word × Array (BitVec 8)) :=
  OpCheckSig.tables ++ HashDriver.constants ++ Wire.tagTables ++ constants

/-- The address of the goroutine. -/
def thread : Word := 0xf000

/-- The address of the allocator's counter. -/
def counter : Word := 0xfe0000

/-- The words and tables that the linker or the program start fills in. -/
def fields : List Segment :=
  [.field (thread + 16) 0, .table btcdAMD64OpcodesBase btcdAMD64Opcodes,
    .field btcdAMD64Slot btcdAMD64OpcodesBase, .field btcdAMD64BinarySerializer 0,
    .field btcdAMD64Barrier 0, .field counter 0]

/-- One linked symbol. -/
def symbol (t : Word × Array (BitVec 8)) : Segment := .image t.1 t.2

/-- All segments in the order of their addresses. -/
def segments : List Segment :=
  List.insertionSort (fun a b => a.start.toNat ≤ b.start.toNat)
    ((code ++ data).map symbol ++ fields)

/-- The images lie between the scripts and the table of inputs. -/
theorem fits : Segment.ordered 0xf000 (segments ++ [.field 0x1000000 0x4000]) = true := by
  decide +kernel

/-- Every symbol is in the list. -/
theorem symbol_mem {t : Word × Array (BitVec 8)} (mem : t ∈ code ++ data) :
    symbol t ∈ segments := by
  rw [segments, List.mem_insertionSort, List.mem_append]
  exact .inl (List.mem_map_of_mem mem)

/-- Every filled word is in the list. -/
theorem field_mem {s : Segment} (mem : s ∈ fields) : s ∈ segments := by
  rw [segments, List.mem_insertionSort, List.mem_append]
  exact .inr mem

/-- The code lies in the text section. -/
theorem code_low : ∀ t ∈ code, 0x400000 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0xf00000 := by
  have all : code.all (fun t => decide (0x400000 ≤ t.1.toNat ∧
      t.1.toNat + t.2.size ≤ 0xf00000)) = true := by decide +kernel
  exact fun t mem => of_decide_eq_true (List.all_eq_true.mp all t mem)

end BtcLean.Impl.ISA.X86.Model

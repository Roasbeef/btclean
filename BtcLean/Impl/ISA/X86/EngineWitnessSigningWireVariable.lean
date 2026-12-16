import BtcLean.Impl.ISA.X86.ExecuteWireVariableReturn
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutpoint

/-!
  # The variable writer for both x86-64 script fields

  Checked claims:
  * The measured arguments establish the saved caller link, frame and script slice.
  * The saved arguments survive each lower writer response.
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

variable {src cap : Word}

/-- The variable writer occupies 64 bytes below its actual return
word. Both parent writers use the same stack depth. -/
def variableSP : Word := wireInputSP - 8 - 64

/-- The variable writer's nested count call puts the SHA link here. -/
def lengthSP : Word := variableSP - 56

/-- Both variable calls use the loaded routine at serializer index three. -/
theorem SigningSerial.variableMethod (linked : SigningSerial m) :
    Loaded live old m btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf
      (UserSpan permissions.executable btcdAMD64WriteVarBytesBufBase
        btcdAMD64WriteVarBytesBuf.size) :=
  linked 3 rfl

/-- The live script header and writer are saved beside the outer link. -/
def VariableSlots (m : Memory) (link src cap : Word) (n : Nat) : Prop :=
  readLE m (variableSP + 56) 8 = wireInputSP + 72 ∧
  readLE m (variableSP + 64) 8 = link ∧
  readLE m (variableSP + 72) 8 = writerPtr ∧ readLE m (variableSP + 80) 8 = hashPtr ∧
  readLE m (variableSP + 96) 8 = src ∧ readLE m (variableSP + 104) 8 = word n ∧
  readLE m (variableSP + 112) 8 = cap

/-- Any lower frame that ends before the saved BP keeps the live slots. -/
theorem VariableSlots.keep {limit : Nat} (slots : VariableSlots m link src cap n)
    (frame : WireFrame m heap limit) (hi : limit ≤ (variableSP + 56).toNat) :
    VariableSlots heap link src cap n := by
  have keep {a : Word} {k : Nat} (lo : (variableSP + 56).toNat ≤ a.toNat)
      (high : a.toNat + k ≤ hashPtr.toNat) := frame.upper (hi.trans lo) high
  unfold VariableSlots
  simp (disch := decide) only [keep]
  exact slots

/-- The actual writer receives an arbitrary script slice and the
same eight-byte scratch storage for the nested CompactSize call. -/
structure VariableEntry (link src cap : Word) (n : Nat) (s : State) : Prop where
  /-- The linked variable writer receives the call. -/
  pc : s.pc = btcdAMD64WriteVarBytesBufBase
  /-- The stack holds the caller's canonical return address. -/
  saved : readLE s.mem (s.regs 4) 8 = link ∧ link.toNat < 2 ^ 47
  /-- The input or output helper's BP, thread and vector are live. -/
  caller : s.regs 4 = variableSP + 64 ∧ s.regs 5 = wireInputSP + 72 ∧
    s.regs 14 = 0x6000 ∧ s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The dynamic writer is the SHA object at the selected protocol. -/
  writer : s.regs 0 = writerPtr ∧ s.regs 3 = hashPtr ∧ s.regs 1 = 0
  /-- The slice comes from the measured script. -/
  script : s.regs 7 = src ∧ s.regs 6 = word n ∧ s.regs 8 = cap
  /-- The count writer uses the original byte buffer. -/
  bufferArgs : s.regs 9 = buffer ∧ s.regs 10 = 8 ∧ s.regs 11 = 8

/-- The guard saves the caller's frame, the writer and the full script
slice without overwriting the incoming return address. -/
theorem VariableEntry.slots (entry : VariableEntry link src cap n s) :
    VariableSlots (sliceSaved s.mem variableSP s.regs) link src cap n := by
  have ret := entry.saved.1
  rw [entry.caller.1] at ret
  unfold VariableSlots sliceSaved
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight,
    entry.caller.2.1, entry.writer.1, entry.writer.2.1, entry.script.1, entry.script.2.1,
    entry.script.2.2, ret, and_self]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

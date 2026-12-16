import BtcLean.Impl.ISA.X86.ExecuteCompactDispatch
import BtcLean.Impl.ISA.X86.EngineWitnessSigningCountAt

/-!
  # The live writer across multiple fields

  Checked claims:
  * The digest receiver, guard, method table and code survive a framed update.
  * The first count call starts with the exact serialized version.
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

/-- The currently available serialization and hash methods dispatch
to the same digest receiver representing the prior bytes. -/
structure WireWriter (m : Memory) (prior : List UInt8) : Prop where
  /-- The encoder methods remain mapped. -/
  linked : SigningSerial m
  /-- The digest methods remain mapped. -/
  methods : DriverImages m
  /-- The goroutine has its installed stack guard. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000
  /-- The method slot selects the linked SHA writer. -/
  table : readLE m (writerPtr + 24) 8 = btcdAMD64ShaWriteBase
  /-- The live object holds all bytes already delivered. -/
  stream : ShaStream.At m hashPtr prior

/-- The frame preserves the installed methods and guard. The live table
slot and new digest input are supplied by the particular write. -/
theorem WireWriter.after (ready : WireWriter m prior)
    (frame : HashFrame m heap 392)
    (target : readLE heap (writerPtr + 24) 8 = readLE m (writerPtr + 24) 8)
    (stream : ShaStream.At heap hashPtr payload) :
    WireWriter heap payload := by
  have kept := frame.kept (by decide)
  exact ⟨SigningSerial.after ready.linked kept, ready.methods.after kept,
    (kept _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans ready.guard,
    target.trans ready.table, stream⟩

/-- The actual version reply leaves precisely its four bytes in the
writer at the reached input count call. -/
theorem InputCountAt.writer (state : InputCountAt body method q t d) :
    WireWriter d.mem (Codec.encode body.version) :=
  ⟨state.linked, state.methods, state.guard, state.table, state.stream⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

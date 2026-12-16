import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCountCall

/-!
  # The RV64 stream at encoder calls

  Checked claims:
  * A writer carries the actual SHA record, live method, guard and scratch grant.
  * The marker decision preserves all those facts and the serializer images.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

/-- A new transmission starts with a measured stream, the installed
methods and the eight-byte pool allocation. -/
structure WireWriter (m : Memory) (prior : List UInt8) : Prop where
  /-- The actual encoder routines are mapped and executable. -/
  linked : SigningSerial m
  /-- The digest routines and their loaded descriptors are available. -/
  methods : DriverImages m
  /-- The original channel and its linked helpers remain installed. -/
  pool : PoolImages m
  /-- The goroutine's original guard survives. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000
  /-- The live interface points at the SHA method. -/
  table : readLE m (writerPtr + 24) 8 = btcdRV64ShaWriteBase
  /-- The exact eight-byte pool allocation remains available. -/
  fresh : Allocated permissions (bufferLive serializerSP buffer) serializerSP buffer 8
  /-- The receiver holds the whole prefix sent so far. -/
  stream : ShaStream.At m hashPtr prior

variable {n : Nat}

/-- The sole marker store is confined to the body's local flag. -/
theorem InputCountCall.frame (call : InputCountCall n u v) :
    Framed u.mem v.mem (bodySP + 96) 8 := by
  rw [call.mem]
  exact fun _ _ disj => disj.read_store _ _

/-- The flag lies within the version writer's stack interval. -/
theorem InputCountCall.version (call : InputCountCall n u v) :
    VersionFrame u.mem v.mem :=
  fun p k stack _ => call.frame p k (stack.storeField 96 8 (by decide))

/-- The count call observes the original linked methods, buffer
and SHA stream after the first version write. -/
theorem InputCountCall.ready {value : UInt32} (call : InputCountCall n u v)
    (state : VersionWritten baseMem method value t u) (fresh : ScratchGrant scratch a b) :
    WireWriter v.mem (Codec.encode value) := by
  have kept := call.version.kept
  refine ⟨SigningSerial.after state.linked kept, state.methods.after kept, state.pool.after kept,
    ?_, ?_, fresh.fresh, state.stream.after call.frame ?_⟩
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), state.guard]
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), state.table]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

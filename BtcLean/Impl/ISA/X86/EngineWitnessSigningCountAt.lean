import BtcLean.Impl.ISA.X86.EngineWitnessSigningCountCall

/-!
  # The live CompactSize arguments

  Checked claims:
  * The active count writer inherits the version prefix,
    deferred release and kernel-checked caller words.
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


/-- The count helper is the third installed serialization method. -/
theorem SigningSerial.countEncoder (linked : SigningSerial m) :
    Loaded live old m btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf
      (UserSpan permissions.executable btcdAMD64WriteVarIntBufBase
        btcdAMD64WriteVarIntBuf.size) :=
  linked 2 rfl

/-- The new return slot and saved no-witness byte are the only
writes within the 88-byte interval below the old BP. -/
theorem InputCountCall.frame (call : InputCountCall n q t d) :
    Framed t.mem d.mem versionSP 88 := by
  intro a k gap
  erw [call.mem, (gap.storeField 0 8 (by decide)).read_store]
  exact noWitness_frame _ _ _ (gap.storeField 87 1 le_rfl)

/-- The number to serialize is the live count. The held receiver
and encoder resources all refer to the same state. -/
structure InputCountAt (body : TxBody) (method : UInt8) (q t d : State) : Prop where
  /-- The linked call took the measured input count. -/
  call : InputCountCall (inputCount body method) q t d
  /-- The selected input guarantees a nonempty bounded vector. -/
  bounds : 0 < inputCount body method ∧ inputCount body method ≤ 2 ^ 15
  /-- The continuation was pushed into the reused return slot. -/
  link : readLE d.mem (d.regs 4) 8 = btcdAMD64TxEncodeBodyBase + 325
  /-- The outer serializer's words and method survive the new link. -/
  slots : SerializerSlots method d.mem
  /-- The original deferred release remains active. -/
  active : ActiveDefer d.mem
  /-- The encoder family remains executable at the reached state. -/
  linked : SigningSerial d.mem
  /-- The SHA descriptors and method images remain installed. -/
  methods : DriverImages d.mem
  /-- The goroutine guard is intact. -/
  guard : readLE d.mem (0x6000 + 16) 8 = 0x7000
  /-- The dynamic interface dispatch still selects the checked writer. -/
  table : readLE d.mem (writerPtr + 24) 8 = btcdAMD64ShaWriteBase
  /-- No further bytes have entered the stream. -/
  stream : ShaStream.At d.mem hashPtr (Codec.encode body.version)
  /-- The transfer preserves the original transaction and method region. -/
  frame : HashFrame q.mem d.mem 392

/-- The normal return from the first write supplies the count
entry, its frame and the unmodified four-byte stream prefix. -/
theorem VersionWritten.countAt (written : VersionWritten method tx.body.version q t)
    (entry : SerializerAt tx i hash sig method ptr x r q)
    (valid : i < tx.body.inputs.val.length) (limits : TxLimits tx.body) :
    ∃ d, InputCountAt tx.body method q t d := by
  obtain ⟨d, call⟩ := written.countCall entry
  have frame := call.frame
  have outgoing : VersionFrame t.mem d.mem :=
    fun _ _ stack _ => frame _ _ (stack.storeField 0 88 (by decide))
  have kept := outgoing.driver.kept (by decide)
  refine ⟨d, call, inputCount_bounds valid limits, ?_, outgoing.slots written.slots,
    outgoing.active written.active, SigningSerial.after written.linked kept,
    written.methods.after kept, ?_, ?_,
    written.stream.after frame (separate (by decide) (by decide) (by decide)), ?_⟩
  · rw [call.mem, call.caller.1, readLE_store64]
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans written.guard
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans written.table
  intro a k stack area
  exact (outgoing.driver _ _ stack area).trans (written.frame _ _ stack area)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

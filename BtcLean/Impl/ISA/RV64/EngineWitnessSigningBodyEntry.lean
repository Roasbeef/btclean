import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWriterSupport

/-!
  # The selected transaction at the RV64 body call

  Checked claims:
  * The same received state supplies the writer and first argument.
  * The caller, deferred release and eight-byte allocation remain available.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

/-- The linked body method belongs to the already installed serializer group. -/
theorem SigningSerial.bodyMethod (images : SigningSerial m) :
    Loaded live old m btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody
      (TextAccess permissions btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size) :=
  images 6 rfl

/-- After the actual linked invocation the encoder presents its
edited transaction, initialized writer and allocated scratch area
in one state. Its release code is armed for the same channel. -/
structure SerializerBody (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (b d : State) : Prop where
  /-- All instructions after the allocator response ran. -/
  call : BodyCall b d
  /-- The serializer methods remain installed. -/
  linked : SigningSerial d.mem
  /-- The digest methods and their descriptors remain installed. -/
  methods : DriverImages d.mem
  /-- The explicit pool entry and its runtime methods remain installed. -/
  pool : PoolImages d.mem
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem d.mem
  /-- The thread's stack guard remains available. -/
  guard : readLE d.mem (0x6000 + 16) 8 = 0x7000
  /-- The callback slots and actual method are available to the caller. -/
  slots : SerializerSlots method d.mem
  /-- The release closure captures this buffer and this channel. -/
  active : ActiveDefer d.mem
  /-- Every byte in the passed buffer still starts at zero. -/
  zero : ∀ j, j < 8 → d.mem (d.regs 15 + word j) = 0
  /-- The selected commitment is 20 bytes wide. -/
  size : h.length = 20
  /-- The working script pointer reflects the actual deletion branch. -/
  source : ptr = (if sig = h then deletionPtr else 0x9000)
  /-- The four existing arrays retain their original allocation bounds. -/
  space : TxCopy.Buffers permissions tx.body
  /-- The measured transaction and scripts carry their mode-specific edits. -/
  data : SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig size) d.mem
  /-- The writer table includes the linked digest method. -/
  words : WriterWords d.mem (d.regs 11)
  /-- The receiver holds the exact SHA-256 initial state. -/
  initial : HashInitial d.mem (d.regs 12)
  /-- Independent serialization of the two inputs gives the legacy preimage. -/
  message : BodyMessage tx i h sig method d

/-- The concrete body call carries the same measured slice, edited
records, channel and writer through both scoped runtime responses. -/
theorem ScratchAt.enter (state : ScratchAt method k b)
    (enc : EncoderAt tx i h sig method ptr x f g) (ask : ReceiveAt method g k)
    (space : TxCopy.Buffers permissions tx.body)
    (store : ptr = (if sig = h then deletionPtr else 0x9000)) :
    ∃ d, SerializerBody x.mem tx i h sig method ptr b d := by
  obtain ⟨d, call⟩ := state.invoke
  have frame := call.fromEncoder ask.call state
  have data := frame.transaction space.bounds enc.size store enc.data
  have slots := call.slots state
  have keep := ask.call.kept.trans (state.frame.kept.trans call.kept)
  exact ⟨d, call, SigningSerial.after state.linked call.kept,
    enc.state.methods.after keep, state.images.after call.kept,
    call.support enc ask state,
    by rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), state.guard],
    slots, call.active, call.zero state, enc.size, store, space, data,
    frame.writerWords enc call, frame.initial enc call, call.message slots data⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

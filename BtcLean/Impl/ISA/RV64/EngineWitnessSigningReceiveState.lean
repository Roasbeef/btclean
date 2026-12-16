import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReceiveSlots

/-!
  # The reached RV64 nonblocking receive and its memory

  Checked claims:
  * The real channel arguments satisfy the empty-pool relation.
  * The linked encoder and allocator images survive through this request.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The nonblocking call reaches a writable local element. Its two
arguments satisfy the interface of the initially empty private pool. -/
structure ReceiveAt (method : UInt8) (g k : State) : Prop where
  /-- The checked call comes from the original encoder. -/
  call : ReceiveCall g k
  /-- The five argument slots and earlier links remain available. -/
  slots : SerializerSlots method k.mem
  /-- The encoder's linked methods are still installed. -/
  linked : SigningSerial k.mem
  /-- The initialized channel and its helpers remain installed. -/
  images : PoolImages k.mem
  /-- The allocation trampoline and array allocator are available. -/
  support : StackSetup permissions live old k.mem
  /-- The byte descriptor comes from the same layout. -/
  runtime : EqualCode k.mem
  /-- The goroutine's stack guard remains readable. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000
  /-- All three destination words are in the writable frame. -/
  write : Span permissions.writable (k.regs 10) 24
  /-- No buffer is received in the chosen empty-channel state. -/
  empty : SerializerChannel.Receive k.mem btcdRV64BinarySerializer
    (k.regs 10) (k.regs 11) none 0 none

/-- The serializer's private frame preserves the installed images. -/
theorem ReceiveCall.kept (call : ReceiveCall g k) :
    Core.Heap.Preserved live old 296 g.mem k.mem :=
  fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap)

/-- Both arguments come from the checked caller. At a private empty
channel they admit the empty response, with all allocator records live. -/
theorem ReceiveCall.state (call : ReceiveCall g k)
    (enc : EncoderAt tx i h sig method ptr x f g) (pool : PoolImages g.mem)
    (support : StackSetup permissions live old g.mem) (runtime : EqualCode g.mem) :
    ReceiveAt method g k := by
  have images := pool.after call.kept
  refine ⟨call, call.slots enc.call, SigningSerial.after enc.state.linked call.kept, images,
    support.after call.kept, runtime.after call.kept,
    by rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), enc.state.guard],
    by rw [call.dst]; exact writable (by decide) (by decide), ?_⟩
  obtain ⟨_, _, _, _, head, len, cap⟩ := call.locals
  rw [call.dst]
  exact SerializerChannel.empty images.channel (call.arg.trans pool.channel) head len cap

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

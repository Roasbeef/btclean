import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyInputs

/-!
  # The live transaction encoder body

  Checked claims:
  * The same digest receiver, table, caller, body and scratch
    slice reach the linked base-encoding method.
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

variable {q r : State}

/-- The base serialization method is mapped and executable. -/
theorem SigningSerial.bodyEncoder (linked : SigningSerial m) :
    Loaded live old m btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody
      (UserSpan permissions.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size) :=
  linked 6 rfl

/-- The deferred release also has its original linked image. -/
theorem SigningSerial.release (linked : SigningSerial m) :
    Loaded live old m btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer
      (UserSpan permissions.executable btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer.size) :=
  linked 5 rfl

/-- The state at the transaction serializer includes the active
deferred release and the measured writer and payload. -/
structure SerializerAt (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (x r q : State) : Prop where
  /-- The actual instructions reach the body from the returned allocation. -/
  call : BodyCall r q
  /-- The nested call pushes its exact link. -/
  link : readLE q.mem (q.regs 4) 8 = btcdAMD64TxEncodeBase + 319
  /-- The five saved arguments and caller's method are intact. -/
  slots : SerializerSlots method q.mem
  /-- The saved pool and slice have an active release closure. -/
  active : ActiveDefer q.mem
  /-- The encoder and all its helpers remain mapped. -/
  linked : SigningSerial q.mem
  /-- The channel and runtime methods remain mapped. -/
  images : PoolImages q.mem
  /-- The digest methods and descriptors remain mapped. -/
  methods : DriverImages q.mem
  /-- The original stack guard is still readable. -/
  guard : readLE q.mem (0x6000 + 16) 8 = 0x7000
  /-- The first writer method is the linked SHA-256 write. -/
  table : readLE q.mem (q.regs 3 + 24) 8 = btcdAMD64ShaWriteBase
  /-- The hash is still in its initial state. -/
  initial : HashInitial q.mem (q.regs 1)
  /-- The scratch buffer has yet to receive any bytes. -/
  clear : ∀ j : Nat, j < 8 → q.mem (q.regs 8 + word j) = 0
  /-- The original transaction and all edited data are available. -/
  data : SerializerData tx i hash sig method ptr q.mem
  /-- The caller and the fresh objects bound the total memory effect. -/
  frame : HashFrame x.mem q.mem 392
  /-- The original allocator and byte descriptor remain available for the method suffix. -/
  code : PatternCode q.mem

/-- The checked call and measured caller supply the link, code and
digest in the same memory as the working transaction. -/
theorem BodyCall.state (call : BodyCall r q) (scratch : ScratchAt method k r)
    (ask : ReceiveAt method y k) (enc : SigningEncoder tx i hash sig method x c y)
    (atCall : SigningCallback tx i hash sig method x e c)
    (data : SerializerData tx i hash sig method ptr q.mem) :
    SerializerAt tx i hash sig method ptr x r q := by
  have held := call.frame scratch ask
  have keep : Core.Heap.Preserved live old 296 r.mem q.mem := by
    intro addr n alive gap
    rw [call.mem]
    exact serializerStack_frame _ _ _ (outside (by decide) (by decide) alive gap)
  obtain ⟨init, _, _, _, write⟩ := enc.call.writer atCall
  rw [enc.call.args.2.2.1] at init
  rw [enc.call.args.2.1] at write
  refine ⟨call, ?_, ?_, ?_, SigningSerial.after scratch.linked keep, scratch.images.after keep,
    enc.methods.after (ask.call.kept.trans (scratch.frame.kept.trans keep)),
    (keep _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans scratch.guard,
    ?_, ?_, ?_, data, held.total enc.frame, ask.code.after (scratch.frame.kept.trans keep)⟩
  · rw [call.caller.1, call.mem, serializerStack, Scan.read_eight]
  · rw [call.mem]
    exact scratch.slots.pushed
  · rw [call.mem]
    exact serializerStack_defer _
  · rw [call.writer.1, held.read (by decide) (by decide)]
    exact write
  · rw [call.writer.2]
    exact held.digest init
  intro j hj
  rw [call.slice.1, call.mem,
    (serializerStack_frame _).byte (separate (by decide) (by decide) (by decide)) hj,
    ← scratch.ptr]
  exact scratch.clear j hj

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

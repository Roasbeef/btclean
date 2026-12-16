import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveCode

/-!
  # The receive arguments in the actual serializer stack

  Checked claims:
  * The initialized pool and cleared destination admit the
    empty-channel reply on this call.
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

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

/-- At the real call the destination is writable, its three words
are zero and the allocator and descriptor are still installed. -/
structure ReceiveAt (method : UInt8) (y k : State) : Prop where
  /-- The checked call and its two actual arguments. -/
  call : ReceiveCall y k
  /-- The saved slots retain the same arguments and method. -/
  slots : SerializerSlots method k.mem
  /-- The encoder and its linked methods remain mapped. -/
  linked : SigningSerial k.mem
  /-- The pool and its runtime calls are still present. -/
  images : PoolImages k.mem
  /-- The allocator and byte descriptor remain in the same memory. -/
  code : PatternCode k.mem
  /-- The goroutine stack guard remains readable. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000
  /-- The destination is writable for all three words. -/
  write : UserSpan permissions.writable (k.regs 0) 24
  /-- The actual loaded handle and nil slice admit the chosen empty reply. -/
  empty : SerializerChannel.Receive k.mem btcdAMD64BinarySerializer
    (k.regs 0) (k.regs 3) none 0 none

/-- The checked request supplies all the premises of the empty-channel
relation while preserving both initialized resources and caller slots. -/
theorem ReceiveCall.state (call : ReceiveCall y k)
    (enc : SigningEncoder tx i hash sig method x c y)
    (pool : PoolImages y.mem) (code : PatternCode k.mem) :
    ReceiveAt method y k := by
  have images := pool.after call.kept
  obtain ⟨_, head, len, cap⟩ := call.locals
  exact ⟨call, call.slots enc.call, SigningSerial.after enc.linked call.kept, images, code,
    (call.kept _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans enc.guard,
    by rw [call.dst]; exact writable (by decide) (by decide),
    SerializerChannel.empty images.channel (call.arg.trans pool.channel) head len cap⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

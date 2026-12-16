import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveGrant

/-!
  # A frame over both serializer runtime operations

  Checked claims:
  * The receive and allocation may independently use private
    stack scratch. Only the new buffer changes outside that stack.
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

/-- Both private stacks and the nested return slot lie below
the serializer. The only other writable object is eight bytes. -/
def ScratchFrame (m heap : Memory) : Prop :=
  ∀ addr n, DisjointRead 0x7000 (shaScratch serializerSP) addr n →
    DisjointRead buffer 8 addr n → readLE heap addr n = readLE m addr n

/-- The actual allocation push lies within the interval allowed to
both runtime services when the consumed link slot is included. -/
theorem ScratchGrant.frame (answer : Received first k e) (call : ScratchCall e a)
    (grant : ScratchGrant second a b) : ScratchFrame k.mem b.mem := by
  intro addr n area gap
  have below := area.storeField 0 (shaScratch poolSP) (by decide)
  have link := area.storeField (shaScratch poolSP) 8 (by decide)
  rw [grant.mem, LegacyBuffer.clear_frame _ _ _ _ _ gap,
    clobber_frame _ _ _ _ _ below, call.mem]
  erw [link.read_store]
  exact answer.frame _ _ below

/-- Every earlier caller read between the stack and the scratch
buffer retains its original value. -/
theorem ScratchFrame.read (held : ScratchFrame m heap) {x : Word} {n : Nat}
    (lo : serializerSP.toNat ≤ x.toNat) (hi : x.toNat + n ≤ buffer.toNat) :
    readLE heap x n = readLE m x n := by
  have first : (0x7000 : Word).toNat + shaScratch serializerSP = serializerSP.toNat := by decide
  have last := buffer.isLt
  exact held x n (separate (by decide) (by omega) (.inl (by omega)))
    (separate (by decide) (by omega) (.inr hi))

/-- Both the measured argument area and the earlier callback
return and method remain readable after both runtime operations. -/
theorem ScratchFrame.slots (held : ScratchFrame m heap) (prior : SerializerSlots method m) :
    SerializerSlots method heap := by
  constructor
  case upper =>
    unfold CallbackSlots
    simp (disch := decide) only [held.read]
    exact prior.upper
  all_goals rw [held.read (by decide) (by decide)]
  exacts [prior.saved, prior.link, prior.tx, prior.table, prior.receiver, prior.protocol,
    prior.mode, prior.tag]

/-- Both operations preserve every loaded image. -/
theorem ScratchFrame.kept (held : ScratchFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n access safe
  refine held x n (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ buffer.toNat := by decide
  have size : buffer.toNat + 8 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- The initial deferred-call flag is zero in the request frame. -/
theorem ReceiveCall.inactive (call : ReceiveCall y k) :
    readLE k.mem (serializerSP + 63) 1 = 0 := by
  rw [call.mem]
  dsimp only [receiveStack, serializerReceiveMem, serializerReady, serializerLocals, clearPair]
  iterate 6 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  simp [readLE, storeLE]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

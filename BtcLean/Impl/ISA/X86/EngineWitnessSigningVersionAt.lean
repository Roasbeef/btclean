import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionFrame

/-!
  # The first SHA writer entry

  Checked claims:
  * The exact version encoding reaches the initialized digest
    on the same path as the original body and armed defer.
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
open BtcLean.Impl.Btcd.RiscV (readLE_store32)

variable {q r : State}


open BtcLean.Serialize

/-- The first SHA writer invocation retains its measured arguments,
both caller frames and the digest state before any compression. -/
structure VersionAt (method : UInt8) (v : UInt32) (q d : State) : Prop where
  /-- The checked instructions include the actual indirect call. -/
  call : VersionCall v q d
  /-- All body arguments and links remain in the stack. -/
  saved : BodySlots d.mem
  /-- The outer encoder's caller is also intact. -/
  slots : SerializerSlots method d.mem
  /-- The pending release remains armed in its own frame. -/
  active : ActiveDefer d.mem
  /-- The serializer methods are still executable. -/
  linked : SigningSerial d.mem
  /-- All digest methods and their descriptors remain installed. -/
  methods : DriverImages d.mem
  /-- The goroutine's guard is unchanged. -/
  guard : readLE d.mem (0x6000 + 16) 8 = 0x7000
  /-- The dispatch table still names the method reached by the call. -/
  table : readLE d.mem (writerPtr + 24) 8 = btcdAMD64ShaWriteBase
  /-- The actual receiver has its initial chaining words and count. -/
  initial : HashInitial d.mem (d.regs 0)
  /-- The writer's source slice is readable for all four bytes. -/
  read : UserSpan (hashAccess permissions).readable (d.regs 3) 4
  /-- The writer's first four bytes encode the selected transaction version. -/
  argument : ShaReply.argument d.mem (d.regs 3) (d.regs 1) = Codec.encode v

/-- The selected body and its scoped stack and scratch writes yield
the exact first request to the linked writer method. -/
theorem SerializerAt.version (state : SerializerAt tx i hash sig method ptr x r q) :
    ∃ d, VersionAt method tx.body.version q d := by
  obtain ⟨d, call⟩ := state.versionCall
  have frame := call.frame
  have kept := frame.driver.kept (by decide)
  have link := state.link
  rw [state.call.caller.1] at link
  refine ⟨d, call, ?_, frame.slots state.slots, frame.active state.active,
    SigningSerial.after state.linked kept, state.methods.after kept,
    (kept _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans state.guard,
    ?_, ?_, ?_, call.argument⟩
  · rw [call.mem]
    exact versionPush_slots _ link
  · rw [frame.encoder.read (by decide) (by decide), ← state.call.writer.1]
    exact state.table
  · rw [call.args.1]
    exact frame.encoder.digest (state.call.writer.2 ▸ state.initial)
  rw [call.args.2.1]
  exact readable (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

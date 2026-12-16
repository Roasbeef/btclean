import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveFrame

/-!
  # Return from the serializer buffer allocation

  Checked claims:
  * The actual receive and allocation admit independent scratch
    choices. The encoder resumes with its frame and zero buffer.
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

/-- The serializer has received the fallback allocation and can
install its deferred release before calling the writer. -/
structure ScratchAt (method : UInt8) (k b : State) : Prop where
  /-- The allocator resumed the encoder at the actual pushed link. -/
  pc : b.pc = btcdAMD64TxEncodeBase + 159
  /-- The restored registers remain those of this invocation. -/
  caller : b.regs 4 = serializerSP ∧ b.regs 5 = serializerSP + 152 ∧
    b.regs 14 = 0x6000 ∧ b.fsBase = k.fsBase ∧ b.regs 46 = 0 ∧ b.regs 47 = 0
  /-- The AX result is the buffer's address. -/
  ptr : b.regs 0 = buffer
  /-- Every byte starts at zero. -/
  clear : ∀ j : Nat, j < 8 → b.mem (b.regs 0 + word j) = 0
  /-- Both private stacks and the new object account for all allowed writes. -/
  frame : ScratchFrame k.mem b.mem
  /-- The saved encoder inputs remain live. -/
  slots : SerializerSlots method b.mem
  /-- The same encoder is installed. -/
  linked : SigningSerial b.mem
  /-- The same initialized pool is present. -/
  images : PoolImages b.mem
  /-- The same thread guard is in memory. -/
  guard : readLE b.mem (0x6000 + 16) 8 = 0x7000
  /-- The deferred return has yet to be installed. -/
  bit : readLE b.mem (serializerSP + 63) 1 = 0

/-- The two no-growth responses and the linked intervening call
retain the encoder arguments, its guard and the unarmed defer bit. -/
theorem ScratchGrant.state (ask : ReceiveAt method y k)
    (answer : Received first k e) (call : ScratchCall e a)
    (grant : ScratchGrant second a b) : ScratchAt method k b := by
  have frame := grant.frame answer call
  obtain ⟨_, sp, bp, thread, fs, lo, hi, _⟩ := grant.caller
  obtain ⟨top, base, gor, segment, l, h⟩ := call.caller
  have oldFS : e.fsBase = k.fsBase := by rw [answer.failed]; rfl
  exact ⟨grant.pc, ⟨by rw [sp, top]; decide, bp.trans base, thread.trans gor,
    fs.trans (segment.trans oldFS), lo.trans l, hi.trans h⟩, grant.result,
    by rw [grant.result]; exact grant.zero, frame, frame.slots ask.slots,
    SigningSerial.after ask.linked frame.kept, ask.images.after frame.kept,
    (frame.kept _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans ask.guard,
    by rw [frame.read (by decide) (by decide), ask.call.inactive]⟩

/-- For each receive scratch choice there is a checked allocation
request followed by a response for every allocator scratch choice. -/
theorem ReceiveAt.allocate (ask : ReceiveAt method y k) (first : Memory) :
    ∃ e a, Received first k e ∧ ScratchCall e a ∧
      ∀ second, ∃ b, ScratchGrant second a b ∧ ScratchAt method k b := by
  obtain ⟨e, answer⟩ := ask.answer first
  obtain ⟨a, call⟩ := answer.request ask
  refine ⟨e, a, answer, call, ?_⟩
  intro second
  obtain ⟨b, grant⟩ := call.grant second
  exact ⟨b, grant, grant.state ask answer call⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

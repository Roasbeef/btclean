import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveReply
import BtcLean.Impl.ISA.X86.ExecuteSerializerAllocate

/-!
  # The serializer requests an eight-byte scratch slice

  Checked claims:
  * The actual AL result drives the fallback edge into the
    allocator with both size arguments and the byte descriptor.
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

/-- The fallback allocation request follows the actual receive. -/
structure ScratchCall (e a : State) : Prop where
  /-- The AL test and allocator call have no intervening reply. -/
  trace : CheckedTrace (hashAccess permissions) e a
  /-- The call reaches the linked slice allocator. -/
  pc : a.pc = btcdAMD64MakeSliceBase
  /-- The new link, frame and thread use the same saved slots. -/
  caller : a.regs 4 = poolSP ∧ a.regs 5 = serializerSP + 152 ∧
    a.regs 14 = 0x6000 ∧ a.fsBase = e.fsBase ∧ a.regs 46 = 0 ∧ a.regs 47 = 0
  /-- Both counts and the element type are actual register inputs. -/
  args : a.regs 0 = btcdAMD64ByteTypeBase ∧ a.regs 3 = 8 ∧ a.regs 1 = 8
  /-- The only memory update is the pushed link. -/
  mem : a.mem = storeLE 8 e.mem poolSP (btcdAMD64TxEncodeBase + 159)
  /-- The caller retains the loaded allocator and byte type. -/
  images : PatternCode a.mem
  /-- The goroutine guard still bounds this stack. -/
  guard : readLE a.mem (0x6000 + 16) 8 = 0x7000

/-- The modeled miss restores the measured encoder stack.
The checked test then takes the fallback call with count eight. -/
theorem Received.request (answer : Received scratch k e) (ask : ReceiveAt method y k) :
    ∃ a, ScratchCall e a := by
  have img := SigningSerial.encoder (SigningSerial.after ask.linked answer.kept)
  have start : e.pc = btcdAMD64TxEncodeBase + 120 := by
    rw [answer.failed]
    exact ask.call.locals.1
  have zero : e.regs 0 = 0 := by rw [answer.failed]; rfl
  have stack : e.regs 4 = serializerSP := by
    rw [answer.failed]
    change k.regs 4 + 8 = _
    rw [ask.call.caller.1]
    decide
  have write : UserSpan permissions.writable (e.regs 4 - 8) 8 := by
    rw [stack]
    exact writable (by decide) (by decide)
  obtain ⟨_, a, run, pc, sp, bp, thread, fs, lo, hi, typ, len, cap, update⟩ :=
    serializerAllocate (f := e.flags) (fs := e.fsBase) img.1 img.2.1 write zero
  rw [← start] at run
  rw [stack] at sp update
  rw [answer.failed] at bp thread lo hi
  obtain ⟨_, base, gor, _, l, h⟩ := ask.call.caller
  have keep : Core.Heap.Preserved live old 296 e.mem a.mem := by
    intro addr n held gap
    rw [update]
    exact DisjointRead.read_store (outside (by decide) (by decide) held gap) _ _
  have kept := answer.kept.trans keep
  exact ⟨a, hashAccess_trace run, pc,
    ⟨sp, bp.trans base, thread.trans gor, fs, lo.trans l, hi.trans h⟩, ⟨typ, len, cap⟩,
    update, ask.code.after kept, (kept _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans ask.guard⟩

/-- The newly pushed return address is the actual allocator continuation. -/
theorem ScratchCall.link (call : ScratchCall e a) :
    readLE a.mem (a.regs 4) 8 = btcdAMD64TxEncodeBase + 159 := by
  rw [call.mem, call.caller.1]
  exact readLE_store64 ..

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

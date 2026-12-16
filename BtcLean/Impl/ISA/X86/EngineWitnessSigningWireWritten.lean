import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireRequest

/-!
  # The checked x86-64 transaction ID write

  Checked claims:
  * The actual response retains both callers and advances the receiver by exactly 32 bytes.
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

variable {sp : Word}

/-- Each outpoint SHA response preserves both saved frames. The
highest possible fourth spill ends just before the saved outpoint BP. -/
theorem PointLive.written (live : PointLive tx i hash sig method ptr q n prior u.mem)
    (reply : ShaWriteGrant scratch link prior payload u v)
    (top : u.regs 4 = wireHashSP) (obj : u.regs 0 = hashPtr) :
    PointLive tx i hash sig method ptr q n (prior ++ payload) v.mem := by
  have frame := wireKept (reply.effect top obj) (by decide) (by decide) (Nat.le_refl _)
  exact ⟨live.held.after frame (by decide), live.ready.append reply top obj (by decide)
    (by decide), live.point.keep frame (by decide), live.input.keep frame (by decide)⟩

/-- At the first outpoint continuation, the stream contains the actual
transaction ID with no index or script bytes yet added. -/
structure HashWritten (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (v : State) : Prop where
  /-- The original edited input remains live. -/
  held : InputHeld tx i hash sig method ptr q n v.mem
  /-- The receiver contains the previous bytes and the effective transaction ID. -/
  state : PointLive tx i hash sig method ptr q n
    (SerializerInputs.bytes held.ctx.effective n ++ held.item.prevout.txid.val) v.mem
  /-- The SHA response reached its own outpoint return address. -/
  pc : v.pc = btcdAMD64WriteOutPointBufBase + 66
  /-- The outpoint caller state is restored. -/
  caller : v.regs 4 = wirePointSP ∧ v.regs 5 = wirePointSP + 32 ∧ v.regs 14 = 0x6000 ∧
    v.fsBase = q.fsBase ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- The writer consumed every byte and returned a nil error. -/
  result : v.regs 0 = 32 ∧ v.regs 3 = 0 ∧ v.regs 1 = 0

/-- Every independent private scratch produces a valid SHA result with
the measured transaction ID appended and both error words nil. -/
theorem WireHashCall.write (call : WireHashCall tx i hash sig method ptr q n u)
    (scratch : Memory) :
    ∃ v, ShaWriteGrant scratch (btcdAMD64WriteOutPointBufBase + 66)
      (SerializerInputs.bytes call.held.ctx.effective n) call.held.item.prevout.txid.val u v ∧
      HashWritten tx i hash sig method ptr q n v := by
  obtain ⟨v, reply⟩ := call.request.grant scratch
  obtain ⟨top, base, gor, seg, low, high⟩ := call.caller
  obtain ⟨sp, bp, g, fs, lo, hi⟩ := reply.caller
  have live := call.state.written reply top call.args.1
  rw [top] at sp
  exact ⟨v, reply, live.held, live, reply.pc,
    ⟨sp, bp.trans base, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩,
    reply.result.1.trans call.args.2.2.1, reply.result.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

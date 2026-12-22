import BtcLean.Impl.ISA.X86.EngineWitnessDispatchOccupied

/-!
  # The true byte reaches the CHECKSIG stack update

  Checked claims:
  * The checked store leaves the active stack header and both saved links intact.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

/-- The actual byte store prepares a one-byte Boolean in the original
handler before its room and write-barrier checks. -/
structure TrueReady (a g y : State) (bits : Word := 0) : Prop where
  /-- The measured instructions wrote the allocated byte. -/
  trace : CheckedTrace permissions g y
  /-- The common stack publication test is next. -/
  pc : y.pc = btcdAMD64OpcodeCheckSigBase + 2512
  /-- The frame and goroutine remain current. -/
  caller : y.regs 4 = resultSP ∧ y.regs 14 = 0x6000
  /-- The original engine and the one-byte slice are ready. -/
  args : y.regs 9 = window 0 ∧ y.regs 0 = 1 ∧ y.regs 1 = acceptedPtr
  /-- Only the allocated byte was written. -/
  mem : y.mem = storeLE 1 g.mem acceptedPtr 1
  /-- Its new value represents true. -/
  one : y.mem acceptedPtr = 1
  /-- The original dispatcher's return word is unchanged. -/
  link : readLE y.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543
  /-- The two pops, thread state and full active frame remain in force. -/
  origin : SigOrigin a y bits

/-- The answer and actual one-byte store supply the true Boolean.
All other occupied storage survives outside the allocator's scratch
and its nested link. -/
theorem TrueGrant.readyWith {bits : Word}
    (grant : TrueGrant scratch k g) (req : TrueRequest signature t k)
    (entered : DispatchHandler a t signature bits) (code : CheckSigCode a.mem) :
    ∃ y, TrueReady a g y bits ∧ AcceptedKept t.mem y.mem := by
  have held := grant.retained req
  have saved : EqualKept t.mem g.mem := fun _ _ span gap _ => held.locals _ _ span gap
  have image := code.handler.after (entered.origin.higher.kept.trans saved.kept)
  obtain ⟨_, sp, _, thread, tls, lo, hi, _⟩ := grant.caller
  have top : g.regs 4 = resultSP := by rw [sp, req.caller.1]; rfl
  have run := dispatchByte (r := g.regs) (f := g.flags) (fs := g.fsBase)
    image.1 image.2.1 (by rw [top]; exact readable (by decide))
    (by rw [top, grant.ptr]; exact separate (by decide) (by decide) (by decide))
    (by rw [grant.ptr]; exact grant.fresh.2.1)
  rw [← grant.pc] at run
  obtain ⟨_, y, path, pc, stack, _, tg, fs, l, h, len, ptr, recv, mem⟩ := run
  rw [grant.ptr] at mem
  have after := held.after mem
  rw [top, held.read (priorSpan (by decide)) (separate (by decide) (by decide) (by decide)),
    entered.engine] at recv
  refine ⟨y, ⟨path, pc, ⟨stack.trans top, tg.trans (thread.trans req.caller.2.2.1)⟩,
    ⟨recv, len, ptr.trans grant.ptr⟩, mem, ?_, ?_, entered.origin.afterTrueWith after
      ⟨fs.trans (tls.trans req.caller.2.2.2.1), l.trans (lo.trans req.caller.2.2.2.2.1),
        h.trans (hi.trans req.caller.2.2.2.2.2)⟩⟩, after⟩
  · rw [mem]
    rfl
  exact (after.read (priorSpan (by decide))
    (separate (by decide) (by decide) (by decide))).trans entered.link

/-- With clear flags the fresh byte retains the original caller. -/
theorem TrueGrant.ready (grant : TrueGrant scratch k g) (req : TrueRequest signature t k)
    (entered : DispatchHandler a t signature) (code : CheckSigCode a.mem) :
    ∃ y, TrueReady a g y ∧ AcceptedKept t.mem y.mem :=
  grant.readyWith req entered code

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

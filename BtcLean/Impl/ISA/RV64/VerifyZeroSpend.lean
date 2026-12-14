import BtcLean.Impl.ISA.RV64.VerifyZeroFrame
import BtcLean.Impl.ISA.Spend.Constants

/-!
  # The RV64 VerifyScript return for OP_0

  For an empty unlocking script and a one-byte OP_0 locking script,
  EvalScript succeeds twice. The verifier rejects the empty byte
  vector on the stack. It never examines the witness contents.

  Checked claims:
  * Four zero fills, one 24-byte allocation and the matching sized
    release are the only runtime transitions.
  * The verifier returns the selected input's Script verdict, reports
    eval-false when requested and restores the caller's saved registers.
  * The original caller retains its protected reads.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Copy (ViaCopy Success)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp fn guard canary data stop : Word} {live remaining : Word → Prop}
  {response : State → Option State}

/-- The only heap requests for OP_0 are one element allocation from
the copy helper and its sized release from the outer verifier. The
contract begins after the four resolved fills at the actual call. -/
def ZeroHeap (p : Permissions) (live remaining : Word → Prop) (fn : Word)
    (response : State → Option State) (bias sp guard : Word) (r : Nat → Word)
    (m : Memory) : Prop :=
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
    EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s →
    StackCopy.Runtime p live response (bias + coreRV64EvalScriptBase + -0x4b752)
      (child sp + -112) s ∧
    ∀ fresh mid, ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s mid →
      StackMove.Allocation live p fresh → mid.pc = bias + coreRV64VerifyScriptBase + 448 →
      ∀ call, Request p (bias + coreRV64VerifyScriptBase) sp 472 fresh 24 mid call →
        ∃ back, response call = some back ∧ GetOp.Resumes remaining call back

/-- After the locking interpreter returns one empty item, the linked
verifier observes false, releases that element and reports status two
when requested. The saved registers and disjoint live reads survive. -/
theorem Zero.finish {s t : State} {fresh : Word}
    (zero : Zero p live remaining m bias sp guard canary r)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (heap : ZeroHeap p live remaining fn response bias sp guard r m)
    (path : Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (intact : Intact r sp canary m s.mem)
    (via : ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t)
    (done : Success p live s.regs s.mem (child sp) fresh t) :
    ∃ mid back, CheckedTrace p t mid ∧
      ViaDelete p remaining response (bias + coreRV64VerifyScriptBase) sp 472 fresh 24 mid back ∧
      Returns p back (fun out => out.pc = r 1 ∧ GetOp.Restored r out.regs ∧
        out.regs 10 = 0 ∧ (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
        ∀ a k, Span remaining a k → DisjointRead (child sp + -112) 112 a k →
          Outside sp (r 15) a k → readLE out.mem a k = readLE m a k) := by
  have release := (heap s path call).2
  obtain ⟨text, exec, copy, slot, cleanup⟩ :=
    zero.cleanup loaded frames env stack link call intact via done
  have aligned : sp.toNat % 8 = 0 := by have := cleanup.aligned; omega
  obtain ⟨u, scan, choice⟩ := testZero call done frames.1 aligned text exec
  have releases : ∀ start, CheckedTrace p u start →
      start.pc = bias + coreRV64VerifyScriptBase + 380 →
      Releases p remaining response (bias + coreRV64VerifyScriptBase) sp fresh 0 0 start := by
    intro start prior _
    constructor
    · intro _ ask
      exact (ask.2.2.2.2.2.2 rfl).elim
    intro mid payload dest
    rw [Payload, ite_eq_left rfl] at payload
    exact release fresh mid (ViaNew.append via ((scan.trans prior).trans payload)) done.2.2.2.1 dest
  obtain ⟨mid, back, rest, drop, last, out, tail, ret, final, addr, saved, no, code, keep⟩ :=
    returnFalse cleanup choice copy (zeroItem call done) slot releases
  refine ⟨mid, back, scan.trans rest, drop, last, out, tail,
    ret, final, addr, saved, no, code, ?_⟩
  intro a k span below away
  have prior := zeroRead call done (span.mono zero.subset) below away
  rw [keep.read span, ← intact.1 _ _ away, ← prior]
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (away.2.2 absent).read_store]

/-- For a selected input with an empty unlocking script and a coin
locked with OP_0, the linked verifier returns false and agrees with
scriptCheck for every witness. It leaves status two when requested. -/
theorem returns_zero {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0])
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop [0])
    (zero : Zero p live remaining m bias sp guard canary r)
    (heap : ZeroHeap p live remaining fn response bias sp guard r m) :
    ∃ s t mid back fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t ∧
      Success p live s.regs s.mem (child sp) fresh t ∧ CheckedTrace p t mid ∧
      ViaDelete p remaining response (bias + coreRV64VerifyScriptBase) sp 472 fresh 24 mid back ∧
      Returns p back (fun out => out.pc = r 1 ∧ GetOp.Restored r out.regs ∧
        out.regs 10 = 0 ∧
        out.regs 10 = (if BtcLean.Script.scriptCheck flags coins i tx then 1 else 0) ∧
        (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
        ∀ a k, Span remaining a k → DisjointRead (child sp + -112) 112 a k →
          Outside sp (r 15) a k → readLE out.mem a k = readLE m a k) := by
  rw [Spend.scriptCheck_zero flags ordered selected spent sig pk]
  obtain ⟨s, path, call, _, _, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have inputs := zero.inputs env call intact
  have alloc := (heap s path call).1
  have pc := call.1
  rw [eval_location] at pc
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by
    rw [← pc]
  have policy : s.regs 12 &&& 64 = 0 := by rw [call.2.2.2.2.1, minimal]
  have result := Eval.Copy.returns_zero prog inputs policy (by rw [entry]; exact alloc)
  rw [entry] at result
  obtain ⟨before, t, fresh, run, _, step, done⟩ := result
  have via := ViaNew.append run (.single step)
  obtain ⟨mid, back, rest, drop, last, out, tail, ret, final, addr, saved, no, code, keep⟩ :=
    zero.finish loaded frames env stack link heap path call intact via done
  exact ⟨s, t, mid, back, fresh, path, via, done, rest, drop, last, out, tail, ret, final,
    addr, saved, no, no, code, keep⟩

end BtcLean.Impl.ISA.RV64.Verify

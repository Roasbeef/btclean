import RattleSuffixCycles
import RattleSuffixDispatch

/-!
  # The selected Core return after a truncated suffix

  The checked caller retains the interpreter return, array request,
  reply and terminal state. Pair the initial failure branch and the
  final array release with Rattle. The intervening payload releases
  use the checked btclean trace.

  Checked claims:
  * Seven cycles recover the occupied stack on the checked path.
  * The final request and return use the actual allocation and reply.
  * Any eligible transaction input has such a paired return.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle.FullSuffix

open BtcLean.Impl.Btcd.RiscV (readLE)
open SpendImages (coreAMD64VerifyScriptBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Core.Legacy (image)
open Core.FullUnlock (install)
open Script (Token)
open VerifyWitness (sp)
open _root_.X86.Decode (Dialect)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {out : State}

/-- The first seven cycles after the failed interpreter return read
the occupied stack bounds. The checked trace continues from that
first comparison to the state used by the payload loop. -/
def Dispatched (h : Eval.Payload.Sequence.Mark) (t u : State) : Prop :=
  t.pc = coreAMD64VerifyScriptBase + 324 ∧ t.fsBase = 0x6000 ∧
  ∃ v, CheckedTrace permissions t v ∧ v.pc = coreAMD64VerifyScriptBase + 750 ∧
    Leaving sp h.array (stackEnd h.array h.items) false v.regs ∧
    v.mem = t.mem ∧ v.fsBase = t.fsBase ∧ CheckedTrace permissions v u ∧
    ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
      ∀ f : _root_.X86.Flags,
        let q := entryRegs t f
        let post := Realizes true bias q v
        RamRun bias post (ramImage bias t.mem) (cycles d.cpu 7 q) ∧ ∃ ram r, post ram r

/-- The checked failure path supplies both the original interpreter
return and the processor entry for the occupied stack branch. -/
theorem dispatchPrefix [supplied : Core.CallerMemory (BitVec 64)]
    {sig pk : List UInt8} {s t u : State} {h : Eval.Payload.Sequence.Mark}
    (short : sig.length ≤ 10000) (small : pk.length ≤ 10000)
    (start : Full.FailedPrefix flags (Full.memory sig pk) sig s h t)
    (path : CheckedTrace permissions t u) (addr : u.pc = coreAMD64VerifyScriptBase + 750) :
    Dispatched h t u := by
  obtain ⟨env, main, _⟩ := start.cleanup (Full.context short small)
    (Full.original short small).2 (Full.resources short small flags)
  obtain ⟨_, _, _, _, call, _, _, _, _, _, done⟩ := start
  obtain ⟨_, _, top, bp, _⟩ := call.1
  obtain ⟨rsp, _, rbp, _⟩ := done.restored
  rw [top, BitVec.add_assoc] at rsp
  have stop := main.header.2.1
  rw [BitVec.add_assoc] at stop
  obtain ⟨v, trace, run, pc, tls, leave, same, tail⟩ := dispatch env.code.1 env.access
    (by decide) rsp (rbp.trans bp) done.no main.header.1 stop env.code.2.1 done.pc path addr
  refine ⟨done.pc, done.tls, v, trace, pc, leave, same, tls, tail, ?_⟩
  intro d bias cpu page f
  have entry := realizes_entry (tls := true) { t with flags := .unknown } bias f rfl
    (by change t.pc.toNat < _; rw [done.pc]; decide)
    (by intro _; change t.fsBase.toNat < _; rw [done.tls]; decide)
  have reached := run cpu page entry
  exact ⟨reached, reached.result⟩

/-- The failure branch and the last array release use the same checked
caller path. The payload loop connects the two processor fragments. -/
def Paired (flags : Script.Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (out : State) : Prop :=
  let sig := input.scriptSig.code.val
  let base := flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty []
    coin.output.scriptPubKey.code.val
  Full.SuffixOutcome flags tx i input coin out ∧
    ∃ s h t u pre call back,
      Full.FailedPrefix flags (install base sig) sig s h t ∧
      Dispatched h t u ∧ u.pc = coreAMD64VerifyScriptBase + 750 ∧
      Full.Payloads h.array h.count h.items u pre ∧ Full.LastArray flags h.array h.count
        pre call back ∧ RetireRun flags false back out ∧
      ReleaseCycles flags h.array h.count pre call back out

/-- For bounded scripts the checked outcome supplies every processor
segment and the observed status 15 on the same return state. -/
theorem liftRun (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (checked : Full.SuffixOutcome flags tx i input coin out) :
    Paired flags tx i input coin out := by
  obtain ⟨_, _, _, path, pc, _, _, _, status⟩ := id checked
  obtain ⟨s, h, t, u, pre, call, back, start, before, addr, drops, last, ret, _⟩ := path
  have run := retire last ret pc
  let supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have branch := dispatchPrefix (flags := flags) short small start before addr
  exact ⟨checked, s, h, t, u, pre, call, back, start, branch, addr, drops, last, run,
    execute last run status⟩

/-- For every selected input with an incomplete read after one to
1,000 bounded nonempty pushes, the checked caller and both tested
processors agree on the return state and physical status word. -/
theorem core_suffix (flags : Script.Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length)
    (depth : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (invalid : ¬Spend.Parses input.scriptSig.code.val)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    ∃ out, Paired flags tx i input coin out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧
      (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  obtain ⟨out, run⟩ := Full.suffix flags limits selected pos depth bounds invalid short small
  obtain ⟨_, _, _, _, pc, _, _, no, status⟩ := id run
  exact ⟨out, liftRun short small run, pc, no, status⟩

#assert_axioms Dispatched
#assert_axioms dispatchPrefix
#assert_axioms Paired
#assert_axioms liftRun
#assert_axioms core_suffix

end BtcLean.Impl.ISA.X86.Rattle.FullSuffix

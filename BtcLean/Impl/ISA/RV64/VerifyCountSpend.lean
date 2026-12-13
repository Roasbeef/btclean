import BtcLean.Impl.ISA.RV64.VerifyCountData
import BtcLean.Impl.ISA.RV64.VerifyCountFinish
import BtcLean.Impl.ISA.Spend.OverCount

/-!
  # Core RV64 agreement on an operation-count rejection

  Both scripts are represented at VerifyScript entry. The unlocking
  script is empty. After 201 OP_NOPs the next opcode is above OP_16.
  It fails before interpreter dispatch, stack truth or witness tests.

  Checked claims:
  * For any remaining bytes within the base script size limit the
    verifier returns the selected transaction input's Script verdict.
  * Only the four resolved memset calls need external responses.
  * The caller receives status 6 if requested, its saved registers
    and all reads outside the three stack frames and error slot.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary data stop : Word} {op : UInt8} {tail : List UInt8}
  {response : State → Option State}

/-- On an empty unlocking script and a locking script beginning with
201 OP_NOPs and another counted opcode, the pinned verifier returns
false in agreement with scriptCheck for the selected input. -/
theorem returns_overCount {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = List.replicate 201 97 ++ op :: tail)
    (high : 96 < op.toNat) (size : 202 + tail.length ≤ 10000)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      data stop (List.replicate 201 97 ++ op :: tail))
    (apart : DisjointRead (child sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data (202 + tail.length))
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15)) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (fun t => CountRejected sp r m t ∧
        (t.regs 10 != 0) = BtcLean.Script.scriptCheck flags coins i tx) := by
  obtain ⟨s, path, call, _, _, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have inputs := constants.inputs frames env call intact
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have run := Eval.returns_overCount prog inputs
    (by rw [call.2.2.2.1]; exact apart) readable size high
  rw [entry] at run
  obtain ⟨before, t, body, _, step, failed⟩ := run
  have trace := body.tail step
  obtain ⟨last, u, rest, ret, back, result⟩ :=
    finishCount loaded frames env stack link call intact prog.reader.key.2.1 trace failed
  refine ⟨s, path, last, u, trace.trans rest, ret, back, result, ?_⟩
  rw [result.2.2.1, Spend.scriptCheck_overCount flags ordered selected spent sig pk high size]
  rfl

end BtcLean.Impl.ISA.RV64.Verify

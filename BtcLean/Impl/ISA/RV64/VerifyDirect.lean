import BtcLean.Impl.ISA.RV64.VerifyFirst
import BtcLean.Impl.ISA.RV64.EvalDirect
import BtcLean.Impl.ISA.Spend.DirectError

/-!
  # OP_RETURN and OP_CHECKSIGADD in the first nonempty script on RV64

  Checked claims:
  * Either opcode at the start of the first nonempty script makes
    the linked verifier return false as specified by scriptCheck.
  * It reports status 3 for OP_RETURN or 15 for base OP_CHECKSIGADD
    when requested and restores the caller's registers and frame.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary data stop : Word} {op : UInt8} {tail : List UInt8}
  {response : State → Option State}


/-- The linked base verifier rejects an immediate OP_RETURN or
OP_CHECKSIGADD in either script for any suffix within the size limit. -/
theorem returns_direct {object : Word} {fills : List Word} {code : Nat}
    {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (place : FirstAt p m r sp input coin op tail object fills)
    (bad : (op = 106 ∧ code = 3) ∨ (op = 186 ∧ code = 15))
    (size : (op :: tail).length ≤ 10000)
    (table : Text.Mapped (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch m)
    (safe : Outside sp (r 15) (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : DisjointRead (child sp + -112) 112
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : op.toNat - 79 ≤ 107 → DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 +
        BitVec.ofNat 64 (4 * (op.toNat - 79))) 4)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (script : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard object
      data stop (op :: tail)) :
    ∃ s, Memset.Via p fn response fills
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (fun t => LockingRejected (BitVec.ofNat 64 code) sp r m t ∧
        (t.regs 10 != 0) = BtcLean.Script.scriptCheck flags coins i tx) := by
  obtain ⟨s, path, pc, record, call, site, fields, intact⟩ :=
    reachFirst place loaded frames env runtime ready stack off
  have even : pc &&& ~~~1 = pc := by rcases site with h | h <;> rw [h] <;> decide
  have prog := script.programAt loaded frames env call even fields intact.1
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have run := Eval.returns_direct prog size bad (intact.1.mapped safe table)
    ⟨safe.2.1, fields.outside safe⟩ reader read
  rw [entry] at run
  obtain ⟨before, t, body, _, step, failed⟩ := run
  have trace := body.tail step
  obtain ⟨last, u, rest, ret, back, result⟩ :=
    finishFailedAt loaded frames env stack link call site intact prog.reader.key.2.1
      trace failed
      (failureFrameAt env fields intact failed)
  refine ⟨s, path, last, u, trace.trans rest, ret, back, result, ?_⟩
  have which : input.scriptSig.code.val = op :: tail ∨
      (input.scriptSig.code.val = [] ∧ coin.output.scriptPubKey.code.val = op :: tail) := by
    rcases place with ⟨sig, _⟩ | ⟨sig, pk, _⟩
    · exact .inl sig
    exact .inr ⟨sig, pk⟩
  rw [result.2.2.1, Spend.scriptCheck_direct flags ordered selected spent which bad size]
  rfl

end BtcLean.Impl.ISA.RV64.Verify

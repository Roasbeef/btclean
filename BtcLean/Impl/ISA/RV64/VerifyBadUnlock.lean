import BtcLean.Impl.ISA.RV64.VerifyCountFinish
import BtcLean.Impl.ISA.RV64.EvalDisabled
import BtcLean.Impl.ISA.RV64.EvalInvalid
import BtcLean.Impl.ISA.RV64.EvalMalformed
import BtcLean.Impl.ISA.RV64.EvalStackError
import BtcLean.Impl.ISA.Spend.BadUnlock

/-!
  # Rejecting a nonempty unlocking script on Core RV64

  Verification runs scriptSig first. With SIGPUSHONLY off the
  verifier can enter this interpreter directly after initializing
  its stacks and first execution record.

  Checked claims:
  * If the first token fails as described by FirstFailure, the
    verifier returns false in agreement with the selected input.
  * Only the two resolved zero fills for the first call require
    external responses. The verifier skips the locking script.
  * The optional status is 15, 16 or 17 as appropriate. The caller
    recovers its saved registers and all reads outside the three
    stack frames and optional status.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary data stop : Word} {op : UInt8} {tail : List UInt8}
  {response : State → Option State}

/-- The pinned verifier rejects a first-token failure in the selected
input's unlocking script for every locking script and witness. -/
theorem returns_badUnlock {code : Nat} {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (bad : Spend.FirstFailure op tail code)
    (size : (op :: tail).length ≤ 10000)
    (table : Text.Mapped (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch m)
    (safe : Outside sp (r 15) (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : DisjointRead (child sp + -112) 112
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : 78 < op.toNat → op.toNat - 79 ≤ 107 → DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 +
        BitVec.ofNat 64 (4 * (op.toNat - 79))) 4)
    (load : DataAccess p.readable (bias + coreRV64EvalScriptBase + 0x2ab478#64) 8)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (readable : Span p.readable data (op :: tail).length)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop (op :: tail)) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (fun t => LockingRejected (BitVec.ofNat 64 code) sp r m t ∧
        (t.regs 10 != 0) = BtcLean.Script.scriptCheck flags coins i tx) := by
  obtain ⟨s, path, call, intact⟩ := reachSig loaded frames env runtime ready stack off
  have ⟨_, _, dst, _, _, _, _, dataField, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl dataField, status⟩
  have prog := unlock.programAt loaded frames env call (by decide) fields intact.1
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have run : Returns p ⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩
      (Eval.Failed (BitVec.ofNat 64 code) s.regs s.mem (child sp)) := by
    rcases bad with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Eval.returns_malformed prog readable size h
    · exact Eval.returns_disabled prog size h
    · exact Eval.returns_invalid prog size h (intact.1.mapped safe table)
        ⟨safe.2.1, fields.outside safe⟩ reader (read h.decode.1)
    obtain ⟨header, aligned, separate, lower, empty⟩ :=
      emptyMainStack frames env dst fields intact.2.1
    exact Eval.returns_underflow prog size h (intact.1.mapped safe table)
      ⟨safe.2.1, fields.outside safe⟩ reader (read (Spend.stackUser_range h).1)
      header aligned separate lower empty load
  rw [entry] at run
  obtain ⟨before, t, body, _, step, failed⟩ := run
  have trace := body.tail step
  obtain ⟨last, u, rest, ret, back, result⟩ :=
    finishFailedAt loaded frames env stack link call (.inl rfl) intact prog.reader.key.2.1
      trace failed
      (failureFrameAt env fields intact failed)
  refine ⟨s, path, last, u, trace.trans rest, ret, back, result, ?_⟩
  rw [result.2.2.1, Spend.scriptCheck_badUnlock flags ordered selected spent sig bad size]
  rfl

end BtcLean.Impl.ISA.RV64.Verify

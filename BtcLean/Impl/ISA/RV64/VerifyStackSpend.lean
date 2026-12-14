import BtcLean.Impl.ISA.RV64.EvalStackError
import BtcLean.Impl.ISA.RV64.VerifyCountFinish
import BtcLean.Impl.ISA.Spend.Underflow

/-!
  # Core RV64 agreement on an empty main stack error

  Both scripts are represented at VerifyScript entry. The unlocking
  script is empty. The first locking opcode needs at least
  one main stack item. It reaches the underflow branch immediately.

  Checked claims:
  * For any such bytes within the base script size limit the
    verifier returns the selected transaction input's Script verdict.
  * Only the four resolved memset calls need external responses.
  * The caller receives status 17 if requested, its saved registers
    and all reads outside the three stack frames and error slot.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary data stop : Word} {op : UInt8} {tail : List UInt8}
  {response : State → Option State}

/-- On an empty unlocking script and an initial stack operation
in the locking script, the pinned verifier returns
false in agreement with scriptCheck for the selected input. -/
theorem returns_underflow {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (bad : op ∈ Spend.stackUsers)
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
    (load : DataAccess p.readable (bias + coreRV64EvalScriptBase + 0x2ab478#64) 8)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      data stop (op :: tail)) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (fun t => LockingRejected 17 sp r m t ∧
        (t.regs 10 != 0) = BtcLean.Script.scriptCheck flags coins i tx) := by
  obtain ⟨s, path, call, _, _, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have ⟨_, _, dst, _, _, _, _, dataField, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inr dataField, status⟩
  have run : Returns p ⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩
      (Eval.Failed 17 s.regs s.mem (child sp)) := by
    refine Eval.returns_underflow prog size bad (intact.1.mapped safe table)
      ⟨safe.2.1, fields.outside safe⟩ reader read ?_ ?_ ?_ ?_ ?_ load
    · rw [dst]
      exact frames.1.field 56 24 (by decide)
    · rw [dst, BitVec.toNat_add]
      have := frames.2.2.1
      change (sp.toNat + 56) % 2 ^ 64 % 8 = 0
      omega
    · rw [dst]
      refine ⟨(child_apart sp).field 56 24 (by decide), ?_⟩
      unfold Eval.Outside
      rw [dataField, status, BitVec.add_assoc, BitVec.add_assoc]
      exact ⟨DisjointRead.atOffsets _ (by decide), DisjointRead.atOffsets _ (by decide),
        fun nz => (env.status nz).2.1.field 56 24 (by decide)⟩
    · rw [dst]
      exact (readerApart sp).field 56 24 (by decide)
    · rw [dst, BitVec.add_assoc]
      exact intact.2.1.2.1.trans intact.2.1.1.symm
  rw [entry] at run
  obtain ⟨before, t, body, _, step, failed⟩ := run
  have trace := body.tail step
  obtain ⟨last, u, rest, ret, back, result⟩ :=
    finishFailed loaded frames env stack link call intact prog.reader.key.2.1 trace failed
      (failureFrame env call intact failed)
  refine ⟨s, path, last, u, trace.trans rest, ret, back, result, ?_⟩
  rw [result.2.2.1, Spend.scriptCheck_underflow flags ordered selected spent sig pk bad size]
  rfl

end BtcLean.Impl.ISA.RV64.Verify

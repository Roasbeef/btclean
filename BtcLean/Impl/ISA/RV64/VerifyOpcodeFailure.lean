import BtcLean.Impl.ISA.RV64.VerifyFirst
import BtcLean.Impl.ISA.RV64.VerifyCountData
import BtcLean.Impl.ISA.RV64.EvalOpcodeFailure
import BtcLean.Impl.ISA.Spend.Nops

/-!
  # Base opcode failure after OP_NOPs in either script on RV64

  Checked claims:
  * In either script a failing opcode after up to 201 OP_NOPs
    rejects the selected input regardless of the remaining bytes.
  * The original caller receives the first applicable status
    and recovers its saved registers and protected memory.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary data stop : Word} {op : UInt8} {tail : List UInt8}
  {response : State → Option State}

/-- A failing opcode after up to 201 OP_NOPs in the first nonempty
script returns false and agrees with the selected input's scriptCheck. -/
theorem returns_opcodeFailure {object : Word} {fills : List Word} {count code : Nat}
    {first : UInt8} {rest : List UInt8}
    {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (place : FirstAt p m r sp input coin first rest object fills)
    (shape : first :: rest = List.replicate count 97 ++ op :: tail)
    (limit : count ≤ 201) (bad : Spend.OpcodeFailure op code)
    (size : (first :: rest).length ≤ 10000)
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15))
    (read : Eval.CopiesOpcode op count → op.toNat - 79 ≤ 107 → DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 +
        BitVec.ofNat 64 (4 * (op.toNat - 79))) 4)
    (apart : DisjointRead (child sp + -112) 112 object 32)
    (readable : Span p.readable data (first :: rest).length)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (script : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard object
      data stop (first :: rest)) :
    ∃ s, Memset.Via p fn response fills
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (fun t => LockingRejected
        (BitVec.ofNat 64 (Spend.failureStatus count op code)) sp r m t ∧
        (t.regs 10 != 0) = BtcLean.Script.scriptCheck flags coins i tx) := by
  obtain ⟨s, path, pc, record, call, site, fields, intact⟩ :=
    reachFirst place loaded frames env runtime ready stack off
  have even : pc &&& ~~~1 = pc := by rcases site with h | h <;> rw [h] <;> decide
  have prog := script.programAt loaded frames env call even fields intact.1
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have inputs := constants.inputsAt (s := s) frames env call.2.2.1 fields intact
  have empty := (emptyMainStack frames env call.2.2.1 fields intact.2.1).2.2.2.2
  have run := Eval.returns_opcodeFailure prog inputs empty (by rw [call.2.2.2.1]; exact apart)
    readable size shape limit bad read
  rw [entry] at run
  obtain ⟨before, t, body, _, step, failed⟩ := run
  have trace := body.tail step
  obtain ⟨last, u, cleanup, ret, back, result⟩ :=
    finishFailedAt loaded frames env stack link call site intact prog.reader.key.2.1
      trace failed
      (failureFrameAt env fields intact failed)
  refine ⟨s, path, last, u, trace.trans cleanup, ret, back, result, ?_⟩
  have which : input.scriptSig.code.val = first :: rest ∨
      (input.scriptSig.code.val = [] ∧ coin.output.scriptPubKey.code.val = first :: rest) := by
    rcases place with ⟨sig, _⟩ | ⟨sig, pk, _⟩
    · exact .inl sig
    exact .inr ⟨sig, pk⟩
  rw [result.2.2.1, Spend.scriptCheck_opcodeFailure flags ordered selected spent which
    shape limit size bad]
  rfl

end BtcLean.Impl.ISA.RV64.Verify

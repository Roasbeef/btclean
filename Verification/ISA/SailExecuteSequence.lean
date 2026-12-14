import SailExecuteSequenceRAM
import SailExecuteReturn
import SailExecuteOverLimit
import BtcLean.Impl.ISA.Spend.SequenceBound

/-!
  # A selected btcd spend in ordinary Sail memory

  The concrete indexed input has a nil unlocking slice. The locking
  slice contains one through 1,001 nonempty data pushes. All flag bits
  are zero. The model supplies the four constructor allocations and
  the error conversions. Sail checks the client instructions between
  those responses through the public return.

  Checked claims:
  * The returned engine executes the original sequence. The top item
    determines the verdict through depth 1,000.
  * The first excess push returns error 16 before the Boolean pop.
  * The verdict agrees with the independent Script check on the
    selected input, including any such transaction in a block within
    the weight limit.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture

open BtcLean.Impl.ISA.SpendImages
open EngineWitness (old live respond returnedPtrs)
open EngineWitness.Sequence (memory regs)
open PushFixture (ram ordinary)
open Spend (PushSequence pushTruth)

set_option maxRecDepth 65536

variable {i : Nat} {bytes : List UInt8} {tokens : List Script.Token}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}

/-- The paired constructor and Execute use the same four allocations,
original locking bytes, and concrete Go responses. The excess return
contains the rejected depth and the copied error descriptor. -/
def PairedRun (i count : Nat) (bytes : List UInt8) (tokens : List Script.Token)
    (verdict : Bool) : Prop :=
  let m := memory i count bytes
  let r := regs i bytes
  let vm := EngineWitness.window 0
  let pair := EngineWitness.window 1
  let main := EngineWitness.window 2
  let alt := EngineWitness.window 3
  ∃ s t,
    NewEngine.Returned ram live respond old vm pair main alt r m 0 0 0 s ∧
    PairedConstructor ram live respond old vm pair main alt m r s ∧
    if tokens.length ≤ 1000 then
      PairedPush ram live m r old vm main 0x5000 bytes tokens s t ∧
      PairedTail ram live respond m r old vm main 0x5000 tokens verdict t
    else
      PairedExcess ram live m r old vm main 0x5000 bytes tokens s t ∧
      ∃ protect u, Execute.DepthLive live protect old vm ∧
        PairedConversion ram DepthText protect respond (btcdRV64EngineStepBase + 1284)
          16 0x5a8a0e 38 t u ∧
        PairedReturnIn ram DepthText u (Execute.DepthRejected live m old vm main
          0x5000 (r 27) bytes.length verdict)

/-- Up to 1,000 pushes, the ordinary paired return gives the
selected scriptCheck verdict without any machine hypotheses. -/
theorem agrees (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (depth : tokens.length ≤ 1000) :
    PairedRun i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨_, _, _, _, s, t, ret, built, pushes, tail⟩ :=
    paired_executeSpend ordinary .none ordered selected spent sig pk seq small depth nonempty
      (.inl rfl) (entry valid fit small) (machine valid fit seq small (depth.trans (by decide)))
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  refine ⟨s, t, ret, built, ?_⟩
  rw [ite_eq_left depth]
  exact ⟨pushes, tail⟩

/-- At the first excess depth the public return carries the stack
error. The independent Script check rejects the same input. -/
theorem agreesLimit (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) :
    Script.scriptCheck .none coins i tx = false ∧
      PairedRun i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨rejected, _, _, _, _, s, t, protect, u, built, ret, path, live, copy, answer⟩ :=
    paired_executePushOverLimit ordinary .none ordered selected spent sig pk seq small depth
      (entry valid fit small) (machine valid fit seq small (by omega)).toLimit
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  refine ⟨rejected, s, t, ret, built, ?_⟩
  rw [ite_eq_right (by omega : ¬tokens.length ≤ 1000)]
  exact ⟨path, protect, u, live, copy, answer⟩

/-- The concrete paired run accepts exactly when the depth is legal
and the last payload is true under Script's Boolean conversion. -/
theorem agree (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    Script.scriptCheck .none coins i tx = (decide (tokens.length ≤ 1000) && pushTruth tokens) ∧
      PairedRun i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) := by
  by_cases depth : tokens.length ≤ 1000
  · refine ⟨?_, agrees fit ordered selected spent sig pk seq small nonempty depth⟩
    rw [Spend.scriptCheck_pushSequence .none ordered selected spent sig pk seq small depth]
    simp [depth, Script.Flags.none]
  obtain ⟨reject, path⟩ := agreesLimit fit ordered selected spent sig pk seq small (by omega)
  exact ⟨by simp [depth, reject], path⟩

/-- The block weight bound suffices for the caller's input array.
Every selected input with the indicated scripts has a paired run. -/
theorem agree_of_weight {b : BtcLean.Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    PairedRun i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) :=
  (agree (Spend.SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    seq small nonempty limit).2

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture.agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture.agreesLimit
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture.agree
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture.agree_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture

import BtcLean.Impl.ISA.RV64.EngineWitnessSequence
import BtcLean.Impl.ISA.RV64.ExecutePushOverLimit

/-!
  # The first excess push in the concrete RV64 btcd caller

  The same 1,003-slot main stack accommodates the first 1,001
  pushes. Step detects the excess depth before the final stack
  test. Its error conversion uses the existing responder and the
  three saved links inside the protected execution frame.

  Checked claims:
  * The concrete caller supplies all constructor and depth-error
    entry conditions, including the reached conversion contract.
  * Execute returns error 16 and agrees with the selected input's
    Script rejection, regardless of the last payload's truth.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV

/-- The ordinary entry protects every link and image needed to return
the stack-depth error. Its first conversion contract suffices. -/
theorem PushSequenceEntry.toLimit {p : Permissions} {live : Word → Prop}
    {respond : State → Option State} {m : Memory} {r : Nat → Word} {old ra : Word}
    {i count depth : Nat} {pk : List UInt8}
    {e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0}
    (ordinary : PushSequenceEntry p live respond m r old ra e pk depth) :
    PushOverLimitEntry p live respond m r old ra e pk := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, parser, sig,
    pk, len, support, alloc, src, even, images, code, dispatch, table, box, _, link, ready⟩ :=
    ordinary
  refine ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, parser, sig,
    pk, len, support, alloc, src, even, images, code, dispatch, table,
    ⟨box.jump, box.convert, box.table⟩, link, ?_⟩
  intro vm pair main alt s ret
  obtain ⟨frame, array, during, saved, _, reply, _⟩ := ready vm pair main alt s ret
  exact ⟨frame, array, during, ⟨fun _ _ h _ => h.mono saved.original,
    by simpa using saved.stack.field 0 8 (by decide),
    saved.stack.field 256 8 (by decide), saved.stack.field 280 8 (by decide),
    saved.engine⟩, reply⟩

end BtcLean.Impl.ISA.RV64.Execute

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Sequence

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}

/-- The ordinary constructor, execution images and conversion
response also suffice for the first excess depth. -/
theorem limitMachine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) :
    PushOverLimitEntry permissions live respond (memory i count bytes) (regs i bytes) old
      0x5000 (entry (ordered valid fit small) valid fit) bytes :=
  (machine valid fit seq small (by omega)).toLimit

/-- With WITNESS off in the machine, the linked constructor and
Execute return the depth error for the selected 1,001 pushes.
The independent Script check rejects for every flag combination. -/
theorem agreesLimit (flags : Script.Flags) {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    PushOverLimitRun permissions live respond (memory i tx.body.inputs.val.length bytes)
      (regs i bytes) old 0 0 0x5000 bytes tokens (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_pushSequenceOverLimit flags ordered selected spent sig pk seq small depth
    (entry (Sequence.ordered valid fit small) valid fit) (limitMachine valid fit seq small depth)

end BtcLean.Impl.ISA.RV64.EngineWitness.Sequence

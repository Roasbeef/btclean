import BtcLean.Impl.ISA.Spend.NumberSuffixAgreement
import BtcLean.Impl.ISA.RV64.ExecuteNumberSuffixAbsent
import BtcLean.Impl.ISA.X86.ExecuteNumberSuffixAbsent

/-!
  # Four linked acceptances with witness checking enabled

  The selected input has an empty scriptSig and an empty witness.
  The locking script starts with OP_1 through OP_16 and has zero
  through 201 trailing OP_NOPs. All four entries enable P2SH and
  WITNESS. Both btcd constructors inspect the selected witness
  length and both Core verifiers test the witness vector for emptiness.

  Checked claims:
  * Both btcd constructors return an initialized engine. Execute
    consumes the script on that engine and returns a nil error.
  * Both Core verifiers and both btcd runs return the true verdict
    of scriptCheck for the same selected input and spent script.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Impl.Btcd
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)

set_option maxRecDepth 65536

/-- With P2SH and WITNESS on, an empty selected scriptSig and
witness, and a positive constant followed by at most 201 OP_NOPs,
all four checked runs agree with the true verdict of scriptCheck. -/
theorem agree_numberSuffixAbsent {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n count : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (hash : flags.p2sh = true) (on : flags.witness = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp vrlow fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.NumberSuffixAbsentEntry count pr keepR runR mr gr grsp grlink er op n flags)
    (goX : X86.Execute.NumberSuffixAbsentEntry count px keepX runX mx gx fg gxsp gxfs gxlink
      ex op n flags)
    (coreR : RV64.Verify.NumberSuffixEntry count cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn
      op n flags (tx.inputWitness i))
    (coreX : X86.Verify.NumberSuffixEntry count cx liveX endX coreRunX nx vx fv vxbias vxsp low
      vxfs ret op n flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = true ∧
      RV64.Execute.PositiveRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
      X86.Execute.PositiveRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict ∧
      RV64.Verify.PositiveRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn n verdict ∧
      X86.Verify.PositiveRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret
        n verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scriptCheck_numberSuffix flags ordered selected spent sig pk limit pos bound opcode,
      on, empty]
    rfl
  · exact RV64.Execute.returns_numberSuffixAbsent flags ordered selected spent sig pk
      limit pos bound opcode on hash empty er goR
  · exact X86.Execute.returns_numberSuffixAbsent flags ordered selected spent sig pk
      limit pos bound opcode on hash empty ex goX
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, unlock, locking, reach, keep, readable, object, script, read, table, safe,
      reader, status, num, suffix, heap⟩ := coreR
    exact RV64.Verify.returns_numberSuffix (flags := flags) ordered selected spent sig pk
      limit pos bound opcode loaded frames env runtime ready stack link off unlock locking reach
      keep readable object script read table safe reader status num suffix heap
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, unlock, locking, inputs, num, suffix,
    heap⟩ := coreX
  exact X86.Verify.returns_numberSuffix (flags := flags) ordered selected spent sig pk
    limit pos bound opcode ctx warm stack link off unlock locking inputs num suffix heap

end BtcLean.Impl.ISA.Spend

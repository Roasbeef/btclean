import BtcLean.Impl.ISA.RV64.CoreLegacyDigest
import BtcLean.Impl.ISA.RV64.WitnessHashJoin

/-!
  # The BIP143 digest call of an RV64 signature check

  Checked claims:
  * The digest condition of the checker holds for the WITNESS_V0 version
    if the caller supplies the prepared transaction hashes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash (Foreign zone below)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell sp data object tx amt cache : Word} {k need cap i : Nat}
  {code : List UInt8} {body : TxBody} {last : UInt8} {amount : UInt64} {post : State → Prop}

/-- SignatureHash meets the digest condition for a BIP143 signature. -/
theorem witnessDigest (cover : lib.Covers (CoreSha.library p)) (ses : Session p H lib S base cell)
    (frame : StackFrame S 61440 224 sp) (inside : Part (object, 32) S)
    (above : Apart (checkRange sp) (object, 32)) (align : object.toNat % 8 = 0)
    (held : HashHeld p H S base) (spend : HeldTx p H S base tx body)
    (valid : i < body.inputs.val.length) (money : HeldRange p H S base amt 8)
    (even : amt.toNat % 8 = 0) (value : readLE base amt 8 = amount.toBitVec)
    (cached : Core.Bip143.Cached (Held p H base) (0#64, S.2) S.1 base cache body) :
    DigestCall p H lib post S base k need sp object tx (word i) amt 1 cache
      (scriptBlocks data cap) data cap code last
      (Script.Sighash.witnessV0Body code amount body i last.toUInt32).bytes := by
  intro u m b q call a0 a1 a2 a3 a4 a5 a6 a7 work script next
  have linked := ses.code work
  have go := heldMove work frame
  have env := hashEnv ses frame linked
  have few := spend.object.inputCount
  have few2 := spend.object.outputCount
  have block : Part (hashBody sp + zone.1, zone.2) (checkRange sp) := by
    have := Part.at_ (s := checkRange sp) 56512#64 4928 (by norm_num [checkRange])
    rwa [show (checkRange sp).1 + 56512#64 = hashBody sp + below.1 by
      rw [hash_add]
      change sp - 61440#64 + 56512#64 = _
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
  have obj := hashScript frame work (fun r mem => List.mem_cons_of_mem _ mem)
    (foreign_of (ses.stack inside).1 (above.mono block)) script
  have part : Part (sp + 32#64, 32) S := frame.slot 32 32 (by decide)
  have dest := foreign_slot ses 32#64 part (by decide)
  have moved := spend.object.move go
  have first := go.read (spend.object.header.head 8 (by decide))
  have second := go.read (spend.object.header.field 24 8 (by decide))
  have rows {a : Word} (n j : Nat) (e : a.toNat % 8 = 0) (d : n % 8 = 0) :
      (a + word (n * j)).toNat % 8 = 0 := by
    have : n * j % 8 = 0 := by rw [Nat.mul_mod, d, Nat.zero_mul, Nat.zero_mod]
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨input, signed⟩ : ∃ x, body.inputs.val[i]? = some x := ⟨_, List.getElem?_eq_getElem valid⟩
  have request : Eval.WitnessHash.Request p (hashBody sp) cell u tx
      (readLE u.mem tx 8 + word (104 * i)) object data amt (sp + 32#64) cache i body input
      code amount last.toUInt32 := {
    pc := call.pc
    top := by
      rw [call.top]
      exact (BitVec.sub_add_cancel sp 832#64).symm
    env := env
    link := by
      rw [call.link]
      decide
    destArg := a0
    scriptArg := a1
    txArg := a2
    indexArg := by rw [a3, indexArgument_word (by omega)]; simp [word]
    typeArg := by rw [a4]; simp
    amountArg := a5
    version := a6
    cacheArg := a7
    cached := cached.move go
    operands := moved.operands signed obj (go.range _ _ money) ((go.read money).trans value)
    aligned := ⟨spend.even, rows 104 i (first ▸ spend.inputsEven) (by decide), align, even⟩
    inputGap := moved.inputGap
    inputCount := moved.inputCount
    outputGap := moved.outputGap
    outputCount := moved.outputCount
    output := fun _ out found => by
      obtain ⟨data, row⟩ := moved.output i out found
      exact ⟨_, data, rfl, rows 40 i (second ▸ spend.outputsEven) (by decide), row⟩
    thirteen := go.range _ _ held.thirteen
    inputInverse := (go.read held.thirteen).trans held.inputInverse
    five := go.range _ _ held.five
    outputInverse := (go.read held.five).trans held.outputInverse
    got := foreign_outer frame ses.slotRead.2 ses.slotAway
    gotEntry := ses.slot work
    guard := foreign_outer frame ses.tls.2 ses.away
    round := ses.tls.1
    write := (ses.stack part).2
    dest := dest
    apart := ⟨(ses.slotAway.mono part).reads, (ses.away.mono part).reads⟩ }
  refine ((Eval.WitnessHash.signatureHash request).widen cover).bind fun v ret => ?_
  obtain ⟨site, keep, left⟩ := hashBack frame call work ret
  exact next v site ret.digest keep left

end BtcLean.Impl.ISA.RV64.CoreSpend

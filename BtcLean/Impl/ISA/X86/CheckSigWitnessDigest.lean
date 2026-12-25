import BtcLean.Impl.ISA.X86.CheckSigHashBack

/-!
  # The BIP143 digest call of an x86-64 signature check

  Checked claims:
  * The digest condition of the checker holds for the WITNESS_V0 version
    if the caller supplies the prepared transaction hashes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp o data tx amt cache : Word} {k need cap i : Nat}
  {code : List UInt8} {body : TxBody} {last : UInt8} {amount : UInt64} {post : State → Prop}

/-- The low half of a small word is the word. -/
private theorem low_one {a : Word} (h : readLE m a 8 = 1) : readLE m a 4 = 1 := by
  simp only [readLE] at h ⊢
  bv_decide

/-- SignatureHash meets the digest condition for a BIP143 signature. -/
theorem witnessDigest (cover : lib.Covers (CoreSha.library p)) (ses : Session p H lib S base fs)
    (frame : StackFrame S 61440 224 sp) (inside : Part (sp + o, 32) S)
    (above : 4896 ≤ (o + 4920#64).toNat ∧ (o + 4920#64).toNat + 32 ≤ 2 ^ 64)
    (object : HeldTx p H S base tx body) (valid : i < body.inputs.val.length)
    (money : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 amt 8)
    (value : readLE base amt 8 = amount.toBitVec)
    (cached : Core.Bip143.Cached (Held p H base) (0#64, S.2) S.1 base cache body) :
    DigestCall p H lib post S base k need fs sp (sp + o) tx (word i) amt 1 cache
      (scriptBlocks data cap) data cap code last
      (Script.Sighash.witnessV0Body code amount body i last.toUInt32).bytes := by
  intro u m b q call df a7 a6 a2 a1 a8 a9 version stored work script next
  have linked := ses.code work
  have go := heldMove work frame
  have env := hashEnv ses frame linked
  have link := call.link
  have top : u.regs 4 = hashBody sp + 792#64 := by
    rw [call.top, hash_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have obj := hashScript frame work (fun r mem => List.mem_cons_of_mem _ mem)
    (foreign_slot ses o inside (by decide) above) script
  have dest := foreign_slot ses 48#64 (frame.slot 48 32 (by decide)) (by decide) (by decide)
  have moved := object.move go
  obtain ⟨input, signed⟩ : ∃ x, body.inputs.val[i]? = some x := ⟨_, List.getElem?_eq_getElem valid⟩
  have request : Eval.WitnessHash.Request p (hashBody sp) u tx
      (readLE u.mem tx 8 + word (104 * i)) (sp + o) data amt (sp + 48#64) cache i body input
      code amount last.toUInt32 := {
    pc := call.pc
    top := top
    env := env
    direction := df
    stack := by
      have := span_part ses.read ((hashFrame frame).slot 0 816 (by decide)) (by norm_num)
      simpa using this
    link := by
      rw [← top, link]
      decide
    version := by
      rw [hash_add]
      exact low_one version
    cacheArg := by
      rw [hash_add]
      exact stored
    cached := cached.move go
    tls := by rw [call.tls]; exact foreign_outer frame ses.tls ses.away
    destArg := a7
    scriptArg := a6
    txArg := a2
    indexArg := by rw [a1]; simp [word]
    typeArg := by rw [a8]; simp
    amountArg := a9
    operands := moved.operands signed obj (go.range _ _ money) ((go.read money).trans value)
    inputGap := moved.inputGap
    inputCount := moved.inputCount
    outputGap := moved.outputGap
    outputCount := moved.outputCount
    output := fun out _ found => by
      obtain ⟨data, row⟩ := moved.output i out found
      exact ⟨_, data, rfl, row⟩
    write := span_part ses.write (frame.slot 48 32 (by decide)) (by norm_num)
    dest := dest
    apart := by
      refine ⟨?_, ?_⟩
      · rw [hash_add]
        exact DisjointRead.atOffsets sp (by decide)
      · rw [call.tls]
        exact ((ses.away.mono (frame.slot 48 32 (by decide))).reads) }
  refine ((Eval.WitnessHash.signatureHash request).widen cover).bind fun v ret => ?_
  obtain ⟨site, keep, left⟩ := hashBack frame call work ret
  exact next v site ret.digest keep left

end BtcLean.Impl.ISA.X86.CheckSig

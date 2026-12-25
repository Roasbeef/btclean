import BtcLean.Impl.ISA.RV64.CoreHashFrame
import BtcLean.Impl.ISA.RV64.CoreLegacyJoin

/-!
  # The legacy digest call of an RV64 signature check

  Checked claims:
  * The digest condition of the checker holds for the BASE version, for
    every script code within the size bound.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash (Foreign zone below)

set_option maxRecDepth 65536

/-- The linked constants of SignatureHash, which the caller holds outside
the stack `S`. -/
structure HashHeld (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- The multiplier for the input count is a caller range. -/
  thirteen : HeldRange p H S base coreRV64InverseThirteenBase 8
  /-- It is the inverse of thirteen. -/
  inputInverse : readLE base coreRV64InverseThirteenBase 8 = 5675921253449092805
  /-- The multiplier for the output count is a caller range. -/
  five : HeldRange p H S base coreRV64InverseFiveBase 8
  /-- It is the inverse of five. -/
  outputInverse : readLE base coreRV64InverseFiveBase 8 = 14757395258967641293
  /-- The table entry of the constant legacy digest is a caller range. -/
  oneSlot : HeldRange p H S base coreRV64LegacyOneSlotBase 8
  /-- The entry holds the address of the constant. -/
  oneEntry : readLE base coreRV64LegacyOneSlotBase 8 = coreRV64LegacyOneBase
  /-- The constant is mapped. -/
  one : Mapped coreRV64LegacyOneBase coreRV64LegacyOne base
  /-- It is a caller range. -/
  oneRange : HeldRange p H S base coreRV64LegacyOneBase 32

/-- A transaction that the caller owns outside the shared stack. -/
structure HeldTx (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (tx : Word) (body : TxBody) : Prop where
  /-- The transaction with all of its records. -/
  object : Core.Legacy.Object (Held p H base) (0#64, S.2) S.1 base tx body
  /-- The transaction is aligned. -/
  even : tx.toNat % 8 = 0
  /-- So are the input records. -/
  inputsEven : (readLE base tx 8).toNat % 8 = 0
  /-- So are the output records. -/
  outputsEven : (readLE base (tx + 24#64) 8).toNat % 8 = 0

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell sp data object tx amount cache : Word} {k need cap i : Nat}
  {code : List UInt8} {body : TxBody} {last : UInt8} {post : State → Prop}
  {mine : List (Word × Nat)}

/-- A small index is its own 32-bit argument. -/
theorem indexArgument_word (small : i < 2 ^ 31) : indexArgument (word i) = word i :=
  X86.Counts.signed small

/-- SignatureHash meets the digest condition for a legacy signature. -/
theorem legacyDigest (cover : lib.Covers (CoreSha.library p)) (ses : Session p H lib S base cell)
    (frame : StackFrame S 61440 224 sp) (inside : Part (object, 32) S)
    (above : Apart (checkRange sp) (object, 32)) (align : object.toNat % 8 = 0)
    (held : HashHeld p H S base) (spend : HeldTx p H S base tx body)
    (valid : i < body.inputs.val.length) (small : code.length < 2 ^ 30) :
    DigestCall p H lib post S base k need sp object tx (word i) amount 0 cache
      (scriptBlocks data cap) data cap code last
      (Script.Sighash.legacyBody code body i last.toUInt32).bytes := by
  intro u m b q call a0 a1 a2 a3 a4 a5 a6 a7 work script next
  have linked := ses.code work
  have go := heldMove work frame
  have env := hashEnv ses frame linked
  have few := spend.object.inputCount
  have block : Part (hashBody sp + zone.1, zone.2) (checkRange sp) := by
    have := Part.at_ (s := checkRange sp) 56512#64 4928 (by norm_num [checkRange])
    rwa [show (checkRange sp).1 + 56512#64 = hashBody sp + below.1 by
      rw [hash_add]
      change sp - 61440#64 + 56512#64 = _
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
  have obj := hashScript frame work (fun r mem => List.mem_cons_of_mem _ mem)
    (foreign_of (ses.stack inside).1 (above.mono block)) script
  obtain ⟨ext, form⟩ := CoreLegacy.script_form obj
  have part : Part (sp + 32#64, 32) S := frame.slot 32 32 (by decide)
  have dest := foreign_slot ses 32#64 part (by decide)
  have apart {a : Word} {n : Nat} (own : HeldRange p H S base a n) :
      DisjointRead (sp + 32#64) 32 a n := by
    have := Apart.of_reads (r := (a, n)) own.2
    rw [BitVec.add_zero] at this
    exact (this.mono part).reads
  have body_ : StackFrame S 4096 832 (hashBody sp) :=
    ⟨(hashFrame frame).aligned, by
      have := hashBlock frame
      rwa [show hashBody sp + zone.1 = hashBody sp - BitVec.ofNat 64 4096 from
        (Eval.WitnessHash.below_eq _).symm] at this⟩
  have request : CoreLegacy.Request p (hashBody sp) cell (readLE base cell 8) u object data tx
      (sp + 32#64) code ext body i last := {
    pc := call.pc
    top := by
      rw [call.top]
      exact (BitVec.sub_add_cancel sp 832#64).symm
    link := by
      rw [call.link]
      decide
    reading := ⟨linked, env, body_.seen ses work, obj, align, small, ses.ends obj.payload.1, form⟩
    object := spend.object.move go
    txEven := spend.even
    inputsEven := (go.read (spend.object.header.head 8 (by decide))) ▸ spend.inputsEven
    outputsEven := (go.read (spend.object.header.field 24 8 (by decide))) ▸ spend.outputsEven
    version := a6
    destArg := a0
    scriptArg := a1
    txArg := a2
    indexArg := a3.trans (indexArgument_word (by omega))
    typeArg := a4
    valid := valid
    thirteen := go.range _ _ held.thirteen
    inputInverse := (go.read held.thirteen).trans held.inputInverse
    five := go.range _ _ held.five
    outputInverse := (go.read held.five).trans held.outputInverse
    oneSlot := go.range _ _ held.oneSlot
    oneEntry := (go.read held.oneSlot).trans held.oneEntry
    one := fun j lt => (go.at_ held.oneRange lt).trans (held.one j lt)
    oneRange := go.range _ _ held.oneRange
    write := (ses.stack part).2
    dest := dest
    apart := ⟨apart held.oneRange, (ses.slotAway.mono part).reads, (ses.away.mono part).reads⟩ }
  refine ((CoreLegacy.legacyHash request).widen cover).bind fun v ret => ?_
  obtain ⟨site, keep, left⟩ := hashBack frame call work ret
  exact next v site ret.digest keep left

end BtcLean.Impl.ISA.RV64.CoreSpend

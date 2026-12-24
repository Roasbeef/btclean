import BtcLean.Impl.ISA.X86.CheckSigHashBack
import BtcLean.Impl.ISA.X86.LegacyHashJoin

/-!
  # The legacy digest call of an x86-64 signature check

  Checked claims:
  * The digest condition of the checker holds for the BASE version, for
    every script code, transaction and hash type within the bounds.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Eval.WitnessHash (Foreign zone below here)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp data script tx amount cache : Word} {k need cap i : Nat}
  {code : List UInt8} {body : TxBody} {last : UInt8} {post : State → Prop}

/-- A transaction that the caller owns outside the shared stack. -/
abbrev HeldTx (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (tx : Word)
    (body : TxBody) : Prop :=
  Core.Legacy.Object (Held p H base) (0#64, S.2) S.1 base tx body

/-- SignatureHash meets the digest condition for a legacy signature. -/
theorem legacyDigest (cover : lib.Covers (CoreSha.library p)) (ses : Session p H lib S base fs)
    (frame : StackFrame S 61440 224 sp) (inside : Part (sp + 272#64, 32) S)
    (object : HeldTx p H S base tx body) (valid : i < body.inputs.val.length)
    (one : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne base)
    (oneRange : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 coreAMD64LegacyOneBase 32) :
    DigestCall p H lib post S base k need fs sp (sp + 272#64) tx (word i) amount 0 cache
      (scriptBlocks data cap) data cap code last
      (Script.Sighash.legacyBody code body i last.toUInt32).bytes := by
  intro u m b q call df a7 a6 a2 a1 a8 a9 version cached work script next
  have linked := ses.code work
  have go := heldMove work frame
  have env := hashEnv ses frame linked
  have link := call.link
  have top : u.regs 4 = hashBody sp + 792#64 := by
    rw [call.top, hash_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have obj := hashScript frame work (fun r mem => List.mem_cons_of_mem _ mem)
    (foreign_slot ses 272#64 inside (by decide) (by decide)) script
  have dest := foreign_slot ses 48#64 (frame.slot 48 32 (by decide)) (by decide) (by decide)
  have request : Eval.LegacyAny.Request p (hashBody sp) u (sp + 272#64) data tx (sp + 48#64)
      code body i last := {
    pc := call.pc
    top := top
    direction := df
    reading := ⟨linked, env, by rw [call.tls]; exact foreign_outer frame ses.tls ses.away, obj⟩
    object := object.move go
    stack := by
      have := span_part ses.read ((hashFrame frame).slot 0 816 (by decide)) (by norm_num)
      simpa using this
    link := by
      rw [← top, link]
      decide
    version := by
      rw [hash_add]
      exact version
    destArg := a7
    scriptArg := a6
    txArg := a2
    indexArg := a1
    typeArg := a8
    valid := valid
    one := fun j lt => (go.at_ oneRange lt).trans (one j lt)
    oneRange := go.range _ _ oneRange
    write := span_part ses.write (frame.slot 48 32 (by decide)) (by norm_num)
    dest := dest
    apart := by
      refine ⟨?_, ?_⟩
      · rw [hash_add]
        exact DisjointRead.atOffsets sp (by decide)
      · rw [call.tls]
        exact ((ses.away.mono (frame.slot 48 32 (by decide))).reads) }
  refine ((Eval.LegacyAny.legacyHash request).widen cover).bind fun v ret => ?_
  obtain ⟨site, keep, left⟩ := hashBack frame call work ret
  exact next v site ret.digest keep left

end BtcLean.Impl.ISA.X86.CheckSig

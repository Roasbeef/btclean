import BtcLean.Impl.ISA.X86.DeletionRun
import BtcLean.Impl.ISA.X86.PushRun
import BtcLean.Impl.ISA.X86.RemovalBlocks
import BtcLean.Impl.ISA.X86.RemovalNeeds

/-!
  # The whole call of removeSignature on x86-64

  Before the signature hash OP_CHECKSIG removes the signature from the script
  code.

  Checked claims:
  * For every script code below 2^31 bytes and every signature of at most 520
    bytes, the result is the one of FindAndDelete with the push of the
    signature.
  * The routine reports whether the script code became shorter.
  * The routine changes only its frame, the argument slots and new buffers.
-/

namespace BtcLean.Impl.ISA.X86.Removal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (findAndDelete pushEncoding)

variable {p : Permissions} {lib : Library} {H : GoHeap} {src item : Word} {depth cap : Nat}
  {I : Word → Prop} {start : Memory} {code sig : List UInt8} {s : State}

/-- The return addresses in the routine are canonical. -/
private theorem canonical {k : Nat} (small : k ≤ 168) : (here + word k).toNat < 2 ^ 47 := by
  have base : here.toNat = 0x78d4e0 := by decide
  rw [BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
  omega

/-- The heap bytes that one call takes. -/
def charge (H : GoHeap) (code sig : List UInt8) : Nat :=
  H.charge (pushEncoding sig).length + H.charge code.length

/-- Every run of removeSignature returns the script code without the push of
the signature. -/
theorem removeSignature_run {d : Nat}
    (enter : GoEnter p H depth 40 here btcdAMD64RemoveSignature I start s)
    (needs : Needs p lib H d I start) (deep : 184 + d ≤ depth)
    (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem src code.length)
    (stored : Stored src code s.mem) (bound : code.length < 2 ^ 31) (fits : code.length ≤ cap)
    (limit : cap < 2 ^ 63) (signature : Source p H ⟨s.regs 4, depth, 40⟩ s.mem item sig.length)
    (bytes : Stored item sig s.mem) (short : sig.length ≤ 520)
    (room : charge H code sig ≤ H.room s.mem) (ptr : s.regs 0 = src)
    (len : s.regs 3 = word code.length) (capAt : s.regs 1 = word cap) (itemAt : s.regs 7 = item)
    (count : s.regs 6 = word sig.length) :
    Served p lib (fun t => Back s t ∧
      Shortened p H src code (findAndDelete code (pushEncoding sig)) cap t.regs s.mem t.mem ∧
      (t.regs 7).truncate 8 = (if (findAndDelete code (pushEncoding sig)).length = code.length
        then 0 else 1) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] (charge H code sig) s.mem
        t.mem) s := by
  have low : layout.frame ≤ depth := (show 56 ≤ 184 + d by omega).trans deep
  have wide : 56 + (128 + d) ≤ depth := by omega
  have kept := Kept.opening (L := layout) (d := 128 + d) enter wide (by decide)
  have top : s.regs 4 - word 56 + word 56 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 56 + word 64 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 56 + word 56) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have user := needs.delete.user
  have script : Source p H ⟨s.regs 4 - word 56, 128 + d, layout.top⟩ s.mem src code.length :=
    source.callee (k := 56) enter.frame.held wide (show 56 + 8 + 32 ≤ 56 + 40 by decide)
  have data : Source p H ⟨s.regs 4 - word 56, 128 + d, layout.top⟩ s.mem item sig.length :=
    signature.callee (k := 56) enter.frame.held wide (show 56 + 8 + 32 ≤ 56 + 40 by decide)
  unfold charge at room ⊢
  refine .block (build kept needs.code user (by omega) run ptr len capAt itemAt count)
    fun t ⟨q, k, at_, itemAt, count⟩ => ?_
  have quiet := (at_.hidden k.frame (by omega)).grown.room
  have before := k.effect.grown.room
  refine (Push.pushEncoding_run (d := d) (at_.enter k.frame needs.build (d := 120 + d) (by omega)
    (by decide) (canonical (k := 48) (by decide))) needs.push (by omega)
    (k.passes at_ (by omega) (by decide) (k.source data))
    (k.bytes at_ (by omega) (k.source data)
      fun i hi => (k.same data i hi).trans (bytes i hi)) itemAt count short
    (by omega)).bind fun u ⟨back, ⟨fresh, lenAt, _, push⟩, effect⟩ => ?_
  have run := at_.back back
  have k1 := k.called at_ (by omega) effect (of_decide_eq_true rfl) (by decide)
  have fresh := (fresh.before (at_.hidden k.frame (by omega)).grown).before k.effect.grown
  have own := fresh.owned kept.frame
  refine Served.block (remove k1 needs.code user (by omega) run)
    fun v ⟨at_, ptr, len, capAt, patAt, count⟩ => ?_
  have quiet := (at_.hidden k1.frame (by omega)).grown.room
  have before := k1.effect.grown.room
  have few : (pushEncoding sig).length < 2 ^ 63 := by
    rw [Spend.signaturePush_length short]
    split_ifs <;> omega
  refine (Deletion.findAndDelete_run (d := d) (at_.enter k1.frame needs.delete.code
    (d := 120 + d) (by omega) (by decide) (canonical (k := 77) (by decide))) needs.delete le_rfl
    { source := k1.passes at_ (by omega) (by decide) (k1.source script)
      stored := k1.bytes at_ (by omega) (k1.source script)
        fun i hi => (k1.same script i hi).trans (stored i hi)
      bound := bound
      fits := fits
      limit := limit
      room := by omega
      target := k1.passes at_ (by omega) (by decide) (.owned own)
      bytes := k1.bytes at_ (by omega) (.owned own) push
      small := few } ptr len capAt patAt (count.trans lenAt)).bind
    fun w ⟨back, out, effect⟩ => ?_
  have run := at_.back back
  have k2 := k1.called at_ (by omega) effect (of_decide_eq_true rfl) (by decide)
  have shorter : (findAndDelete code (pushEncoding sig)).length ≤ code.length := by
    rcases out.place with ⟨same, _⟩ | ⟨size, le, ge, _⟩
    · rw [same]
    exact le.trans ge
  refine Served.block (leave k2 needs.code user enter.canonical run out.len (by omega) (by omega))
    fun x ⟨run, r0, r3, r1, flag, mem⟩ => .done ⟨by rwa [up] at run, ?_, flag, ?_⟩
  · refine ⟨r3.trans out.len, by rw [r0, mem]; exact out.stored, ?_⟩
    rw [r0, r1, mem]
    rcases out.place with same | ⟨size, le, ge, some, room, new⟩
    · exact .inl same
    exact .inr ⟨size, le, ge, some, room,
      (new.before (at_.hidden k1.frame (by omega)).grown).before k1.effect.grown⟩
  rw [mem]
  simpa using Kept.close enter k2 low

end BtcLean.Impl.ISA.X86.Removal

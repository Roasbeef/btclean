import BtcLean.Impl.ISA.X86.DeletionLoop

/-!
  # FindAndDelete of btcd on x86-64

  OP_CHECKSIG calls this routine to drop the push of the signature from the
  script code.

  Checked claims:
  * For every script code below 2^31 bytes and every pattern, the linked
    routine returns the result of the Script rule findAndDelete.
  * The result is the slice of the caller, or it lies in one new buffer.
  * The routine changes only its frame, the argument slots and this buffer.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (findAndDelete)

variable {p : Permissions} {lib : Library} {H : GoHeap} {src pat : Word} {depth cap : Nat}
  {I : Word → Prop} {start : Memory} {code pattern : List UInt8} {s : State}

/-- Every run of FindAndDelete returns the script without the pattern. -/
theorem findAndDelete_run {d : Nat}
    (enter : GoEnter p H depth 48 here btcdAMD64FindAndDelete I start s)
    (needs : Needs p lib H d I start) (deep : 120 + d ≤ depth)
    (given : Given p H ⟨s.regs 4, depth, 48⟩ s.mem src pat code pattern cap)
    (ptr : s.regs 0 = src) (len : s.regs 3 = word code.length) (room : s.regs 1 = word cap)
    (target : s.regs 7 = pat) (count : s.regs 6 = word pattern.length) :
    Served p lib (fun t => Back s t ∧
      Shortened p H src code (findAndDelete code pattern) cap t.regs s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge code.length) s.mem
        t.mem) s := by
  have low : layout.frame ≤ depth := (Nat.le_add_right 120 d).trans deep
  have kept := Kept.opening (L := layout) (d := d) enter deep (by decide)
  have top : s.regs 4 - word 120 + word 120 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 120 + word 128 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 120 + word 120) (s.regs 14) s := by
    rw [top]
    exact enter.run
  by_cases some : pattern = []
  · subst some
    refine .block (empty kept needs.code needs.user run enter.canonical ptr count)
      fun t ⟨run, r0, r3, r1, kept⟩ => .done ⟨by rwa [up] at run, ?_, ?_⟩
    · rw [findAndDelete, ite_eq_left rfl]
      have inner := given.source.callee (k := 120) enter.frame.held deep
        (show 120 + 8 + 40 ≤ 120 + 48 by decide)
      exact ⟨r3.trans len, fun i hi => by
        rw [r0]
        exact (kept.same inner i hi).trans (given.stored i hi), .inl ⟨rfl, r0, r1.trans room⟩⟩
    exact (Kept.close enter kept low).weaken (Nat.zero_le _)
  have positive := List.length_pos_iff.mpr some
  have small := given.small
  have limit := given.limit
  have fits := given.fits
  have inner : Given p H ⟨s.regs 4 - word 120, d, layout.top⟩ s.mem src pat code pattern cap :=
    { given with
      source := given.source.callee (k := 120) enter.frame.held deep
        (show 120 + 8 + 40 ≤ 120 + 48 by decide)
      target := given.target.callee (k := 120) enter.frame.held deep
        (show 120 + 8 + 40 ≤ 120 + 48 by decide) }
  obtain ⟨e, stack, slices⟩ := needs.slices
  refine .block (reserve kept needs.code needs.user (by omega) run ptr len room target count
    (fun zero => by
      have value := congrArg BitVec.toNat zero
      rw [RV64.Deletion.word_value (by omega)] at value
      exact absurd value positive.ne')) fun t ⟨q, k, at_, type, lenAt, capAt⟩ => ?_
  refine k.slice (k := .byte) slices at_ needs.make stack (canonical (k := 101) (by decide))
    needs.type type lenAt capAt (Nat.zero_le _) (by omega)
    (by simpa [GoElement.width] using given.room) (of_decide_eq_true rfl) (by decide)
    fun u run k own fresh => ?_
  simp only [GoElement.width, Nat.one_mul, Nat.zero_add] at k own fresh
  refine .block (started k needs.code needs.user run) fun v ⟨run, loads, mem⟩ => ?_
  rw [← mem] at k own
  refine Served.mono (Copying.append (cut := 0) (pos := 0) (out := []) (changed := false)
    ⟨run, loads, ⟨k, own, fresh.free, fun i hi => absurd hi (Nat.not_lt_zero i), Nat.zero_le _⟩,
      .start some⟩ needs inner fun w now => now.returns needs some inner enter.canonical)
    fun w ⟨run, out, kept⟩ => ⟨by rwa [up] at run, out, Kept.close enter kept low⟩

end BtcLean.Impl.ISA.X86.Deletion

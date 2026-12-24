import BtcLean.Impl.ISA.X86.VerifyNullFindRoom

/-!
  # OP_0 cannot match a P2PKH token start

  Checked claims:
  * The checked byte comparison visits an actual opcode with sufficient room.
  * The original pattern remains live and the deletion count stays zero.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- At any live token boundary the comparison with OP_0 misses.
In particular, zero bytes inside the hash are never token starts. -/
theorem NullFindObjects.compare
    (input : NullFindObjects hash s.mem) (slots : FindSlots i 0 s)
    (site : s.pc = coreAMD64FindAndDeleteBase + 571)
    (size : hash.length = 20) (live : i ∈ [0, 1, 2, 23, 24])
    (width : s.regs 7 = word 1) (hi : s.regs 10 = pushObject + word 1) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreAMD64FindAndDeleteBase + 377 ∧
      t.mem = storeLE 8 s.mem findSP (word 1) ∧ t.fsBase = s.fsBase ∧ FindSlots i 0 t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := input.source.findCode size
  have fresh := input.afterReads (FindReads.spill s.mem (word 1)) size
  have room : i + 1 ≤ 25 := by simp at live; omega
  have distinct : s.regs 14 ≠ s.regs 10 := by
    rw [slots.pattern, hi]
    decide
  obtain ⟨_, u, path, pc, fs, mem, first, last, atByte, keep⟩ :=
    compareStart (fs := s.fsBase) (f := s.flags) code ex distinct
      (by rw [slots.stack]; exact writable (by decide) (by decide))
  rw [← site] at path
  change CheckedTrace permissions s u at path
  rw [slots.stack, width] at mem
  rw [slots.pattern] at first
  rw [hi] at last
  rw [slots.cursor] at atByte
  obtain ⟨length, bytes⟩ := fresh.slice size room
  obtain ⟨t, trace, stop, endMem, tls, regs⟩ := compareBytes (r := u.regs)
    (fs := u.fsBase) (f := u.flags) (fresh.source.findCode size) ex
    (left := [0]) (right := lockSlice hash i 1)
    (last := lockAt (i + 1)) (by rw [first, last]; exact fresh.pattern)
    (by rw [atByte]; exact bytes)
    (by rw [first]; exact readable (by decide))
    (by rw [atByte, length]; apply readable
        simp only [lockAt, BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
          word, BitVec.toNat_ofNat]
        omega)
    (by decide) length.symm
  rw [← pc, ← mem] at trace
  have stable : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 11 → t.regs j = s.regs j :=
    fun j a b c d => (regs j a b d).trans (keep j a b c d)
  have miss : [0] ≠ lockSlice hash i 1 := by
    intro hit
    have eq := ((Spend.keyHashCursor_take (sig := []) size (by decide) live).mp hit.symm).2
    rw [← eq] at size
    contradiction
  rw [ite_eq_right miss] at stop
  exact ⟨t, path.trans trace, stop, endMem, tls.trans fs, slots.keep stable⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

import BtcLean.Impl.ISA.X86.VerifyUnlockFindSpill

/-!
  # Comparing the real locking interval with the signature push

  When the length fits, the object itself contains every byte of
  the canonical encoding. The loop reads those bytes only after the
  helper spills the count, so the proof recovers both input ranges
  from the memory containing that spill.

  Checked claims:
  * Both advancing byte ranges are readable.
  * The match branch is taken exactly for the complete interval.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The direct pattern test consumes the exact selected input range
and the complete signature encoding. Only the saved size is written. -/
theorem FindSlots.compare (slots : FindSlots i deleted s)
    (site : s.pc = coreAMD64FindAndDeleteBase + 571)
    (input : FindObjects hash signature buffer s.mem)
    (size : hash.length = 20) (len : n = (Script.pushEncoding signature).length)
    (room : n ≤ 25 - i) (width : s.regs 7 = word n)
    (hi : s.regs 10 = pushObject + word n) :
    ∃ t, CheckedTrace permissions s t ∧
      t.pc = coreAMD64FindAndDeleteBase +
        (if Script.pushEncoding signature = lockSlice hash i n then 528 else 377) ∧
      t.mem = storeLE 8 s.mem findSP (word n) ∧ t.fsBase = s.fsBase ∧
      FindSlots i deleted t ∧ t.regs 6 = s.regs 6 ∧ t.regs 7 = word n := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := input.source.findCode size
  have pos : 0 < n := len ▸ input.size.1
  have loc := input.data
  rw [ite_eq_left (show (Script.pushEncoding signature).length ≤ 28 by omega)] at loc
  subst buffer
  have fresh := (FindReads.spill s.mem (word n)).inputs input size
  have pattern := fresh.pattern
  rw [← len] at pattern
  have distinct : s.regs 14 ≠ s.regs 10 := by
    rw [slots.pattern, hi, ne_eq, eq_comm, pattern.empty]
    exact List.ne_nil_of_length_pos input.size.1
  obtain ⟨_, u, path, pc, fs, mem, first, last, atByte, keep⟩ :=
    compareStart (fs := s.fsBase) (f := s.flags) code ex distinct
      (by rw [slots.stack]; exact writable (by decide) (by decide))
  rw [← site] at path
  change CheckedTrace permissions s u at path
  rw [slots.stack, width] at mem
  rw [slots.pattern] at first
  rw [hi] at last
  rw [slots.cursor] at atByte
  obtain ⟨length, bytes⟩ := fresh.slice size (show i + n ≤ 25 by omega)
  obtain ⟨t, trace, stop, endMem, tls, regs⟩ := compareBytes (r := u.regs)
    (fs := u.fsBase) (f := u.flags) (fresh.source.findCode size) ex
    (left := Script.pushEncoding signature) (right := lockSlice hash i n)
    (last := lockAt (i + n)) (by rw [first, last]; exact pattern)
    (by rw [atByte]; exact bytes)
    (by rw [first, ← len]; exact readable (by rw [show pushObject.toNat = 0x27530 from rfl]; omega))
    (by rw [atByte, length]; apply readable
        simp only [lockAt, BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
          word, BitVec.toNat_ofNat]
        omega)
    (List.ne_nil_of_length_pos input.size.1) (len.symm.trans length.symm)
  rw [← pc, ← mem] at trace
  have stable : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 11 → t.regs j = s.regs j :=
    fun j a b c d => (regs j a b d).trans (keep j a b c d)
  refine ⟨t, path.trans trace, stop, endMem, tls.trans fs, slots.keep stable, ?_, ?_⟩
  · apply stable <;> decide
  rw [← width]
  apply stable <;> decide

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

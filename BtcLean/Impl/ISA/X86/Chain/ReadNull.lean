import BtcLean.Impl.ISA.Core.PushOnlyStep
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.SigOps
import BtcLean.Impl.ISA.X86.GetOpNull

/-!
# Core's script reader without a place for the data on x86-64

Some callers of `GetScriptOp` need only the opcodes. They pass a null pointer
in place of the vector.

Checked claims:

* `leads_readNull`: the reader returns the next token of the script, moves the
  cursor behind it, and changes nothing else outside its frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {bytes : List UInt8} {ptr : Word}

/-- The code of the reader is the code from the first proof. -/
theorem same_getScriptOp : coreAMD64GetScriptOp = TokenizerImages.coreAMD64GetOp := by
  delta coreAMD64GetScriptOp TokenizerImages.coreAMD64GetOp
  exact Eq.refl _

/-- `GetScriptOp` without a place for the data. -/
theorem leads_readNull (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 8 (r 4 - 88#64, 88)) (top : Shown (reads p) 8 (r 4, 8))
    (caller : Apart (r 4, 8) (r 7, 8)) (other : Apart (r 4, 8) (r 2, 4))
    (cursor : Owned (reads p) (writes p) 8 (r 7, 8))
    (opcode : Owned (reads p) (writes p) 4 (r 2, 4)) (text : BytesAt (user p) ptr bytes m)
    (small : bytes.length < 2 ^ 31) (one : Apart (r 4 - 88#64, 88) (r 7, 8))
    (two : Apart (r 4 - 88#64, 88) (r 2, 4)) (three : Apart (r 7, 8) (r 2, 4))
    (at_ : readLE m (r 7) 8 = ptr) (stop : r 6 = ptr + BitVec.ofNat 64 bytes.length)
    (null : r 1 = 0#64) :
    Leads p lib ⟨coreAMD64GetScriptOpBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetScriptOpBase, r, f, m, fs⟩
        [(r 7, 8), (r 2, 4), (r 4 - 88#64, 88)] fun q heap => Core.ReadResult bytes ptr
          (readLE heap (r 7) 8) (readLE heap (r 2) 4) (q 0)) := by
  have low : r 4 - 88 = r 4 - 88#64 := rfl
  obtain ⟨textShown, textFixed⟩ := text.given.user
  have clear {a : Word} {n : Nat} (fix : Fixed (writes p) (a, n)) :
      (GetOp.area r).Clear 88 a n :=
    ⟨(apart_fixed fix stack.write .refl .refl).reads,
      (apart_fixed fix cursor.write .refl .refl).reads,
      (apart_fixed fix opcode.write .refl .refl).reads⟩
  have reader := code .getScriptOp
  have readerText := fixed_text reader
  simp only [CoreBlockAMD64.image, same_getScriptOp] at reader readerText
  have view : Core.ScriptRange m ptr (r 6) bytes := by
    refine ⟨?_, small, text.same⟩
    have := text.room
    rw [stop, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have entry : (GetOp.area r).Entry 88 coreAMD64GetScriptOpBase TokenizerImages.coreAMD64GetOp m ptr
      (r 6) bytes :=
    ⟨one.reads, two.reads, three.reads, clear readerText, reader.1, clear textFixed, view, at_⟩
  have above : (GetOp.area r).Clear 88 (r 4) 8 :=
    ⟨(show Apart (r 4 - 88#64, 88) (r 4, 8) by region).reads, caller.symm.reads, other.symm.reads⟩
  have whole : Span (reads p) (r 4 - 88#64) 96 := by
    have small : (r 4 - 88#64).toNat < 2 ^ 47 := by
      have := (stack.read.2 0 (by simp)).1
      rwa [BitVec.add_zero] at this
    refine ⟨by omega, fun i lt => ?_⟩
    by_cases h : i < 88
    · exact stack.read.2 i h
    · have := top.read.2 (i - 88) (by omega)
      rwa [show r 4 + BitVec.ofNat 64 (i - 88) = r 4 - 88#64 + BitVec.ofNat 64 i by
        bv_omega] at this
  have run := GetOp.checked_getScriptOp (perm := p) (f := f) entry (clear host.guardFixed) above
    ⟨reader.2, host.guard.read, whole, stack.write, textShown.read, cursor.read, cursor.write,
      opcode.write⟩ link null
  refine (leads_returns run).mono fun t done => ?_
  obtain ⟨⟨pc, tls, ⟨h4, h3, h5, h12, h13, h14, h15⟩, keep, result⟩, same⟩ := done
  refine ⟨pc, h4, fun j mem => ?_, tls, same.trans df, ?_, result⟩
  · simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro x gap
    have one (q) (mem : q ∈ [(r 7, 8), (r 2, 4), (r 4 - 88#64, 88)]) :
        DisjointRead q.1 q.2 x 1 := by
      intro i lt
      obtain rfl : i = 0 := by omega
      simpa using gap q mem
    have eq := keep x 1 ⟨one (r 4 - 88#64, 88) (by simp), one (r 7, 8) (by simp),
      one (r 2, 4) (by simp)⟩
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Chain

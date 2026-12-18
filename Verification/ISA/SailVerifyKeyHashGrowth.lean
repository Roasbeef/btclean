import SailVerifyKeyHashInsert

/-!
  # Keeping the original signature growth requests on RV64

  Checked claims:
  * The measured capacity and header copy reach their linked
    continuations before the original growth return.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open VerifySequencePool (move)
open Tokenizer (word)

variable {s t : State} {r : Nat → Word} {cap width : Nat} {keep : Word → Prop}

/-- A resolved copy transfers the measured source snapshot, using
the actual bounded count and the two disjoint ranges. -/
theorem serviceCopy {n : Nat} {src dst : Word}
    (pc : s.pc = 0x5700) (reply : respond s = some t) (expected : respond s = some (move s))
    (first : s.regs 11 = src) (last : s.regs 10 = dst)
    (count : s.regs 12 = word n) (bound : n < 2 ^ 64)
    (read : Span permissions.readable src n) (write : Span permissions.writable dst n)
    (gap : DisjointRead dst n src n) : Service s t := by
  refine ⟨reply, .inr ⟨pc, Option.some.inj (reply.symm.trans expected), ?_⟩⟩
  rw [last, first, count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  exact ⟨read, write, gap⟩

/-- The prologue reaches the caller's reserved buffer by the
actual allocation request with no changed guest bytes. -/
theorem malloc (run : AfterMalloc keep width cap s t) : SigPath s t := by
  obtain ⟨a, prologue, call, stub, pc, link, _, _, _, reply, _, _, same, _⟩ := run.path
  exact (SigPath.checked (prologue.trans stub)).tail
    (.inr ⟨reply, .inl ⟨.inr (.inl ⟨pc, link⟩), same⟩⟩)

/-- The linked copy writes one to three actual header bytes. -/
theorem memcpy (run : AfterMemcpy r width cap s t) : SigPath s t := by
  obtain ⟨a, test, call, stub, pc, link, _, _, last, first, len, lo, hi,
    read, write, gap, reply, _⟩ := run.path
  have action := serviceCopy pc reply (memcpyReply pc link last len lo hi)
    first last len (by omega) read write gap
  exact (SigPath.checked (test.trans stub)).tail (.inr action)

/-- The recovered callee-saved words and capacity return through
the original allocation and copy, followed by the measured RET. -/
theorem grow [Core.CallerMemory (BitVec 64)] (run : Grew keep width cap s t) : SigPath s t := by
  obtain ⟨_, _, alloc, copy, back, _⟩ := run.path
  exact ((malloc alloc).trans (memcpy copy)).trans (SigPath.returned back)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.serviceCopy
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.malloc
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.memcpy
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.grow

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

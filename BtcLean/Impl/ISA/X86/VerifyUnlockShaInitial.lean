import BtcLean.Impl.ISA.X86.VerifyUnlockShaWriter
import BtcLean.Impl.ISA.Core.ShaState

/-!
  # The common SHA-256 receiver at the x86-64 writer

  The constructor installed four 64-bit halves of two XMM registers.
  Each half supplies two little-endian words to the common SHA state.

  Checked claims:
  * The eight 32-bit reads agree with the independent SHA-256 IV.
  * Write receives this initial state at its actual RDI address.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {ctx : Word}

/-- A 64-bit little-endian read recovers two consecutive 32-bit words. -/
theorem readHalves :
    (readLE m ctx 4).truncate 32 = (readLE m ctx 8).truncate 32 ∧
    (readLE m (ctx + 4#64) 4).truncate 32 = (readLE m ctx 8 >>> 32).truncate 32 := by
  simp only [readLE, BitVec.add_assoc, BitVec.reduceAdd]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp (disch := omega)
  have lt (n : Nat) : 32 + i < n ↔ i < n - 32 := by omega
  have sub (n : Nat) (large : 32 ≤ n) : 32 + i - n = i - (n - 32) := by omega
  simp (disch := omega) [lt, sub]

private theorem pair {n : Nat} (h : readLE m (ctx + word n) 8 = ivPair (n / 8)) :
    (readLE m (ctx + word n) 4).truncate 32 = (ivPair (n / 8)).truncate 32 ∧
    (readLE m (ctx + word (n + 4)) 4).truncate 32 = (ivPair (n / 8) >>> 32).truncate 32 := by
  have p := readHalves (m := m) (ctx := ctx + word n)
  rw [h, BitVec.add_assoc] at p
  simpa only [word, BitVec.ofNat_add] using p

/-- Splitting the four packed pairs yields the eight common
chaining words and the zero count. -/
theorem InitialAt.shared (h : InitialAt m ctx) : Core.Sha.Initial m ctx := by
  obtain ⟨a, b, c, d, z⟩ := h
  refine ⟨?_, z⟩
  have ab := pair (m := m) (ctx := ctx) (n := 0) a
  have cd := pair (m := m) (ctx := ctx) (n := 8) b
  have ef := pair (m := m) (ctx := ctx) (n := 16) c
  have gh := pair (m := m) (ctx := ctx) (n := 24) d
  intro i
  fin_cases i
  · exact ab.1
  · exact ab.2
  · exact cd.1
  · exact cd.2
  · exact ef.1
  · exact ef.2
  · exact gh.1
  · exact gh.2

end BtcLean.Impl.ISA.X86.Eval.Hash

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual RDI receiver at Write holds the shared initial state. -/
theorem Writing.initial {sig hash signature key : List UInt8} {array ptr address fresh : Word}
    {last ctor back dst : State}
    (h : Writing sig hash signature key array ptr address fresh last ctor back dst) :
    Core.Sha.Initial dst.mem (dst.regs 7) := by
  rw [h.call.receiver]
  exact h.call.state.shared

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

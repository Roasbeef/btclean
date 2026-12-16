import SailExecuteKeyCompareResult

/-!
  # Reading the measured comparison registers and returned bit

  Use the arguments at the actual comparison call. The two
  stack pops leave the backing bytes in place while changing
  the header depth from four to two.

  Checked claims:
  * The call reads the selected commitment and the public key digest.
  * The comparison returns the corresponding bit at the actual caller.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (separate)
open EngineWitness.KeyHash (HashOperands equalSP nipSP afterDigestRead)

set_option maxRecDepth 65536

variable {m : Memory} {sig h : List UInt8} {signature key : Script.Token} {s t v : State}

/-- The comparison reads twenty bytes from each argument and returns
their equality bit to opcodeEqual with two items remaining. -/
def CompareView (s t : State) (commitment digest : List UInt8) : Prop :=
  s.pc = btcdRV64MemEqualBase ∧ s.regs 12 = 20 ∧
  ShaReply.argument s.mem (s.regs 10) (s.regs 12) = commitment ∧
  ShaReply.argument s.mem (s.regs 11) (s.regs 12) = digest ∧
  t.pc = btcdRV64OpcodeEqualBase + 108 ∧ t.regs 2 = equalSP ∧ t.regs 27 = 0x6000 ∧
  readLE t.mem (EngineWitness.window 0 + 288 + 8) 8 = 2 ∧
  t.regs 10 = (if digest = commitment then 1 else 0)

/-- Every measured argument lies outside the two stack frames and
the changed depth. The returned x10 is one exactly on equal inputs. -/
theorem MeasuredEqual.reads (observed : MeasuredEqual h key v s t)
    (items : HashOperands m v.mem sig h signature key) (size : h.length = 20) :
    CompareView s t h (Hash160.hash160 key.data) := by
  obtain ⟨pc, _, ptr, data, count, memory⟩ := observed.call
  obtain ⟨_, ret, sp, thread, _, depth, bit, correct⟩ := observed.result
  have keep {a : Word} (lo : DisjointRead nipSP 352 a 20)
      (away : DisjointRead (EngineWitness.window 0 + 288 + 8) 8 a 20) {j : Nat} (hj : j < 20) :
      s.mem (a + word j) = v.mem (a + word j) := by
    rw [memory]
    have same := afterDigestRead v.mem (lo.field j 1 (by omega)) (away.field j 1 (by omega))
    rw [readByte, readByte] at same
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  refine ⟨pc, count, ?_, ?_, ret, sp, thread, depth, ?_⟩
  · rw [ptr]
    apply ShaReply.reads (by rw [count, size]; rfl) (by rw [size]; decide)
    intro j hj
    exact (keep (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (hj.trans_eq size)).trans
      (items.2.2.1 j hj)
  · rw [data]
    apply ShaReply.reads (by rw [count, Hash160.hash160_length]; rfl)
      (by rw [Hash160.hash160_length]; decide)
    intro j hj
    exact (keep (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (hj.trans_eq (Hash160.hash160_length _))).trans (items.1.digest j hj)
  split
  · exact correct.mpr ‹_›
  exact bit.resolve_right (mt correct.mp ‹_›)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.MeasuredEqual.reads

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

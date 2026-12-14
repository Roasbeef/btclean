import BtcLean.Impl.ISA.RV64.EngineWitnessEqualDigest

/-!
  # Comparing the two live twenty-byte values

  Checked claims:
  * The helper receives the locking commitment then the computed
    digest, both from the same selected caller's heap.
  * Its checked return is one exactly when HASH160 of the key
    equals the commitment. The two unlocking items remain.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The pop calls, comparison arguments and returned Boolean all
belong to the same checked run. -/
def Compared (h : List UInt8) (key : Script.Token) (v t : State) : Prop :=
  (∃ out s, DigestRemoved v out ∧ CheckedTrace permissions out s ∧
    s.pc = btcdRV64MemEqualBase ∧ s.regs 1 = btcdRV64OpcodeEqualBase + 108 ∧
    s.regs 10 = 0x9003 ∧ s.regs 11 = window 4 ∧ s.regs 12 = 20 ∧
    s.mem = afterDigestPop v.mem ∧ Returns permissions s (· = t)) ∧
  t.pc = btcdRV64OpcodeEqualBase + 108 ∧ t.regs 2 = equalSP ∧ t.regs 27 = 0x6000 ∧
  t.mem = afterDigestPop v.mem ∧ readLE t.mem (window 0 + 288 + 8) 8 = 2 ∧
  (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧ (t.regs 10 = 1 ↔ Hash160.hash160 key.data = h)

/-- Every byte of both operands survives the two calls to nipN. -/
theorem poppedAgreement (items : HashOperands m heap sig h signature key) :
    (∀ j : Nat, j < 20 →
      afterDigestPop heap (0x9003 + word j) = afterDigestPop heap (window 4 + word j)) ↔
      Hash160.hash160 key.data = h := by
  have keep {a : Word} (lo : DisjointRead nipSP 352 a 20)
      (depth : DisjointRead (window 0 + 288 + 8) 8 a 20) {j : Nat} (hj : j < 20) :
      afterDigestPop heap (a + word j) = heap (a + word j) := by
    have same := afterDigestRead heap (lo.field j 1 (by omega)) (depth.field j 1 (by omega))
    rw [readByte, readByte] at same
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  rw [← items.2.2.2]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [keep (j := j) _ _ hj, keep (j := j) _ _ hj, eq_comm] <;> apply separate <;> decide

/-- Both linked returns supply the real addresses and length for
the comparison, whose branch result reflects the original bytes. -/
theorem DigestRemoved.compare (done : DigestRemoved v out)
    (items : HashOperands m v.mem sig h signature key) (code : EqualCode v.mem) :
    ∃ t, Compared h key v t := by
  obtain ⟨_, _, _, _, prior, _, _, _, _, _, pc, top, g, heap, data, len, _, nil, _⟩ := id done
  rw [prior] at heap
  have mem : out.mem = afterDigestPop v.mem := heap
  obtain ⟨saved, first, depth⟩ := compareFields v.mem
  obtain ⟨s, path, atCall, ra, sp, thread, ptr, second, size, hs⟩ :=
    callMemEqual (r := out.regs) (a := 0x9003)
      (done.trace.mapped code.equal.1 code.equal.2.1.2) code.equal.2.1
      (done.trace.mapped code.compareJump.1 code.compareJump.2.1.2) code.compareJump.2.1
      top nil len ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      (by rw [mem]; exact saved) (by rw [mem]; exact first)
  rw [← pc] at path
  have run : CheckedTrace permissions v s := done.trace.trans path
  have right := second.trans data
  obtain ⟨before, t, trace, decoded, last, resume, ts, tg, tm, result, correct⟩ :=
    memEqual (r := s.regs) (a := 0x9003) (b := window 4)
      (run.mapped code.compare.1 code.compare.2.1.2) code.compare.2.1
      (readable (by decide)) (readable (by decide)) (by decide) ptr right size
      (by rw [ra]; decide)
  rw [← atCall] at trace
  have keep := hs.trans mem
  rw [keep] at correct
  exact ⟨t, ⟨out, s, done, path, atCall, ra, ptr, right, size, keep, before, t,
    trace, decoded, last, rfl⟩, resume.trans ra, ts.trans sp, tg.trans (thread.trans g),
    tm.trans keep, by rw [tm, keep, depth], result, correct.trans (poppedAgreement items)⟩

/-- The comparison ends with a checked JALR to the equality handler. -/
theorem Compared.trace (seen : Compared h key v t) : CheckedTrace permissions v t := by
  obtain ⟨⟨_, _, popped, path, _, _, _, _, _, _, _, _, body, _, step, rfl⟩, _⟩ := seen
  exact (popped.trace.trans path).trans (body.tail step)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

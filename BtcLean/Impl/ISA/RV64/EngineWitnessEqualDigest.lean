import BtcLean.Impl.ISA.RV64.EngineWitnessEqualCommitment

/-!
  # Removing the digest after the locking commitment

  Checked claims:
  * The second call uses the saved main stack at depth three.
  * The linked return to +82 supplies the exact twenty-byte
    object installed by OP_HASH160 at depth two.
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


/-- Both checked removals reach the equality handler at +82. -/
def DigestRemoved (v out : State) : Prop :=
  ∃ t s, CommitmentRemoved v t ∧ CheckedTrace permissions t s ∧
    s.mem = beforeDigestPop v.mem ∧
    OperandPop (btcdRV64OpcodeEqualBase + 82) (window 4) 20 2 s out

/-- The first pop's return belongs to the checked wrapper execution. -/
theorem CommitmentRemoved.trace (done : CommitmentRemoved v t) :
    CheckedTrace permissions v t := by
  obtain ⟨_, _, enter, _, _, first, _, pop⟩ := done
  exact (enter.trans first).trans pop.trace

/-- The second pop uses exactly the third slot left by the first pop. -/
theorem CommitmentRemoved.digestFrom {init : Nat → Word} (done : CommitmentRemoved v t)
    (call : EqualCallFrom m init sig h signature key w v)
    (code : EqualCode v.mem) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ out, DigestRemoved v out := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _, _, _, items, _⟩ := call
  obtain ⟨_, _, _, _, _, _, frame, _, _, _, _, _, pc, top, thread, mem,
    data, len, _, nil, _⟩ := id done
  rw [frame] at mem
  have mem' : t.mem = afterCommitment v.mem := mem
  obtain ⟨s, path, atPop, ra, sp, sg, ptr, zero, heap⟩ :=
    secondNip (r := t.regs) (vm := window 0)
      (done.trace.mapped code.equal.1 code.equal.2.1.2) code.equal.2.1
      (separate (by decide) (by decide) (by decide)) (writable (by decide) (by decide))
      (by decide) top nil ⟨by decide, readable (by decide)⟩
      (by rw [mem']; exact commitmentStack _)
  rw [← pc] at path
  rw [mem', data, len] at heap
  have heap' : s.mem = beforeDigestPop v.mem := heap
  have keep {a : Word} {n : Nat} (lo : DisjointRead nipSP 352 a n)
      (depth : DisjointRead (window 0 + 288 + 8) 8 a n) :
      readLE s.mem a n = readLE v.mem a n := by
    rw [heap', beforeDigestRead v.mem lo depth]
  have run : CheckedTrace permissions v s := done.trace.trans path
  obtain ⟨out, pop⟩ := operandPop (d := 2) (data := window 4) (cap := 20) (by decide)
    (link := btcdRV64OpcodeEqualBase + 82) (by decide)
    (run.mapped code.nip.1 code.nip.2.1.2) code.nip.2.1 atPop ra sp (sg.trans thread) ptr zero
    (by
      rw [keep]
      · exact guard
      all_goals apply separate <;> decide)
    (by
      rw [keep]
      · exact entry.2.2.header.1
      all_goals apply separate <;> decide)
    (by rw [heap']; exact beforeDigestDepth _)
    (by
      unfold SliceAt
      rw [keep, keep, keep]
      · exact items.1.third
      all_goals apply separate <;> decide)
  exact ⟨out, t, s, done, path, heap', pop⟩

/-- The second pop on the clear-flags path removes the key digest. -/
theorem CommitmentRemoved.digest (done : CommitmentRemoved v t)
    (call : EqualCall m i sig h signature key w v)
    (code : EqualCode v.mem) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ out, DigestRemoved v out :=
  CommitmentRemoved.digestFrom done call code guard

/-- The linked return from the second pop belongs to the same execution. -/
theorem DigestRemoved.trace (done : DigestRemoved v out) :
    CheckedTrace permissions v out := by
  obtain ⟨_, _, first, second, _, pop⟩ := done
  exact (first.trace.trans second).trans pop.trace


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

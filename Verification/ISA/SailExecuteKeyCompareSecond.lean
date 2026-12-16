import SailExecuteKeyCompareFirst

/-!
  # Keeping the first operand across the second RV64 pop

  The slot below the commitment holds the key digest. Recover its
  address using the actual depth after the first pop.

  Checked claims:
  * The paired call saves the commitment slice and returns the
    20-byte digest while preserving both backing objects.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior separate writable)
open PushFixture (ram ordinary below)
open EngineWitness.KeyHash (EqualCall nipSP afterCommitment beforeDigestPop beforeDigestRead
  commitmentStack beforeDigestDepth OperandPop CommitmentRemoved DigestRemoved)
open NewEngine (SliceAt)
open Execute (secondNip)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {t v w : State}

/-- The first operand is saved before popping the digest at depth
three. Both paired paths end at the actual equality caller. -/
def SecondPop (v out : State) : Prop :=
  ∃ t s, FirstPop v t ∧ Relation.ReflTransGen (PairedIn ram CompareImages) t s ∧
    s.mem = beforeDigestPop v.mem ∧ PairedReturnIn ram CompareImages s (· = out) ∧
    OperandPop (btcdRV64OpcodeEqualBase + 82) (EngineWitness.window 4) 20 2 s out

/-- Saving the first address and length above the nipN frame
preserves the digest pointer, size and capacity at the second return. -/
theorem secondPop (prior : FirstPop v t)
    (done : CommitmentRemoved v t) (start : CheckedTrace comparePolicy v t)
    (call : EqualCall m i sig h signature key w v)
    (loaded : Loaded ram CompareImages v.mem) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ out, SecondPop v out ∧ DigestRemoved v out ∧ CheckedTrace comparePolicy v out := by
  have atCall := loaded.after start
  obtain ⟨ex, image, _⟩ := atCall _ _ .equal
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _, _, _, items, _⟩ := call
  obtain ⟨_, _, _, _, _, _, frame, _, _, _, _, _, pc, top, thread, mem,
    data, len, _, nil, _⟩ := id done
  rw [frame] at mem
  have mem' : t.mem = afterCommitment v.mem := mem
  obtain ⟨s, path, atPop, ra, sp, sg, ptr, zero, heap⟩ :=
    secondNip (p := comparePolicy) (r := t.regs) (vm := EngineWitness.window 0)
      image (member_access .equal ex)
      (separate (by decide) (by decide) (by decide)) (writable (by decide) (by decide))
      (by decide) top nil ⟨by decide, below (by decide)⟩
      (by rw [mem']; exact commitmentStack _)
  rw [← pc] at path
  rw [mem', data, len] at heap
  have heap' : s.mem = beforeDigestPop v.mem := heap
  have keep {a : Word} {n : Nat} (lo : DisjointRead nipSP 352 a n)
      (depth : DisjointRead (EngineWitness.window 0 + 288 + 8) 8 a n) :
      readLE s.mem a n = readLE v.mem a n := by
    rw [heap', beforeDigestRead v.mem lo depth]
  have run := start.trans path
  obtain ⟨out, pop, step, paired⟩ :=
    comparePop (d := 2) (data := EngineWitness.window 4) (cap := 20) (by decide)
    (link := btcdRV64OpcodeEqualBase + 82) (by decide)
    (loaded.after run) atPop ra sp (sg.trans thread) ptr zero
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
  have mid := paired_segment_closed ordinary compareClosed atCall path
    (by rw [atPop]; decide)
  exact ⟨out, ⟨t, s, prior, mid, heap', paired, pop⟩,
    ⟨t, s, done, path.mono compareAllowed, heap', pop⟩, run.trans step⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.secondPop

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

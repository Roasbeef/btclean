import SailExecuteKeyComparePop

/-!
  # Popping the locking operand through the paired equality handlers

  The outer handler spills its return, then invokes opcodeEqual.
  The first linked pop reads the twenty-byte commitment slice
  from the fourth slot.

  Checked claims:
  * Both handler segments and nipN preserve the caller and return
    the locking operand at the first pop site.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram ordinary below)
open EngineWitness (separate writable)
open BtcLean.Impl.ISA.Scan (Framed)
open EngineWitness.KeyHash (EqualCall equalSP nipSP verifySP verifyFrame equalFrame verifyFramed
  equalFramed OperandPop CommitmentRemoved)
open NewEngine (SliceAt)
open Execute (enterEqualVerify enterEqual)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token} {v w : State}

/-- The outer and inner equality handlers reach nipN and return
the locking slice to the first pop site of opcodeEqual. -/
def FirstPop (v t : State) : Prop :=
  ∃ z s, Relation.ReflTransGen (PairedIn ram CompareImages) v z ∧
    z.pc = btcdRV64OpcodeEqualBase ∧ z.regs 1 = btcdRV64OpcodeEqualVerifyBase + 54 ∧
    Relation.ReflTransGen (PairedIn ram CompareImages) z s ∧ s.mem = equalFrame v.mem ∧
    PairedReturnIn ram CompareImages s (· = t) ∧
    OperandPop (btcdRV64OpcodeEqualBase + 64) 0x9003 22 3 s t

/-- Both handlers and the first paired stack pop return a live slice
at the commitment pointer with room for its two trailing opcodes. -/
theorem firstPop (call : EqualCall m i sig h signature key w v)
    (loaded : Loaded ram CompareImages v.mem) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ t, FirstPop v t ∧ CommitmentRemoved v t ∧ CheckedTrace comparePolicy v t := by
  obtain ⟨ex, mapping, _⟩ := loaded _ _ .handler
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, pc, link, _, items, _⟩ := call
  obtain ⟨_, ⟨_, _, stack, g, op, nil, _, _, vm⟩, fields⟩ := entry
  obtain ⟨z, enter, inner, ra, top, thread, arg, mem⟩ :=
    enterEqualVerify (p := comparePolicy) (sp := verifySP) (r := v.regs)
      mapping (member_access .handler ex)
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
      (by rw [stack]; decide) (by rw [g]; exact ⟨by decide, below (by decide)⟩)
      (by rw [g, guard]; decide)
  rw [← pc] at enter
  rw [link, op, nil, vm] at mem
  have mem' : z.mem = verifyFrame v.mem := mem
  have lower : readLE z.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [mem', verifyFramed v.mem _ _ (separate (by decide) (by decide) (by decide)), guard]
  have innerLoaded := loaded.after enter
  obtain ⟨ok, innerMap, _⟩ := innerLoaded _ _ .equal
  obtain ⟨s, first, atPop, ret, sp, sg, ptr, zero, heap⟩ :=
    enterEqual (p := comparePolicy) (sp := equalSP) (r := z.regs)
      innerMap (member_access .equal ok)
      (separate (by decide) (by decide) (by decide)) (writable (by decide) (by decide))
      (by decide) (by rw [top]; decide)
      (by rw [thread, g]; exact ⟨by decide, below (by decide)⟩)
      (by rw [thread, g, lower]; decide) (arg.trans vm)
      ⟨by decide, heapRead (by decide) (by decide)⟩
  rw [← inner] at first
  rw [mem', ra] at heap
  have heap' : s.mem = equalFrame v.mem := heap
  have keep : Framed v.mem s.mem nipSP 352 := heap' ▸ equalFramed _
  obtain ⟨t, pop, body, retPop⟩ := comparePop (d := 3) (data := 0x9003) (cap := 22) (by decide)
    (link := btcdRV64OpcodeEqualBase + 64) (by decide)
    (innerLoaded.after first)
    atPop ret sp (sg.trans (thread.trans g)) ptr zero
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans guard)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.1)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans fields.header.2.1)
    (by
      obtain ⟨value, len, capacity⟩ := items.2.1
      unfold SliceAt
      rw [keep, keep, keep]
      · exact ⟨value, len, capacity⟩
      all_goals apply separate <;> decide)
  have outer := paired_segment_closed ordinary compareClosed loaded enter
    (by rw [inner]; decide)
  have next := paired_segment_closed ordinary compareClosed innerLoaded first
    (by rw [atPop]; decide)
  exact ⟨t, ⟨z, s, outer, inner, ra, next, heap', retPop, pop⟩,
    ⟨z, s, enter.mono compareAllowed, inner, ra, first.mono compareAllowed, heap', pop⟩,
    (enter.trans first).trans body⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.firstPop

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

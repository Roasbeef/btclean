import BtcLean.Impl.ISA.X86.EngineWitnessEqualFirst

/-!
  # The second x86-64 comparison operand

  Checked claims:
  * The first successful pop shortens the stack without changing
    the digest slot or the saved receiver.
  * The second nipN returns with the computed digest pointer and
    length and the two original scriptSig items below it.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {s t : State}

/-- The committed slice has been saved and the second nipN link
pushed above its saved BP slot. -/
def beforeSecond (s : State) : Memory :=
  equalSpill (nippedWith (beforeFirst s) equalFrame (window 0) (equalFrame + 400) 3)
    equalFrame 0x9003 20

/-- All four headers survive the comparison caller's stores.
Only the stack frame and the engine depth can have changed. -/
theorem beforeSecond_keep {a : Word} {n : Nat} (s : State)
    (frame : DisjointRead equalFrame 512 a n) (depth : DisjointRead (window 0 + 296) 8 a n) :
    readLE (beforeSecond s) a n = readLE s.mem a n := by
  have spill (m : Memory) : Framed m (equalSpill m equalFrame 0x9003 20) equalFrame 512 := by
    unfold equalSpill
    iterate 3
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  erw [beforeSecond, spill _ _ _ frame, nippedWith, depth.read_store,
    (frame.storeField 280 8 (by decide)).read_store, beforeFirst_framed s _ _ frame]

/-- The two calls reached the same linked nipN and returned
successfully in sequence at opcodeEqual +47 and +79. -/
def BothTaken (s t : State) : Prop :=
  ∃ back call, FirstTaken s back ∧ CheckedTrace permissions back call ∧
    call.pc = btcdAMD64NipNBase ∧ call.mem = beforeSecond s ∧ call.fsBase = s.fsBase ∧
    call.regs 46 = 0 ∧ call.regs 47 = 0 ∧
    EqualTake 2 (btcdAMD64OpcodeEqualBase + 79) (window 4) 20 call t

/-- The first nil error selects the next call, using the saved
receiver and the live stack depth of three. -/
theorem EqualCall.both
    (call : EqualCall m sig h signature key v s)
    (nip : Loaded live old m btcdAMD64NipNBase btcdAMD64NipN
      (UserSpan permissions.executable btcdAMD64NipNBase btcdAMD64NipN.size)) :
    ∃ out, BothTaken s out := by
  obtain ⟨back, first⟩ := call.first nip
  obtain ⟨⟨_, _, _, _, _, _, c⟩, _, _, _, _, head, items, code, guard⟩ := call
  rw [c.thread.1] at guard
  obtain ⟨entry, u, path, _, next, _, mem, fs, lo, hi, pop⟩ := id first
  have path := path.trans (next.trans pop.trace)
  obtain ⟨_, pc, top, base, g, tls, l, high, heap, ptr, len, _, ok, _⟩ := pop
  rw [mem] at heap
  have saved : readLE back.mem (equalFrame + 392) 8 = window 0 + 288 := by
    rw [heap]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [nippedWith, beforeFirst, equalSaved, DisjointRead.read_store, readLE_store64]
  have write : UserSpan permissions.writable equalFrame 512 := writable (by decide) (by decide)
  have ex := code.equal.2.1
  have run := equalNext (f := back.flags) (fs := back.fsBase)
    (Eval.preserve path code.equal.1 ex) ex (missesText write ex) write
    (readable (by decide)) top ok saved
  rw [← pc] at run
  obtain ⟨_, w, step, addr, rsp, bp, gg, seg, left, right, arg, idx, stored⟩ := run
  rw [heap, ptr, len] at stored
  have heap : w.mem = beforeSecond s := stored
  have keep {a : Word} {n : Nat} (safe : DisjointRead equalFrame 512 a n)
      (apart : DisjointRead (window 0 + 296) 8 a n) :
      readLE w.mem a n = readLE s.mem a n := by
    rw [heap, beforeSecond_keep s safe apart]
  have main : SliceAt w.mem (window 0 + 288) (window 2) (word (2 + 1)) 1003 := by
    refine ⟨(keep ?_ ?_).trans head.1, ?_, (keep ?_ ?_).trans head.2.2⟩
    case refine_3 =>
      rw [heap]
      change readLE _ (window 0 + 296) 8 = word 3
      simp (disch := exact separate (by decide) (by decide) (by decide))
        only [beforeSecond, equalSpill, nippedWith, DisjointRead.read_store, readLE_store64]
    all_goals exact separate (by decide) (by decide) (by decide)
  have slot := items.1.header
  have slice : SliceAt w.mem (StackPush.slot (window 2) 2) (window 4) 20 20 := by
    refine ⟨(keep ?_ ?_).trans slot.1, (keep ?_ ?_).trans slot.2.1, (keep ?_ ?_).trans slot.2.2⟩
    all_goals exact separate (by decide) (by decide) (by decide)
  have image := nip.after c.kept
  obtain ⟨out, ret⟩ := equalTake
    (target := btcdAMD64OpcodeEqualBase + 79)
    ⟨Eval.preserve (path.trans step) image.1 image.2.1, image.2⟩
    addr rsp (bp.trans base) (gg.trans g)
    ((keep (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans guard)
    arg idx main (by decide) slice
    (by rw [stored]; exact readLE_store64 ..) (by decide)
  exact ⟨out, back, w, first, step, addr, heap, seg.trans (tls.trans fs),
    left.trans (l.trans lo), right.trans (high.trans hi), ret⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

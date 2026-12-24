import BtcLean.Impl.ISA.X86.CheckSigDeleteFinish
import BtcLean.Impl.ISA.X86.CheckSigDeleteScan

/-!
  # FindAndDelete for any script on x86-64

  FindAndDelete removes every occurrence of a nonempty pattern that starts
  at an opcode boundary. It works on two script objects of its caller.

  Checked claims:
  * The script object holds the reference deletion after the return.
  * The call changes only its own stack, that object and its old block.
  * The caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Script (findAndDelete findAndDeleteFrom)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp back script pattern data pdata : Word} {rest : List (Word × Nat)}
  {k cap pcap : Nat} {g : Nat → Word} {u : State} {post : State → Prop} {code pat : List UInt8}

/-- The script loses every occurrence of the pattern. -/
theorem deletePattern (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (call : Calling (sp + 192#64) fs g m delete back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (scriptBlocks data cap ++ rest) (k + 18))
    (source : HeapScript u.mem script data cap code) (inside : Part (script, 32) S)
    (away : Apart (deleteRange sp) (script, 32))
    (target : HeapScript u.mem pattern pdata pcap pat) (inside2 : Part (pattern, 32) S)
    (away2 : Apart (deleteRange sp) (pattern, 32))
    (block2 : ∀ b ∈ scriptBlocks pdata pcap, b ∈ rest) (some : 0 < pat.length) (limit : slack code.length ≤ heapLimit)
    (one : u.regs 7 = script) (two : u.regs 6 = pattern)
    (next : ∀ v d c, CallSite (sp + 192#64) fs g back v →
      Extended H S base u.mem v.mem rest (deleteRanges sp script data cap) k script d c
        (findAndDelete code pat) → Served p lib post v) :
    Served p lib post u := by
  have lim : heapLimit = 32768 := rfl
  have most : code.length ≤ 32768 := by unfold slack at limit; omega
  have room := frame.room ses (by decide)
  have input : DeleteInput H S base u.mem (scriptBlocks data cap ++ rest) sp script data cap code :=
    ⟨source, inside, away, fun b mem => List.mem_append_left _ mem, _, work⟩
  have input2 : DeleteInput H S base u.mem (scriptBlocks data cap ++ rest) sp pattern pdata pcap
      pat := ⟨target, inside2, away2, fun b mem => List.mem_append_right _ (block2 b mem), _, work⟩
  have linked := ses.code work
  have link := call.link
  have top := call.top
  have canary := ses.canary work
  have guard := frame.guard ses
  have access := input.access ses
  have access2 := input2.access ses
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 192#64 - 8 = sp + 184#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  obtain ⟨-, t1, path1, pc1, tls1, top1, one1, two1, keep1, ref1, saved1⟩ := deleteEnter (f := f)
    linked room top kept ses.tls guard canary link one two access2 away2.reads target some
  have linked1 := linked.trace path1
  have source1 := source.after keep1
    (fun r mem => ((away.mono (deleteFrame sp (by decide) r mem)).reads)) (Clear.apart
      (r := (data, code.length)) fun r mem =>
        (input.place frame).2.mono (deleteFrame sp (by decide) r mem))
  obtain ⟨pc1', r1, f1, m1, fs1⟩ := t1
  dsimp only at *
  subst pc1 tls1
  obtain ⟨-, t2, path2, pc2, tls2, top2, live2, first2, size2, keep2, spill2, iter2, field2,
    ref2⟩ := deleteStart (f := f1) (fs := fs1) linked1 room top1 one1 two1 access away.reads
      source1 ref1
  have keep : Changes (spots sp [(16, 8), (120, 64), (8, 4), (24, 8), (72, 40)]) m0 t2.mem :=
    (keep1.mono (by simp +contextual [spots])).trans (keep2.mono (by simp +contextual [spots]))
  have mem2 : DeleteMemory H S base m0 (scriptBlocks (sp + 80#64) 0 ++
      (scriptBlocks data cap ++ rest)) [] (k + 18) g sp fs1 back script data t2.mem := by
    refine ⟨frame.changes work keep (by decide), HeapTrail.start.changes keep
      (frame.owned work (by decide)) fun r mem => ⟨_, by simp, deleteFrame sp (by decide) r mem⟩,
      saved1.changes keep2 (lo := 120) (n := 72) (StackBlock.clearSpot sp 120 72 (by decide))
        (by simp [deleteSaved]), ?_, iter2⟩
    have ref := (keep2.read (StackBlock.clearSpot sp 16 8 (by decide))).trans ref1
    simpa [Slots, deleteArgs] using ⟨ref, ref2⟩
  have result2 : DeleteResult t2.mem sp (sp + 80#64) 0 [] :=
    ⟨⟨.inl ⟨by simp, rfl, rfl, by rw [BitVec.add_assoc]; exact field2⟩, rfl⟩, spill2⟩
  have path : CheckedTrace p _ t2 := path1.trans path2
  have none := input.part frame (q := 0) (n := 0) (by omega)
  rw [show data + word 0 = data from BitVec.add_zero data] at none
  refine .code path (deleteInsert (total := code.length) ses frame mem2 (by simp [scriptBlocks])
    result2 (growthLeft_start most) (by simp) limit pc2 ⟨rfl, top2, fun _ _ => rfl, tls2,
      path.direction.trans df⟩ first2 size2 (by simp [word]) (by simp) none fun v state => ?_)
  refine deleteScan (q := 0) (out := []) ses frame input input2 some limit (fun v scanned => ?_)
    (by simpa [word] using state) live2
    ⟨by omega, by simp, by simp, by omega, by simp⟩
  obtain ⟨d, c, news, steps, cur, out, q, found, site, live, known, left, mem, result, r3, r5, r12,
    within, short, few, total, whole⟩ := scanned
  have nonempty : pat ≠ [] := by
    rintro rfl
    simp at some
  have spec : findAndDelete code pat = findAndDeleteFrom pat code := by
    simp [findAndDelete, nonempty]
  by_cases zero : found = 0
  · subst zero
    refine deleteDrop ses frame { mem with work := mem.work.fewer } known result input site
      live.found user fun w site ext => next w data cap site ?_
    rwa [spec, ← total, whole rfl]
  · have len : (code.drop q).length = code.length - q := List.length_drop
    have kept := input.part frame (q := q) (n := code.length - q) (by omega)
    rw [← len, List.take_length] at kept
    refine deleteTail ses frame mem known result left (by omega) limit site
      ⟨r3, by rw [len]; exact r5, by rw [len]; exact r12, live.found, ?_⟩ (by omega) (by omega) kept
      fun w state => deletePublish ses frame input state user fun w d c site ext =>
        next w d c site ?_
    · rw [live.last, len, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' within]
    · rwa [spec, ← total]

end BtcLean.Impl.ISA.X86.CheckSig

import BtcLean.Impl.ISA.RV64.CoreDeleteFinish
import BtcLean.Impl.ISA.RV64.CoreDeleteScan

/-!
  # FindAndDelete in the signature check on RV64

  The legacy signature check removes the serialized signature from the
  script code before it hashes the transaction.

  Checked claims:
  * The script object holds the reference result of findAndDelete.
  * Only the script object, its block and the function's stack change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (findAndDelete findAndDeleteFrom)
open StackBlock (spots)
open X86 (Slots Counts.value Counts.add)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {sp cell back script pattern data pdata : Word} {rest : List (Word × Nat)}
  {k cap pcap : Nat} {g : Nat → Word} {u : State} {post : State → Prop} {code pat : List UInt8}

/-- The script loses every occurrence of the pattern. -/
theorem deletePattern (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (call : Calling (sp + 224#64) g m delete back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem (scriptBlocks data cap ++ rest) (k + 18))
    (source : HeapScript u.mem script data cap code) (inside : Part (script, 32) S)
    (away : Apart (deleteRange sp) (script, 32)) (align : script.toNat % 8 = 0)
    (target : HeapScript u.mem pattern pdata pcap pat) (inside2 : Part (pattern, 32) S)
    (away2 : Apart (deleteRange sp) (pattern, 32)) (align2 : pattern.toNat % 8 = 0)
    (block2 : ∀ b ∈ scriptBlocks pdata pcap, b ∈ rest) (some : 0 < pat.length)
    (short : pat.length < 2 ^ 30) (limit : slack code.length ≤ heapLimit)
    (one : u.regs 10 = script) (two : u.regs 11 = pattern)
    (next : ∀ v d c, CallSite (sp + 224#64) g back v →
      Extended H S base u.mem v.mem rest (deleteRanges sp script data cap) k script d c
        (findAndDelete code pat) → Served p lib post v) :
    Served p lib post u := by
  have lim : heapLimit = 49152 := rfl
  have most : code.length ≤ 32768 := by unfold slack at limit; omega
  have room := frame.room ses
  have input : DeleteInput H S base u.mem (scriptBlocks data cap ++ rest) sp script data cap code :=
    ⟨source, inside, away, align, fun b mem => List.mem_append_left _ mem, _, work⟩
  have input2 : DeleteInput H S base u.mem (scriptBlocks data cap ++ rest) sp pattern pdata pcap
      pat := ⟨target, inside2, away2, align2,
    fun b mem => List.mem_append_right _ (block2 b mem), _, work⟩
  have linked := ses.code work
  have seen := frame.seen ses work
  have access := input.access ses
  have access2 := input2.access ses
  have form (none : pcap = 0) : pat.length ≤ 28 := by
    rcases target.form with ⟨le, -⟩ | ⟨bad, -⟩
    · exact le
    · omega
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨t1, path1, pc1, top1, two1, one1, keep1, saved1, gp, tp⟩ := deleteEnter linked room top
    kept link seen one two (field_access access2 align2 28#64 4 (by decide) (by decide))
    target.field short form some
  have linked1 := Linked.trace linked path1
  have source1 := source.after keep1
    (fun r mem => ((away.mono (deleteSpots sp (by decide) r mem)).reads)) (Clear.apart
      (r := (data, code.length)) fun r mem =>
        (input.place frame).2.mono (deleteSpots sp (by decide) r mem))
  obtain ⟨pc1', r1, m1⟩ := t1
  dsimp only at *
  subst pc1
  obtain ⟨t2, path2, pc2, live2, first2, cur2, size2, keep2, args2, iter2, field2⟩ :=
    deleteSetup linked1 room top1 one1 two1 access gp tp align away.reads source1 (by omega)
  have keep : Changes (spots sp [(104, 8), (120, 104), (0, 16), (64, 40)]) m0 t2.mem :=
    (keep1.mono (by simp +contextual [spots])).trans (keep2.mono (by simp +contextual [spots]))
  have mem2 : DeleteMemory H S base m0 (scriptBlocks data cap ++ rest) [] (k + 18) g sp cell back
      data (sp + 72#64) 0 [] t2.mem := by
    refine ⟨⟨frame.changes work keep (by decide), HeapTrail.start.changes keep
      (frame.owned work (by decide)) fun r mem => ⟨_, by simp, deleteSpots sp (by decide) r mem⟩,
      saved1.changes keep2 (lo := 104) (n := 120) (StackBlock.clearSpot sp 104 120 (by decide))
        (by simp [deleteSaved]), args2, iter2⟩, by simp [scriptBlocks],
      .inl ⟨by simp, rfl, rfl, by rw [BitVec.add_assoc]; exact field2⟩, rfl⟩
  have none := input.part frame (q := 0) (n := 0) (by omega) (by omega)
  rw [show data + word 0 = data from BitVec.add_zero data] at none
  refine .code (path1.trans path2) (deleteInsert (total := code.length) ses frame mem2
    (growthLeft_start most) (by simp) limit pc2 ⟨live2, first2, by simp [cur2, word]⟩ size2
    (by simp [word]) none fun v state => ?_)
  refine deleteScan (q := 0) (out := []) ses frame input input2 some short limit
    (fun v scanned => ?_) (by simpa [word] using state) ⟨by omega, by simp, by simp, by omega,
      by simp⟩
  obtain ⟨d, c, news, steps, cur, out, q, found, pc, live, size, first, raw, last, left, mem,
    within, small, few, total, whole⟩ := scanned
  have nonempty : pat ≠ [] := by
    rintro rfl
    simp at some
  have spec : findAndDelete code pat = findAndDeleteFrom pat code := by
    simp [findAndDelete, nonempty]
  by_cases zero : found = 0
  · subst zero
    refine deleteDrop ses frame ⟨{ mem.frame with work := mem.frame.work.fewer }, mem.known,
      mem.object⟩ input pc live.top live.global live.thread live.found size even fun w site ext =>
        next w data cap site ?_
    rwa [spec, ← total, whole rfl]
  · have len : (code.drop q).length = code.length - q := List.length_drop
    have kept := input.part frame (q := q) (n := code.length - q) (by omega) (by omega)
    rw [← len, List.take_length] at kept
    refine deleteRest ses frame mem left (by omega) limit pc
      ⟨live.top, first, by rw [len]; exact raw, by rw [len]; exact last, live.found, ?_,
        live.script, live.global, live.thread⟩ (by omega) (by omega) size kept
      fun w state => deletePublish ses frame input (by omega) state even fun w d c site ext =>
        next w d c site ?_
    · rw [live.last, len, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' within]
    · rwa [spec, ← total]

end BtcLean.Impl.ISA.RV64.CoreSpend

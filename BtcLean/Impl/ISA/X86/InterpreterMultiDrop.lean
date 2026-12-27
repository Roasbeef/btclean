import BtcLean.Impl.ISA.X86.CheckSigDelete
import BtcLean.Impl.ISA.X86.CheckSigPush
import BtcLean.Impl.ISA.X86.InterpreterMultiDropCode
import BtcLean.Impl.ISA.X86.InterpreterMultiPhase

/-!
  # The removal of the signatures from the script code on x86-64

  Checked claims:
  * One round serializes a signature as a push and removes it from the
    copied script code with FindAndDelete.
  * `dropLoop`: the loop removes all signatures in the order of the
    reference. For witness version 0 it changes nothing.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion CheckContext findAndDelete pushEncoding)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {fs data old out table tx cache d : Word} {E : EvalCall}
  {mine more rest : List (Word × Nat)} {k j n i c cap room outCap : Nat}
  {code last pat : List UInt8} {rows : List StackRow} {q : Nat → Word} {u : State}
  {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}

/-- The return link of a call keeps the slots of the frame. -/
theorem link_keeps {sp g' back target : Word} {o : Word} {i : Nat} {g : Nat → Word} {t : State}
    (call : Calling sp g' g m target back t)
    (sep : SlotsApart (18446744073709551608#64, 8) (o, i)) :
    readLE t.mem (sp + o) i = readLE m (sp + o) i := by
  rw [call.mem, linkSlot_eq]
  exact storeLE_changes.read (Clear.apart (r := (sp + o, i))
    (List.forall_mem_singleton.mpr sep.spots))

/-- After a use of the pushed signature its block is freed. -/
private theorem dropGive
    (ph : Phase p H lib S base start fs E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (mid : Middle H S first E false k data cap code (scriptBlocks d c) u.mem)
    (pushed : HeapScript u.mem (E.sp + 1056#64) d c pat)
    (site : CallSite E.sp fs q (evalEntry + 16951) u) (frame : q 5 = E.sp + 1840#64)
    (next : ∀ v, CallSite E.sp fs q (evalEntry + 16817) v → v.regs 1 = out →
      v.regs 8 = out + word (24 * rows.length) → Middle H S first E false k data cap code [] v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := fixed.frame.room ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have count {v : State} (site : CallSite E.sp fs q (evalEntry + 16960) v)
      (mid : Middle H S first E false k data cap code [] v.mem) : Served p lib post v := by
    have linked := ph.linked mid.work
    obtain ⟨head, end_⟩ := ph.header mid.keeps
    have flagsAt := ph.cell mid.keeps (o := 104#64) (i := 4) (by decide)
      (by simp [EvalCall.cells] : (104#64, 4, E.flags) ∈ E.cells)
    have vecAt := ph.cell mid.keeps (o := 160#64) (i := 8) (by decide)
      (by simp [EvalCall.cells] : (160#64, 8, E.vec) ∈ E.cells)
    obtain ⟨pc, r, f, m0, fs0⟩ := v
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    obtain ⟨-, t, path, pc, tls, mem, one, eight, same⟩ := dropCount (f := f) (fs := fs0) linked
      room' ((kept 5 (by simp [calleeSaved])).trans frame) flagsAt
      (by rw [spend.flagsArg]; exact (Eval.Consensus.masks flags).1) vecAt readVec head end_
    exact .code path (next t ⟨pc, (same 4 (by simp)).trans top, fun j mem =>
      (same j (List.mem_cons_of_mem _ mem)).trans (kept j mem), tls,
      path.direction.trans df⟩ one eight (mem ▸ mid))
  have linked := ph.linked mid.work
  have field := pushed.field
  rw [BitVec.add_assoc] at field
  have form := pushed.form
  have short := pushed.short
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, state⟩ := dropFree (f := f) (fs := fs0) (data := d) linked room' top
    ((kept 5 (by simp [calleeSaved])).trans frame) field (fun none => by
      rcases form with ⟨le, -⟩ | ⟨some, -⟩
      · exact le
      · omega) short
    (fun some => by
      rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · exact absurd none some
      · exact block.ptr)
  have df1 := path.direction.trans df
  by_cases none : c = 0
  · rw [ite_eq_left none] at state
    subst none
    obtain ⟨pc, tls, regs, mem⟩ := state
    exact .code path (count ⟨pc, by rw [regs]; exact top, by rw [regs]; exact kept, tls, df1⟩
      (mem ▸ mid))
  rw [ite_eq_right none] at state
  obtain ⟨heap, call, block, keep⟩ := state
  have link := call.changes (os := [(32, 4), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have mid1 := mid.stores fixed link (by decide) (by decide) (by decide)
  have blocks : scriptBlocks d c = [(d, c)] := ite_eq_right none
  rw [blocks] at mid1
  have work1 := mid1.work.perm (rest := (d, c) :: (scriptBlocks data cap ++ []))
    List.perm_middle
  refine .code path (CheckSig.giveBack ses fixed.frame (by decide) (by decide) call df1 (by decide)
    work1 (rs := [callRange E.sp, (d, c)]) .start ⟨callRange E.sp, by simp, .refl⟩
      ⟨(d, c), by simp, .refl⟩ block fun v site effect work2 _ => ?_)
  have mid2 : Middle H S first E false k data cap code [] v.mem := by
    refine mid1.step fixed effect.keeps (fun r mem => ?_) (fun r mem => ?_) work2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr ⟨(d, c), by simp, .refl⟩
      · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (work1.away _ List.mem_cons_self).mono_right (fixed.frame.slot _ _ (by decide))
      · exact SlotsApart.spots (r := (18446744073709547512#64, 4096)) (s := (1024#64, 32))
          (by decide)
  have linked2 := ph.linked mid2.work
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  have kept3 (j : Nat) (mem : j ∈ calleeSaved) := (kept2 j mem).trans (kept j mem)
  obtain ⟨-, w, path2, pc, tls, same, mem⟩ := dropBack (f := f2) (fs := fs2) linked2 room'
    ((kept3 5 (by simp [calleeSaved])).trans frame)
  exact .code path2 (count ⟨pc, (same 4 (by simp)).trans top2, fun j mem =>
    (same j (List.mem_cons_of_mem _ mem)).trans (kept3 j mem), tls,
      path2.direction.trans df2⟩ (mem ▸ mid2))

/-- One signature is removed from the script code. -/
private theorem dropOne {e : Nat}
    (ph : Phase p H lib S base start fs E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags .base)
    (mid : Middle H S first E false (k + 19) data cap code [] u.mem)
    (limit : slack code.length ≤ heapLimit)
    (site : CallSite E.sp fs q (evalEntry + 16248) u) (frame : q 5 = E.sp + 1840#64)
    (one : u.regs 1 = out) (eight : u.regs 8 = out + word (24 * rows.length))
    (inverse : q 15 = 12297829382473034411#64) (index : q 3 = -word e) (pos : 0 < e)
    (le : e ≤ rows.length)
    (next : ∀ v d c, CallSite E.sp fs q (evalEntry + 16817) v → v.regs 1 = out →
      v.regs 8 = out + word (24 * rows.length) →
      Middle H S first E false k d c
        (findAndDelete code (pushEncoding (rows[rows.length - e]'(by omega)).bytes)) [] v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := fixed.frame.room ses (by decide)
  have linked := ph.linked mid.work
  have few := le_trans ph.stage.stack.fits ph.stage.stack.small
  have lt : rows.length - e < rows.length := by omega
  have operand := ph.operand lt
  have small := ph.stage.short _ (List.getElem_mem lt)
  have versionAt := ph.cell mid.keeps (o := 168#64) (i := 4) (by decide)
    (by simp [EvalCall.cells] : (168#64, 4, E.version) ∈ E.cells)
  rw [spend.versionArg] at versionAt
  have split (z : Word) : E.sp - z + z = E.sp := BitVec.sub_add_cancel E.sp z
  have inner : StackFrame S 4224 80 (E.sp - 80#64) :=
    fixed.frame.callee (split 80#64).symm (by decide) (by decide) (by decide)
  have inner2 : StackFrame S 4112 192 (E.sp - 192#64) :=
    fixed.frame.callee (split 192#64).symm (by decide) (by decide) (by decide)
  have low : E.sp - 80#64 - BitVec.ofNat 64 4224 = E.sp + 18446744073709547312#64 := by bv_omega
  have low2 : E.sp - 192#64 - BitVec.ofNat 64 4112 = E.sp + 18446744073709547312#64 := by bv_omega
  have below : ∃ z ∈ midRanges E false, ISA.Part (E.sp + 18446744073709547312#64, 4304) z :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩
  have object : ISA.Part (E.sp + 1024#64, 32) S := fixed.frame.slot 1024#64 32 (by decide)
  have object2 : ISA.Part (E.sp + 1056#64, 32) S := fixed.frame.slot 1056#64 32 (by decide)
  have far : Apart (E.sp + 18446744073709547312#64, 4304) (E.sp + 1024#64, 32) :=
    SlotsApart.spots (r := (18446744073709547312#64, 4304)) (s := (1024#64, 32)) (by decide)
  have far2 : Apart (E.sp + 18446744073709547312#64, 4304) (E.sp + 1056#64, 32) :=
    SlotsApart.spots (r := (18446744073709547312#64, 4304)) (s := (1056#64, 32)) (by decide)
  have both : Apart (E.sp + 1056#64, 32) (E.sp + 1024#64, 32) :=
    SlotsApart.spots (r := (1056#64, 32)) (s := (1024#64, 32)) (by decide)
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have kept' := calleeSaved_all.mp kept
  obtain ⟨-, t, path, heap, call, r7, r6, keep, field⟩ := dropHead (legacy := true) (f := f)
    (fs := fs0) linked room' top (kept'.2.1.trans frame) versionAt one eight
    (kept'.2.2.2.2.2.trans inverse) (kept'.1.trans index) pos le (by omega)
  have df1 := path.direction.trans df
  have link := call.changes (os := [(1056, 32), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have mid1 := mid.stores fixed link (by decide) (by decide) (by decide)
  have empty : HeapScript t.mem (E.sp + 1056#64) (E.sp + 1056#64) 0 [] := by
    refine ⟨.inl ⟨by decide, rfl, rfl, ?_⟩, rfl⟩
    rw [BitVec.add_assoc]
    exact (link_keeps call (by decide)).trans field
  rw [← split 80#64] at call
  refine .code path (pushSignature ses inner call df1 (by decide) mid1.work object2
    (by rw [low]; exact far2) empty operand (by omega) r7 r6 fun v d c site ret ext => ?_)
  rw [split] at site
  have mid2 : Middle H S first E false (k + 18) data cap code (scriptBlocks d c) v.mem := by
    refine mid1.step fixed ext.trail.keeps (fun r mem => ?_) (fun r mem => ?_)
      (ext.work.perm (by simpa using List.perm_append_comm))
    · simp only [CheckSig.pushRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · rw [low]; exact .inl below
      · exact .inl ⟨(E.sp + 1024#64, 64), by simp [midRanges, midSlots, spots],
          .offsets (by decide)⟩
    · simp only [CheckSig.pushRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · rw [low]; exact far
      · exact both
  have pushed := ext.script
  have linked2 := ph.linked mid2.work
  clear ext
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  have kept3 (j : Nat) (mem : j ∈ calleeSaved) := (kept2 j mem).trans (kept j mem)
  obtain ⟨-, w, path2, call2, one2, two2⟩ := dropDelete (f := f2) (fs := fs2) linked2 room' top2
    ((kept3 5 (by simp [calleeSaved])).trans frame)
  have df3 := path2.direction.trans df2
  have link2 := call2.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  have mid3 := mid2.stores fixed link2 (by decide) (by decide) (by decide)
  have blocks : ∀ b ∈ scriptBlocks d c, b ∈ scriptBlocks data cap ++ scriptBlocks d c :=
    fun b mem => List.mem_append_right _ mem
  have pushed3 : HeapScript w.mem (E.sp + 1056#64) d c _ :=
    script_keeps mid2.work pushed object2 blocks
      (.changes link2 (fixed.frame.owned mid2.work (by decide)))
      (List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709551608#64, 8))
        (s := (1056#64, 32)) (by decide)))
      (fun r mem b own => ((mid2.work.away b (blocks b own)).mono_right
        (fixed.frame.slots (by decide) r mem)).symm)
  rw [← split 192#64] at call2
  refine .code path2 (deletePattern ses inner2 call2 df3 (by decide) mid3.work mid3.script object
    (by rw [deleteRange, low2]; exact far) pushed3 object2
    (by rw [deleteRange, low2]; exact far2) (fun b mem => mem) ?_ limit one2 (two2.trans ret)
    fun v d' c' site ext => ?_)
  · unfold pushEncoding
    grind
  rw [split] at site
  have apart := mid3.work.apart
  have mid4 : Middle H S first E false k d' c' (findAndDelete code
      (pushEncoding (rows[rows.length - e]'(by omega)).bytes)) (scriptBlocks d c) v.mem := by
    refine ⟨ext.work, mid3.work.beyond mid3.keeps ext.trail.keeps fun r mem => ?_, ext.script⟩
    simp only [deleteRanges, deleteRange, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · rw [low2]; exact .inl below
    · exact .inl ⟨(E.sp + 1024#64, 64), by simp [midRanges, midSlots, spots], .offsets (by decide)⟩
    · exact .inr ⟨r, List.mem_append_left _ mem, .refl⟩
  have pushed4 := script_keeps mid3.work pushed3 object2 blocks ext.trail.keeps
    (fun r mem => by
      simp only [deleteRanges, deleteRange, List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · rw [low2]; exact far2
      · exact both.symm
      · exact (mid3.work.away r (List.mem_append_left _ mem)).mono_right object2)
    (fun r mem b own => by
      simp only [deleteRanges, deleteRange, List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · exact ((mid3.work.away b (blocks b own)).mono_right inner2.inside).symm
      · exact ((mid3.work.away b (blocks b own)).mono_right object).symm
      · exact (List.pairwise_append.mp apart).2.2 r mem b own)
  exact dropGive ph spend mid4 pushed4 ⟨site.pc, site.top, fun j mem =>
    (site.kept j mem).trans (kept3 j mem), site.tls, site.direction⟩ frame fun v => next v d' c'

/-- The script code after the removal of one signature. -/
def stripped (version : SigVersion) (code sig : List UInt8) : List UInt8 :=
  if version = .base then findAndDelete code (pushEncoding sig) else code

/-- One round of the loop. -/
private theorem dropRound {e : Nat}
    (ph : Phase p H lib S base start fs E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (mid : Middle H S first E false (k + 19) data cap code [] u.mem)
    (limit : slack code.length ≤ heapLimit)
    (site : CallSite E.sp fs q (evalEntry + 16248) u) (frame : q 5 = E.sp + 1840#64)
    (one : u.regs 1 = out) (eight : u.regs 8 = out + word (24 * rows.length))
    (inverse : q 15 = 12297829382473034411#64) (index : q 3 = -word e) (pos : 0 < e)
    (le : e ≤ rows.length)
    (next : ∀ v d c, CallSite E.sp fs q (evalEntry + 16817) v → v.regs 1 = out →
      v.regs 8 = out + word (24 * rows.length) →
      Middle H S first E false k d c
        (stripped version code (rows[rows.length - e]'(by omega)).bytes) []
        v.mem → Served p lib post v) : Served p lib post u := by
  rcases spend.ecdsa with rfl | rfl
  · exact dropOne ph spend mid limit site frame one eight inverse index pos le next
  · have fixed := ph.fixed
    have room' := fixed.frame.room ph.ses (by decide)
    have linked := ph.linked mid.work
    have few := le_trans ph.stage.stack.fits ph.stage.stack.small
    have versionAt := ph.cell mid.keeps (o := 168#64) (i := 4) (by decide)
      (by simp [EvalCall.cells] : (168#64, 4, E.version) ∈ E.cells)
    rw [spend.versionArg] at versionAt
    obtain ⟨pc, r, f, m0, fs0⟩ := u
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    have kept' := calleeSaved_all.mp kept
    obtain ⟨-, t, path, pc, tls, mem, same⟩ := dropHead (legacy := false) (f := f) (fs := fs0)
      linked room' top (kept'.2.1.trans frame) versionAt one eight
      (kept'.2.2.2.2.2.trans inverse) (kept'.1.trans index) pos le (by omega)
    refine .code path (next t data cap ⟨pc, (same 4 (by simp)).trans top, fun j mem => ?_, tls,
      path.direction.trans df⟩ ((same 1 (by simp)).trans one) ((same 8 (by simp)).trans eight)
      (mem ▸ ⟨mid.work.fewer, mid.keeps, mid.script⟩))
    refine (same j ?_).trans (kept j mem)
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    omega

/-- The loop removes the signatures from the first one on. -/
theorem dropLoop
    (ph : Phase p H lib S base start fs E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version) :
    ∀ (sigs : List (List UInt8)) {e k : Nat} {data : Word} {cap : Nat} {code : List UInt8}
      {q : Nat → Word} {u : State}, sigs ≠ [] →
    Middle H S first E false (k + 19 * sigs.length) data cap code [] u.mem →
    slack code.length ≤ heapLimit → CallSite E.sp fs q (evalEntry + 16248) u →
    q 5 = E.sp + 1840#64 → u.regs 1 = out → u.regs 8 = out + word (24 * rows.length) →
    q 15 = 12297829382473034411#64 → q 3 = -word e → q 13 = -word (e + sigs.length) →
    ∀ _pos : 0 < e, ∀ le : e + sigs.length ≤ rows.length + 1,
    (∀ i (lt : i < sigs.length), sigs[i] = (rows[rows.length - (e + i)]'(by omega)).bytes) →
    (∀ v d c, CallSite E.sp fs (put q 3 (-word (e + sigs.length))) (evalEntry + 16830) v →
      v.regs 1 = out → v.regs 8 = out + word (24 * rows.length) →
      Middle H S first E false k d c (sigs.foldl (stripped version) code) []
        v.mem → Served p lib post v) →
    Served p lib post u := by
  intro sigs
  induction sigs with
  | nil => exact fun none => absurd rfl none
  | cons sig sigs ih =>
    intro e k data cap code q u _ mid limit site frame one eight inverse index end_ pos le each next
    simp only [List.length_cons] at *
    have size : (sig :: sigs).length = sigs.length + 1 := List.length_cons
    have few := le_trans ph.stage.stack.fits ph.stage.stack.small
    refine dropRound ph spend (k := k + 19 * sigs.length) (e := e)
      (by rwa [show k + 19 * (sigs.length + 1) = k + 19 * sigs.length + 19 by omega] at mid) limit
      site frame one eight inverse index pos (by omega) fun v d c site one eight mid2 => ?_
    have head := each 0 (by omega)
    simp only [List.getElem_cons_zero, Nat.add_zero] at head
    rw [← head] at mid2
    have linked := ph.linked mid2.work
    obtain ⟨pc, r, f, m0, fs0⟩ := v
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    have kept' := calleeSaved_all.mp kept
    obtain ⟨-, t, path, pc, tls, mem, three, same⟩ := dropNext (f := f) (fs := fs0) linked
      (kept'.1.trans index) (kept'.2.2.2.1.trans end_) (by omega) (by omega)
    have site : CallSite E.sp fs0 (put q 3 (-word (e + 1)))
        (if e + 1 = e + (sigs.length + 1) then evalEntry + 16830 else evalEntry + 16248) t := by
      refine ⟨pc, (same 4 (by simp)).trans top, calleeSaved_all.mpr
        ⟨three, ?_, ?_, ?_, ?_, ?_⟩, tls,
        path.direction.trans df⟩
      · exact (same 5 (by simp)).trans kept'.2.1
      · exact (same 12 (by simp)).trans kept'.2.2.1
      · exact (same 13 (by simp)).trans kept'.2.2.2.1
      · exact (same 14 (by simp)).trans kept'.2.2.2.2.1
      · exact (same 15 (by simp)).trans kept'.2.2.2.2.2
    have one := (same 1 (by simp)).trans one
    have eight := (same 8 (by simp)).trans eight
    refine .code path ?_
    rw [← mem] at mid2
    by_cases done : sigs = []
    · subst done
      rw [ite_eq_left (by simp)] at site
      exact next t d c site one eight mid2
    · have some : 0 < sigs.length := List.length_pos_iff.mpr done
      rw [ite_eq_right (by omega)] at site
      refine ih done mid2 ?_ site frame one eight inverse rfl
        (end_.trans (by rw [show e + (sigs.length + 1) = e + 1 + sigs.length by omega])) (by omega)
        (by omega) (fun i lt => ?_) fun v d c site => next v d c
          ⟨site.pc, site.top, fun j mem => ?_,
          site.tls, site.direction⟩
      · refine le_trans ?_ limit
        have : (stripped version code sig).length ≤ code.length := by
          unfold stripped
          split
          · exact Script.findAndDelete_length_le ..
          · exact le_rfl
        unfold slack
        omega
      · have := each (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]
        simp only [show e + (i + 1) = e + 1 + i by omega]
      · refine (site.kept j mem).trans ?_
        by_cases eq : j = 3
        · subst eq
          simp only [put_apply, ↓reduceIte]
          rw [show e + 1 + sigs.length = e + (sigs.length + 1) by omega]
        · simp only [put_apply, eq, ↓reduceIte]

end BtcLean.Impl.ISA.X86.Interpreter.Multi

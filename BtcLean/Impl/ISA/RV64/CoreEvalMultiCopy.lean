import BtcLean.Impl.ISA.RV64.CoreEvalMultiCopyCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiMiddle

/-!
  # The copy of the script code for CHECKMULTISIG on RV64

  Checked claims:
  * `copyPhase`: a script code of at most 28 bytes goes to the object in the
    frame, a longer one to a new block. The object then holds the bytes of
    the script after the last separator.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first : Memory} {cell old out sigs : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room outCap : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {spill : List (Word × Nat × Word)}

/-- The bytes that are copied. -/
structure Source (p : Permissions) (H : Heap (Data p)) (first : Memory) (E : EvalCall) :
    Prop where
  /-- They end at the end of the script. -/
  stop : E.stop = E.codeStart + word E.scriptCode.length
  /-- They can be read. -/
  read : Span p.readable E.codeStart E.scriptCode.length
  /-- They are in use. -/
  own : H.Owned first E.codeStart E.scriptCode.length
  /-- They are not in the frame. -/
  frame : Apart E.range (E.codeStart, E.scriptCode.length)
  /-- They are not the status word. -/
  err : Apart (E.err, 4) (E.codeStart, E.scriptCode.length)
  /-- Their values. -/
  bytes : ShaReply.argument first E.codeStart (word E.scriptCode.length) = E.scriptCode
  /-- Their number. -/
  small : E.scriptCode.length ≤ 10000

/-- The script holds the bytes. -/
theorem Phase.source
    (ph : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (within : E.separator ≤ E.code.length) : Source p H first E := by
  obtain ⟨own, data⟩ := ph.stage.scriptData ph.fixed
  have fits := ph.fixed.short ph.notTap
  have len : E.scriptCode.length = E.code.length - E.separator := List.length_drop
  have part : ISA.Part (E.codeStart, E.scriptCode.length) (E.data, E.code.length) := by
    refine ISA.Part.at_ (s := (E.data, E.code.length)) (word E.separator) _ ?_
    rw [X86.Counts.value (by omega), len, Nat.add_sub_cancel' within]
  refine ⟨?_, span_part ph.fixed.read part ⟨_, ph.fixed.ses.last⟩, ?_,
    (ph.fixed.clear _ (by simp [EvalCall.ranges])).mono_right part,
    (ph.fixed.clear _ (by simp [EvalCall.ranges])).mono_right part, ?_, by omega⟩
  · rw [len, EvalCall.stop, EvalCall.codeStart, BitVec.add_assoc, X86.Counts.add,
      Nat.add_sub_cancel' within]
  · rw [len]
    exact own.field E.separator (E.code.length - E.separator) (by omega)
  · rw [len]
    exact argument_drop within (by omega) data

/-- The slots that the copy changes. -/
def copySlots : List (Word × Nat) :=
  [(144#64, 16), (160#64, 8), (176#64, 8), (896#64, 32), (18446744073709547520#64, 4096)]

/-- The registers after the counts are among those that the copy keeps. -/
private theorem copyLive {f r : Nat → Word} {x : Word} (live : Regs (bodyLive E x) r)
    (kept : ∀ j ∈ copyKept, j ≠ 25 → j ≠ 16 → f j = r j) : Regs (bodyLive E x) f :=
  live.keep [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27, 8, 20, 26] rfl fun j mem =>
    have := (by decide : ∀ j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27, 8, 20, 26],
      j ∈ copyKept ∧ j ≠ 25 ∧ j ≠ 16) j mem
    kept j this.1 this.2.1 this.2.2

/-- What the code expects after the copy. -/
private def Copied {p : Permissions} (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (first : Memory) (E : EvalCall) (spill : List (Word × Nat × Word)) (k : Nat)
    (out x sigs : Word) : Prop :=
  ∀ v d c, v.pc = evalEntry + 10612 → Regs (bodyLive E x) v.regs → v.regs 13 = out →
    v.regs 14 = out → v.regs 16 = sigs →
    Middle H S first E spill k d c E.scriptCode [] v.mem → Served p lib post v

/-- A short script code goes to the object in the frame. -/
private theorem copyShort {r : Nat → Word}
    (ph : Phase p H lib S base start cell E mine (k + 1) first n old room last out outCap rows)
    (source : Source p H first E) (short : E.scriptCode.length ≤ 28)
    (live : Regs (bodyLive E (out + word (24 * rows.length))) r) (r13 : r 13 = out)
    (r14 : r 14 = out) (r16 : r 16 = sigs) (cells : Cells first E.sp spill)
    (fit : ∀ z ∈ slotsOf spill, (z.1 + 65776#64).toNat + z.2 ≤ 67520)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ copySlots, SlotsApart o z)
    (next : Copied H lib post S first E spill k out (out + word (24 * rows.length)) sigs) :
    Served p lib post ⟨evalEntry + 10482, r, first⟩ := by
  have fixed := ph.fixed
  have work0 : HeapWork H S first first [] (k + 1) := .start ph.stage.work.stack ph.stage.work.room
  have dataAt := ph.stage.cells (48#64, 8, E.codeStart) (by simp [EvalCall.cells])
  obtain ⟨⟨r2, -, -, r9, -, -, -, -, -, -, r27⟩, -, -, r26⟩ := bodyLive_all live
  obtain ⟨t, path, pc, kept, t13, t14, keep, size, data⟩ := copyInline (ph.linked work0) ph.area r2
    dataAt (r27.trans source.stop) r9 ph.readVec fixed.vecEven ph.stage.stack.first
    ph.stage.stack.last fixed.apart.reads r13 r14 r26 short source.read source.frame.reads
  have keep' : H.Keeps (spots E.sp [(896#64, 32)]) first t.mem :=
    .changes keep (fixed.frame.owned work0 (by decide))
  refine .code path (next t (E.sp + 896#64) 0 pc (copyLive live fun j mem one _ => kept j mem one)
    t13 t14 ((kept 16 (by decide) (by decide)).trans r16)
    ⟨(fixed.frame.changes work0 keep (by decide)).fewer, keep'.parts (mid_parts (by decide)),
      ⟨.inl ⟨short, rfl, rfl, ?_⟩, data.trans source.bytes⟩, cells_apart cells keep
        fun z mem => List.forall_mem_singleton.mpr (clear z mem _ (by simp [copySlots])).spots,
      fit⟩)
  rw [BitVec.add_assoc]
  exact size

/-- The block of a longer script code is filled. -/
private theorem copyLong {r : Nat → Word} {m : Memory} {a : Word}
    (ph : Phase p H lib S base start cell E mine (k + 1) first n old room last out outCap rows)
    (source : Source p H first E) (large : 28 < E.scriptCode.length)
    (work : HeapWork H S first m [(a, E.scriptCode.length)] k)
    (trail : HeapTrail H (midRanges E) first m [(a, E.scriptCode.length)]) (nonzero : a ≠ 0)
    (live : Regs (bodyLive E (out + word (24 * rows.length))) r) (r10 : r 10 = a)
    (length : r 25 = word E.scriptCode.length) (s144 : readLE m (E.sp + 144#64) 8 =
      word E.scriptCode.length) (s152 : readLE m (E.sp + 152#64) 8 = sigs)
    (s160 : readLE m (E.sp + 160#64) 8 = out) (s176 : readLE m (E.sp + 176#64) 8 = out)
    (cells : Cells m E.sp spill)
    (fit : ∀ z ∈ slotsOf spill, (z.1 + 65776#64).toNat + z.2 ≤ 67520)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ copySlots, SlotsApart o z)
    (next : Copied H lib post S first E spill k out (out + word (24 * rows.length)) sigs) :
    Served p lib post ⟨evalEntry + 10540, r, m⟩ := by
  have fixed := ph.fixed
  have small := source.small
  have value : (word E.scriptCode.length).toNat = E.scriptCode.length := X86.Counts.value (by omega)
  obtain ⟨⟨r2, -, -, r9, -, -, -, -, -, -, r27⟩, -, -, r26⟩ := bodyLive_all live
  obtain ⟨head, end_⟩ := ph.header trail.keeps
  have dataAt := ph.constant trail.keeps (o := 48#64) (i := 8) (by decide)
    (by simp [EvalCall.cells] : (48#64, 8, E.codeStart) ∈ E.cells)
  have write : Span p.writable a E.scriptCode.length :=
    ph.ses.writable work (r := (a, E.scriptCode.length)) ⟨_, by simp, .refl⟩
  have away := work.away _ List.mem_cons_self
  have clearSource : ∀ r ∈ midRanges E, Apart r (E.codeStart, E.scriptCode.length) :=
    List.forall_mem_cons.mpr ⟨source.err, fun r mem =>
      source.frame.mono (E.slots midSlots_fit r mem)⟩
  have data2 : ShaReply.argument m E.codeStart (word E.scriptCode.length) = E.scriptCode :=
    (trail.keeps.argument (value.symm ▸ source.own) (value.symm ▸
      Clear.apart (r := (E.codeStart, E.scriptCode.length)) clearSource)).trans source.bytes
  have gap : Apart (a, E.scriptCode.length) (E.codeStart, E.scriptCode.length) :=
    fun x hit hit' => work.fresh _ List.mem_cons_self x hit
      (Heap.Owned.hit (r := (E.codeStart, E.scriptCode.length)) source.own hit')
  obtain ⟨w, path, pc, kept, w16, w13, w14, mid, keep2, size, ptr, cap_, copy⟩ :=
    copyResume (ph.linked work) ph.area r2 dataAt (r27.trans source.stop) length r9 ph.readVec
      fixed.vecEven head end_ fixed.apart.reads s144 s152 s160 s176 r26 r10 nonzero (by omega)
      (by omega) source.read write gap.reads (away.mono_right fixed.inside).reads
  have fields : Apart (a, E.scriptCode.length) (E.sp + 896#64, 32) :=
    away.mono_right (fixed.frame.slot _ _ (by decide))
  have work3 := fixed.frame.changes work keep2 (by decide)
  have inside3 : ∀ r ∈ [(a, E.scriptCode.length)], ∃ q ∈ S :: [(a, E.scriptCode.length)],
      ISA.Part r q := List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩
  have clearField (o : Nat) (i : Nat) (fit : o + i ≤ 32) :
      Clear [(a, E.scriptCode.length)] (E.sp + 896#64 + BitVec.ofNat 64 o) i :=
    (Clear.apart (r := (E.sp + 896#64, 32)) (List.forall_mem_singleton.mpr fields)).field o i fit
  have trail3 := (trail.changes keep2 (fixed.frame.owned work (by decide))
    fun r mem => (mid_parts (by decide) r mem).imp fun q h => ⟨List.mem_append_left _ h.1,
      h.2⟩).changes copy.changes (fun r mem => work3.owned (inside3 r mem))
        (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩)
  have blocks : scriptBlocks a E.scriptCode.length = [(a, E.scriptCode.length)] :=
    ite_eq_right (by omega)
  have cells2 := cells_apart cells keep2 fun z mem => List.forall_mem_singleton.mpr
    (clear z mem _ (by simp [copySlots])).spots
  refine .code path (next w a E.scriptCode.length pc (copyLive live fun j mem _ two =>
    kept j mem two) w13 w14 w16 ⟨by rw [blocks]; exact work3.changes copy.changes inside3,
      trail3.keeps, ⟨.inr ⟨by omega, ⟨?_, ?_, ?_, le_rfl, by omega⟩⟩, ?_⟩,
      cells_apart cells2 copy.changes fun z mem => List.forall_mem_singleton.mpr
        (away.mono_right ((E.slot z.1 z.2 (fit z mem)).trans fixed.frame.inside)), fit⟩)
  · refine (copy.changes.read (clearField 28 4 (by decide))).trans ?_
    rw [BitVec.add_assoc]
    exact size
  · have := clearField 0 8 (by decide)
    rw [BitVec.add_zero] at this
    exact (copy.changes.read this).trans ptr
  · refine (copy.changes.read (clearField 8 4 (by decide))).trans ?_
    rw [BitVec.add_assoc]
    exact cap_
  · refine (copy.argument (by omega)).trans (Eq.trans ?_ data2)
    refine keep2.argument (value.symm ▸ Clear.apart (r := (E.codeStart, E.scriptCode.length)) ?_)
    exact List.forall_mem_singleton.mpr (source.frame.mono (E.slot _ _ (by decide)))

/-- The handler gets its own copy of the script code. -/
theorem copyPhase
    (ph : Phase p H lib S base start cell E mine (k + 1) first n old room last out outCap rows)
    (within : E.separator ≤ E.code.length) (pc : u.pc = evalEntry + 10482) (mem : u.mem = first)
    (live : Regs (bodyLive E (out + word (24 * rows.length))) u.regs) (r13 : u.regs 13 = out)
    (r14 : u.regs 14 = out) (r16 : u.regs 16 = sigs) (cells : Cells first E.sp spill)
    (fit : ∀ z ∈ slotsOf spill, (z.1 + 65776#64).toNat + z.2 ≤ 67520)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ copySlots, SlotsApart o z)
    (next : ∀ v d c, v.pc = evalEntry + 10612 →
      Regs (bodyLive E (out + word (24 * rows.length))) v.regs → v.regs 13 = out →
      v.regs 14 = out → v.regs 16 = sigs →
      Middle H S first E spill k d c E.scriptCode [] v.mem → Served p lib post v) :
    Served p lib post u := by
  have source := ph.source within
  obtain ⟨pcU, r, m0⟩ := u
  dsimp only at *
  subst mem pc
  by_cases short : E.scriptCode.length ≤ 28
  · exact copyShort ph source short live r13 r14 r16 cells fit clear next
  have fixed := ph.fixed
  have small := source.small
  have work0 : HeapWork H S m0 m0 [] (k + 1) := .start ph.stage.work.stack ph.stage.work.room
  have dataAt := ph.stage.cells (48#64, 8, E.codeStart) (by simp [EvalCall.cells])
  obtain ⟨⟨r2, -, -, r9, -, -, -, -, -, -, r27⟩, -, -, r26⟩ := bodyLive_all live
  obtain ⟨t, path, heap, call, count, keep, s144, s152, s160, s176⟩ := copyRequest
    (ph.linked work0) ph.area r2 dataAt (r27.trans source.stop) (by omega) (by omega)
  obtain rfl : t.mem = heap := call.mem
  have work1 := fixed.frame.changes work0 keep (by decide)
  have trail1 : HeapTrail H (midRanges E) m0 t.mem [] :=
    HeapTrail.start.changes keep (fixed.frame.owned work0 (by decide))
      (by simpa using mid_parts (E := E) (os := askSlots) (by decide))
  have cells1 := cells_apart cells keep fun z mem r own => by
    obtain ⟨o, own', rfl⟩ := List.mem_map.mp own
    exact (clear z mem o ((by decide : ∀ o ∈ askSlots, o ∈ copySlots) o own')).spots
  refine .code path (request ph.ses fixed.frame (by decide) call (by decide) work1 trail1
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩ count (by omega)
    (by unfold heapLimit; omega) fun v site effect work2 trail2 => ?_)
  have slot2 (o : Word) (i : Nat) (fit : (o + 65776#64).toNat + i ≤ 67520)
      (sep : SlotsApart (18446744073709547520#64, 4096) (o, i)) :
      readLE v.mem (E.sp + o) i = readLE t.mem (E.sp + o) i :=
    effect.keeps.read (work1.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self,
      fixed.frame.slot o i fit⟩) (Clear.apart (r := (E.sp + o, i))
        (List.forall_mem_singleton.mpr sep.spots))
  have cells2 : Cells v.mem E.sp spill := by
    rintro ⟨o, i, x⟩ own
    have mem : (o, i) ∈ slotsOf spill := List.mem_map.mpr ⟨(o, i, x), own, rfl⟩
    exact (slot2 o i (fit (o, i) mem) (clear (o, i) mem _ (by simp [copySlots]))).trans
      (cells1 _ own)
  have back (j : Nat) (mem : j ∈ 2 :: saved) (far : j ≠ 25) : v.regs j = r j := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact site.top.trans r2.symm
    · exact (site.kept j mem).trans (by simp [put_apply, far])
  obtain ⟨pc, r', m2⟩ := v
  obtain rfl : pc = _ := site.pc
  exact copyLong ph source (by omega) work2 trail2 effect.nonzero
    (live.keep [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27, 8, 20, 26] rfl fun j mem =>
      have := (by decide : ∀ j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27, 8, 20, 26],
        j ∈ 2 :: saved ∧ j ≠ 25) j mem
      back j this.1 this.2) rfl ((site.kept 25 (by decide)).trans rfl)
    ((slot2 144#64 8 (by decide) (by decide)).trans s144)
    ((slot2 152#64 8 (by decide) (by decide)).trans (s152.trans r16))
    ((slot2 160#64 8 (by decide) (by decide)).trans (s160.trans r13))
    ((slot2 176#64 8 (by decide) (by decide)).trans (s176.trans r13)) cells2 fit clear next

end BtcLean.Impl.ISA.RV64.CoreEval.Multi

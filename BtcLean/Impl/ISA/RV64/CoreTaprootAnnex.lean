import BtcLean.Impl.ISA.Core.AnnexHead
import BtcLean.Impl.ISA.RV64.CoreFrameCalls
import BtcLean.Impl.ISA.RV64.CoreTaprootAnnexCode
import BtcLean.Impl.ISA.RV64.CoreTaprootMarked

/-!
  # The annex in RV64 VerifyWitnessProgram

  Checked claims:
  * If the last of two or more items starts with 0x50, its hash goes into the
    execution data and the number of items goes down by one.
  * Otherwise the execution data has no annex.
  * One remaining item leads to the key path and more lead to the script path.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open CoreEval (Regs)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src back : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {n k : Nat} {rows : List StackRow} {row : StackRow} {u : State}
  {post : State → Prop} {vals : List (Nat × Word)} {bytes : List UInt8}

/-- The slots that the hash functions may change. -/
private def annexSlots : List (Word × Nat) :=
  [(18446744073709547520#64, 4096), (448#64, 104), (216#64, 32), (594#64, 32)]

/-- The slots of the hash functions avoid the variables. -/
private theorem annex_apart : ∀ o ∈ annexSlots, ∀ z ∈ cellSlots (startCells C),
    SlotsApart o z := by
  simp only [annexSlots, startCells, execCells, ProgramCall.cells, cellSlots, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  decide

/-- A call of a hash function keeps the variables. -/
private theorem annexService {s : CoreSha.Service} (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (pc : u.pc = s.base) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (regs : Regs vals u.regs) (own : ∀ v ∈ vals, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp))
    (top : u.regs 2 = C.sp) (needs : s.needs p u)
    (out : ∀ r ∈ s.writes u, r ∈ spots C.sp annexSlots)
    (next : ∀ v, VerifySite vals back v → s.effect u v →
      Changes (spots C.sp annexSlots) u.mem v.mem →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (startCells C) [] →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  refine h.sha cover fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩ even needs
    fun v site keep effect => ?_
  have keep : Changes ([] ++ spots C.sp annexSlots) u.mem v.mem :=
    keep.parts fun r mem => ⟨r, out r mem, .refl⟩
  exact next v ⟨site.pc, returnRegs regs site own⟩ effect (by simpa using keep)
    (h.store (rs := []) fixed keep (by simp) (by decide) annex_apart start_clear.fits)

/-- The context of the hash can be used by the hash functions. -/
private theorem receiver (fixed : FrameFixed p H lib S base C.cell programShape C.sp C.rest)
    (top : u.regs 2 = C.sp) (obj : u.regs 10 = C.sp + 448#64) : CoreSha.Receiver p u := by
  rw [CoreSha.Receiver, CoreSha.Below, call_below top, obj]
  exact ⟨fixed.room.even 448#64 8 (by decide), fixed.room.span 448#64 104 (by decide),
    fixed.room.own 448#64 104 (by decide), (SlotsApart.spots
      (r := (18446744073709547520#64, 4096)) (s := (448#64, 104)) (by decide)).reads⟩

/-- The ranges of a call on the context are slots of the hash. -/
private theorem contextWrites {s : CoreSha.Service} (top : u.regs 2 = C.sp)
    (obj : u.regs 10 = C.sp + 448#64) (plain : s.writes u = [(u.regs 2 - 4096, 4096),
      (u.regs 10, 104)]) : ∀ r ∈ s.writes u, r ∈ spots C.sp annexSlots := by
  intro r mem
  simp only [plain, call_below top, obj, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp [annexSlots, spots]

/-- The context is cleared and set up. -/
private theorem hashBegin (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (site : VerifySite (C.tap vec src (n + 2)) (programEntry + 1072) u)
    (slot : u.regs 24 = src + word (24 * (n + 1)))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (next : ∀ v, VerifySite (C.annexing vec src (n + 1) (src + word (24 * (n + 1))))
        (programEntry + 1100) v → Core.Sha.Buffered v.mem (C.sp + 448#64) [] →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (startCells C) [] →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, r10, -, r12, regsT, memT⟩ := annexFill linked hold slot
  rw [← memT] at h
  have top := (annexingRegs regsT).1
  have wide : (t.regs 12).toNat = 104 := by rw [r12]; rfl
  refine .code path (annexService (s := .fill) world cover h pcT linkT (by decide) regsT
    annexingOwn top ⟨?_, ?_⟩ (fun q mem => ?_) fun v site _ _ h1 => ?_)
  · rw [r10, wide]
    exact fixed.room.own 448#64 104 (by decide)
  · rw [r10, wide, CoreSha.Below, call_below top]
    exact (SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (448#64, 104))
      (by decide)).reads
  · simp only [CoreSha.Service.writes, call_below top, r10, wide, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [annexSlots, spots]
  have linked := world.linked.work fixed.ses h1.work
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, r10, regsT, memT⟩ := annexStart linked hold
  rw [← memT] at h1
  have top := (annexingRegs regsT).1
  refine .code path (annexService (s := .construct) world cover h1 pcT linkT (by decide) regsT
    annexingOwn top (receiver fixed top r10) (contextWrites top r10 rfl)
    fun v site effect _ h2 => next v site (r10 ▸ effect) h2)

/-- The hash takes in the length and the bytes of the annex, and the digest
goes into the execution data. -/
theorem hashAnnex (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p)) (input : RowsInput H p.readable S base src rows)
    (at_ : rows[n + 1]? = some row) (long : 0 < row.bytes.length)
    (site : VerifySite (C.tap vec src (n + 2)) (programEntry + 1072) u)
    (slot : u.regs 24 = src + word (24 * (n + 1)))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (next : ∀ v, VerifySite (C.marking vec src (n + 1)) (programEntry + 914) v →
      v.regs 14 = 1 → argument v.mem (C.sp + 594#64) 32#64 = shaAnnex row.bytes →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (startCells C) [] →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have few := input.few
  have mem := List.getElem_mem lt
  have far := input.rowAway _ mem
  have header : Apart (C.sp - BitVec.ofNat 64 67696, 67696 + 800)
      (src + word (24 * (n + 1)), 24) := by
    refine (input.away.mono fixed.frame.inside).mono_right (Part.at_ (s := (src,
      24 * rows.length)) _ 24 ?_)
    rw [X86.Counts.value (by omega)]
    dsimp only
    omega
  have headerAway := (header.mono_right (Part.head (k := 16) (by decide))).reads
  have away {o : Word × Nat} (fit : programShape.Fits [o]) :
      Apart (C.sp + o.1, o.2) (rows[n + 1].ptr, rows[n + 1].bytes.length) :=
    far.mono (fixed.stacked fit _ (by simp [spots]))
  refine hashBegin world cover site slot h fun v site ctx h1 => ?_
  -- The length.
  have linked := world.linked.work fixed.ses h1.work
  have item := input.now h1.work lt
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, r10, r11, regsT, memT⟩ := annexCount linked hold
    (by simpa using item.read.field 0 16 (by decide)) item.even headerAway item.first item.last
  rw [← memT] at h1 ctx
  have top := (annexingRegs regsT).1
  refine .code path (annexService (s := .count) world cover h1 pcT linkT (by decide) regsT
    annexingOwn top (receiver fixed top r10) (contextWrites top r10 rfl)
    fun v site effect _ h2 => ?_)
  have ctx2 := effect [] (r10 ▸ ctx) (by
    have := CompactSize.encode_length_le (UInt64.ofBitVec (t.regs 11))
    simp only [List.length_nil]
    omega)
  rw [r10, r11, List.nil_append] at ctx2
  -- The bytes.
  have linked := world.linked.work fixed.ses h2.work
  have item := input.now h2.work lt
  have small := item.small
  have value : (word rows[n + 1].bytes.length).toNat = rows[n + 1].bytes.length :=
    X86.Counts.value (by omega)
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, regsT, memT, call⟩ := annexWrite linked hold
    (by simpa using item.read.field 0 16 (by decide)) item.even headerAway item.first item.last
    small
  split at call
  · omega
  obtain ⟨pcT, linkT, r10, r11, r12⟩ := call
  rw [← memT] at h2 ctx2
  have top := (annexingRegs regsT).1
  have same : argument t.mem rows[n + 1].ptr (word rows[n + 1].bytes.length) =
      rows[n + 1].bytes := memT ▸ item.data
  refine .code path (annexService (s := .write) world cover h2 pcT linkT (by decide) regsT
    annexingOwn top ⟨receiver fixed top r10, ?_, ?_, ?_⟩ (contextWrites top r10 rfl)
    fun v site effect _ h3 => ?_)
  · rw [r11, r12, value]
    exact item.source
  · rw [r10, r11, r12, value]
    exact (away (o := (448#64, 104)) (by decide)).reads
  · rw [r11, r12, value, CoreSha.Below, call_below top]
    exact (away (o := (18446744073709547520#64, 4096)) (by decide)).reads
  have ctx3 := effect.1 _ (r10 ▸ ctx2) (by
    rw [r11, r12, same]
    have := CompactSize.encode_length_le (UInt64.ofBitVec (word rows[n + 1].bytes.length))
    omega)
  rw [r10, r11, r12, same] at ctx3
  -- The digest.
  have linked := world.linked.work fixed.ses h3.work
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, r10, r11, regsT, keep⟩ := annexFinish linked fixed.room hold
  have digestGap : ∀ o ∈ digestSlots, ∀ z ∈ cellSlots (startCells C), SlotsApart o z :=
    fun o mem => annex_apart o (by simp [digestSlots] at mem; simp [annexSlots, mem])
  have h4 := h3.store (rs := []) (os := digestSlots) fixed (by simpa using keep) (by simp)
    (by decide) digestGap start_clear.fits
  have ctx4 := ctx3.changes keep (.single (SlotsApart.spots (sp := C.sp) (r := (216#64, 32))
    (s := (448#64, 104)) (by decide)).reads)
  have top := (annexingRegs regsT).1
  refine .code path (annexService (s := .finalize) world cover h4 pcT linkT (by decide) regsT
    annexingOwn top ⟨receiver fixed top r10, ?_, ?_, ?_⟩ (fun q mem => ?_)
    fun v site effect _ h5 => ?_)
  · rw [r11]
    exact fixed.room.own 216#64 32 (by decide)
  · rw [r10, r11]
    exact (SlotsApart.spots (r := (448#64, 104)) (s := (216#64, 32)) (by decide)).reads
  · rw [r11, CoreSha.Below, call_below top]
    exact (SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (216#64, 32))
      (by decide)).reads
  · simp only [CoreSha.Service.writes, call_below top, r10, r11, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [annexSlots, spots]
  have digest := effect _ (r10 ▸ ctx4)
  rw [r11] at digest
  -- The copy.
  have linked := world.linked.work fixed.ses h5.work
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, r10, r11, r12, regsT, memT⟩ := annexCopy linked hold
  rw [← memT] at h5 digest
  have top := (annexingRegs regsT).1
  have wide : (t.regs 12).toNat = 32 := by rw [r12]; rfl
  refine .code path (annexService (s := .copy) world cover h5 pcT linkT (by decide) regsT
    annexingOwn top ⟨?_, ?_, ?_, ?_, ?_⟩ (fun q mem => ?_) fun v site effect _ h6 => ?_)
  · rw [r10, wide]
    exact fixed.room.own 594#64 32 (by decide)
  · rw [r10, wide, CoreSha.Below, call_below top]
    exact (SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (594#64, 32))
      (by decide)).reads
  · rw [r11, wide]
    exact fixed.room.span 216#64 32 (by decide)
  · rw [r10, r11, wide]
    exact (SlotsApart.spots (r := (594#64, 32)) (s := (216#64, 32)) (by decide)).reads
  · rw [r11, wide, CoreSha.Below, call_below top]
    exact (SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (216#64, 32))
      (by decide)).reads
  · simp only [CoreSha.Service.writes, call_below top, r10, wide, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [annexSlots, spots]
  have copied := effect.1
  rw [r10, r11, r12, digest] at copied
  -- Back to the marks.
  have linked := world.linked.work fixed.ses h6.work
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regsT, r14, memT⟩ := annexDone linked hold
  rw [← memT] at h6 copied
  exact .code path (next t ⟨pcT, regsT⟩ r14 (copied.trans rfl) h6)

/-- The cells after the marks are kept from the start. -/
private theorem marked_sub : ∀ v ∈ markedCells C, v ∈ startCells C := by
  intro v mem
  simp only [markedCells, startCells, execCells, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- The marks avoid the variables. -/
private theorem marks_apart : ∀ o ∈ markSlots, ∀ z ∈ cellSlots (markedCells C),
    SlotsApart o z := by
  simp only [markSlots, markedCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  decide

/-- The variables after the marks lie in the frame. -/
private theorem marked_fit : programShape.Fits (cellSlots (markedCells C)) := by
  simp only [markedCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  decide

/-- The marks are set, and the number of the remaining items chooses the
path. -/
private theorem annexMarks {c : Nat} {annex : Option (List UInt8)}
    (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.marking vec src c) (programEntry + 914) u) (few : c ≤ 4000000)
    (flag : u.regs 14 = if annex.isSome then 1 else 0)
    (digest : ∀ a, annex = some a → argument u.mem (C.sp + 594#64) 32#64 = shaAnnex a)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (next : ∀ v, Marked H S base start vec src C mine k c annex v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regsT, keep, checked, present⟩ := marks linked fixed.room hold
    annex.isSome flag few
  refine .code path (next t ⟨⟨pcT, regsT⟩, checked, present, fun a some => ?_,
    (h.forget marked_sub).store (rs := []) (os := markSlots) fixed (by simpa using keep)
      (by simp) (by decide) marks_apart marked_fit⟩)
  exact (keep.argument (Clear.apart (r := (C.sp + 594#64, 32)) fun q mem => by
    simp only [markSlots, spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact SlotsApart.spots (sp := C.sp) (r := (593#64, 1)) (s := (594#64, 32)) (by decide)
    · exact SlotsApart.spots (sp := C.sp) (r := (592#64, 1)) (s := (594#64, 32))
        (by decide))).trans (digest a some)

/-- The witness as the rest of the function sees it, with `n + 2` items at the
start. The last item is an annex if it starts with 0x50. -/
theorem splitAnnex (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p)) (input : RowsInput H p.readable S base src rows)
    (size : rows.length = n + 2)
    (site : VerifySite (C.tap vec src (n + 2)) (programEntry + 870) u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (next : ∀ v row, rows[n + 1]? = some row → Marked H S base start vec src C mine k
      (if row.bytes.head? = some 0x50 then n + 1 else n + 2)
      (if row.bytes.head? = some 0x50 then some row.bytes else none) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have few := input.few
  have lt : n + 1 < rows.length := by omega
  have linked := world.linked.work fixed.ses h.work
  have item := input.now h.work lt
  have small := item.small
  have header : Apart (C.sp - BitVec.ofNat 64 67696, 67696 + 800)
      (src + word (24 * (n + 1)), 24) := by
    refine (input.away.mono fixed.frame.inside).mono_right (Part.at_ (s := (src,
      24 * rows.length)) _ 24 ?_)
    rw [X86.Counts.value (by omega)]
    dsimp only
    omega
  have far : Apart (C.sp - BitVec.ofNat 64 67696, 67696 + 800)
      (rows[n + 1].ptr, rows[n + 1].bytes.length) :=
    (input.rowAway _ (List.getElem_mem lt)).mono fixed.frame.inside
  have mark := headWord item.data (by omega)
  have next := fun v => next v _ (List.getElem?_eq_getElem lt)
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, memT, choice⟩ := lastItem (b := readLE m rows[n + 1].ptr 1) linked hold
    (by simpa using item.read.field 0 16 (by decide)) item.even
    (header.mono_right (Part.head (k := 16) (by decide))).reads item.first item.last small
    (by omega) fun some => ⟨by simpa using item.source.field 0 1 (by omega),
      by simpa using far.reads.field 0 1 (by omega), rfl⟩
  rw [← memT] at h
  refine .code path ?_
  simp only [← mark] at choice
  by_cases is : rows[n + 1].bytes.head? = some 0x50
  · simp only [is, ↓reduceIte] at choice next
    obtain ⟨pcT, regsT, r24⟩ := choice
    have long : 0 < rows[n + 1].bytes.length := (mark.mp is).1
    refine hashAnnex world cover input (List.getElem?_eq_getElem lt) long ⟨pcT, regsT⟩ r24 h
      fun v site r14 digest h1 => annexMarks (annex := some rows[n + 1].bytes) world site
        (by omega) r14 (fun a same => ?_) h1 next
    cases same
    exact digest
  · simp only [is, ↓reduceIte] at choice next
    obtain ⟨pcT, regsT, r14⟩ := choice
    exact annexMarks (annex := none) world ⟨pcT, regsT⟩ (by omega) r14 (by simp) h next

end BtcLean.Impl.ISA.RV64.CoreTaproot

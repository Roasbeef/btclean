import BtcLean.Impl.ISA.X86.CoreTaprootAnnexCode
import BtcLean.Impl.ISA.X86.CoreTaprootMarked
import BtcLean.Impl.ISA.X86.CoreTaprootStart
import BtcLean.Impl.ISA.X86.WitnessProgramDigest

/-!
  # The annex in x86-64 VerifyWitnessProgram

  Checked claims:
  * If the last of two or more items starts with 0x50, its hash goes into the
    execution data and the number of items goes down by one.
  * Otherwise the execution data has no annex.
  * One remaining item leads to the key path and more lead to the script path.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open ShaReply (argument)
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs vec src : Word} {C : ProgramCall}
  {mine os : List (Word × Nat)} {n k : Nat} {rows : List StackRow} {row : StackRow} {u : State}
  {post : State → Prop} {annex : Option (List UInt8)} {bytes : List UInt8}

/-- The slots that the hash functions may change. -/
private def annexSlots : List (Word × Nat) :=
  [(18446744073709547512#64, 4096), (176#64, 32), (416#64, 104)]

/-- The variables lie in the frame. -/
theorem mark_fit : programShape.Fits (cellSlots (markCells C n)) := by
  simp only [markCells, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

/-- The variables are above the stack of the calls. -/
theorem mark_clear : Clearance programShape (markCells C n) := by
  simp only [Clearance, markCells, ProgramCall.building, ProgramCall.cells, cellSlots,
    List.map_cons, List.map_nil]
  decide

/-- The slots of the hash functions avoid the variables. -/
private theorem annex_apart : ∀ o ∈ annexSlots, ∀ z ∈ cellSlots (markCells C n),
    SlotsApart o z := by
  simp only [annexSlots, markCells, ProgramCall.building, ProgramCall.cells, cellSlots,
    List.map_cons, List.map_nil]
  decide

/-- A call of a hash function during the hash of the annex. -/
private theorem annexService {s : CoreSha.Service} {back : Word} {heap : Memory}
    {g : Nat → Word}
    (world : ProgramSetting p H lib S base start fs C) (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start programShape C.sp C.rest mine k heap (markCells C n) [])
    (call : Calling C.sp fs g heap s.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = C.sp + 416#64)
    (frame : g 5 = C.sp + 720#64) (status : g 13 = C.err) (items : g 14 = src)
    (bare : (g 15).truncate 8 = 0#8) (witness : g 3 = vec) (last : g 12 = src + word (24 * n))
    (slot : readLE heap (C.sp + 24#64) 8 = C.sp + 416#64)
    (needs : s.needs p u) (out : ∀ r ∈ s.writes u, r ∈ spots C.sp annexSlots)
    (next : ∀ v, Site C fs vec src back v → v.regs 12 = src + word (24 * n) → s.effect u v →
      readLE v.mem (C.sp + 24#64) 8 = C.sp + 416#64 →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (markCells C n) [] →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have h1 := h.call fixed mark_clear call
  refine h1.sha (o := 416#64) cover fixed call df user obj (by decide) (by decide) needs
    fun v site keep effect => ?_
  have keep : Changes (spots C.sp annexSlots) u.mem v.mem :=
    keep.parts fun r mem => ⟨r, out r mem, .refl⟩
  obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := site
  rw [calleeSaved_all] at kept
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := kept
  refine next v ⟨⟨pcV, tlsV, dfV, topV, k5.trans frame⟩, k13.trans status, k14.trans items,
    (congrArg (·.truncate 8) k15).trans bare, k3.trans witness⟩
    (k12.trans last) effect ?_ (h1.store (rs := []) (os := annexSlots) fixed keep (by simp)
      (by decide) annex_apart mark_fit)
  have away (o : Word × Nat) (mem : o ∈ annexSlots) : SlotsApart o (24#64, 8) := by
    revert o
    decide
  refine (keep.read (Clear.apart (r := (C.sp + 24#64, 8)) fun q mem => ?_)).trans
    (((callChanges call).read (.single (SlotsApart.spots (sp := C.sp)
      (r := (18446744073709551608#64, 8)) (s := (24#64, 8)) (by decide)).reads)).trans slot)
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact (away o own).spots (s := (24#64, 8))

/-- The first range that a hash function may change. -/
private theorem lowest {pc back : Word} {g : Nat → Word} (call : Calling C.sp fs g m pc back u) :
    (u.regs 4 - 4096, 4096) = (C.sp + 18446744073709547512#64, 4096) := by
  rw [sha_below call]

/-- The hash context survives the call itself. -/
private theorem contextCall {pc back : Word} {g : Nat → Word}
    (call : Calling C.sp fs g m pc back u) (ctx : Core.Sha.Buffered m (C.sp + 416#64) bytes) :
    Core.Sha.Buffered u.mem (C.sp + 416#64) bytes :=
  ctx.changes (callChanges call) (.single (SlotsApart.spots (r := (18446744073709551608#64, 8))
    (s := (416#64, 104)) (by decide)).reads)

/-- The hash context is set up. -/
private theorem hashBegin (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p)) (at_ : Site C fs vec src (programEntry + 1926) u)
    (last : u.regs 12 = src + word (24 * n))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C (n + 1)) [])
    (next : ∀ v, Hashing p H S base start fs vec src C mine k n (programEntry + 1972) [] v →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have count := h.cells (32#64, 8, word (n + 1)) (by simp [startCells])
  obtain ⟨⟨pc, tls, df, top, frame⟩, status, items, bare, witness⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, call, obj, keep, cells⟩ := annexBegin (f := f) (fs := fsV) linked
    fixed.room top df frame count
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  let others := (528#64, 1, 0) :: (561#64, 1, 0) :: (602#64, 1, 0) :: (648#64, 1, 0) ::
    (140#64, 4, 0) :: C.building
  have h1 := (h.forget (news := others) (by
      simp only [others, startCells, execCells, ProgramCall.building, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false]
      tauto)).store (rs := [])
      (os := [(24#64, 8), (32#64, 8), (416#64, 104)]) fixed keep (by simp) (by decide) (by
        simp only [others, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
          List.map_nil]
        decide) (by
        simp only [others, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
          List.map_nil]
        decide)
  have cell (v) (mem : v ∈ others) := h1.cells v mem
  have all : Cells heap C.sp (markCells C n) := by
    intro v mem
    simp only [markCells, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | mem
    · exact cell _ (by simp [others])
    · exact cell _ (by simp [others])
    · exact cell _ (by simp [others])
    · exact cell _ (by simp [others])
    · exact cells.2
    · exact cell _ (by simp only [others, List.mem_cons]; tauto)
  have h2 : FrameState H S base start programShape C.sp C.rest mine k heap (markCells C n) [] :=
    { h1 with cells := all }
  refine .code path (annexService (s := .construct) world cover h2 call (path.direction.trans df)
    (by decide) obj frame status items bare witness last cells.1 trivial (fun r mem => ?_)
    fun v at_ last effect slot h => next v ⟨at_, last, obj ▸ effect, slot, h⟩)
  simp only [CoreSha.Service.writes, lowest call, obj, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl | rfl <;> simp [annexSlots, spots]

/-- The hash takes in the length of the annex. -/
private theorem hashLength (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p)) (input : RowsInput H p.readable S base src rows)
    (at_ : rows[n]? = some row)
    (h : Hashing p H S base start fs vec src C mine k n (programEntry + 1972) [] u)
    (next : ∀ v, Hashing p H S base start fs vec src C mine k n (programEntry + 1993)
      (CompactSize.encode (UInt64.ofNat row.bytes.length)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, items, bare, witness⟩, last, ctx, slot, h⟩ := h
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have item := input.now h.work lt
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, call, obj, r6⟩ := annexCount (f := f) (fs := fsV) linked fixed.room top frame
    slot last (item.read.head 16 (by decide)) item.first item.last
  refine .code path (annexService (s := .count) world cover h call (path.direction.trans df)
    (by decide) obj frame status items bare witness last slot trivial (fun r mem => ?_)
    fun v at_ last effect slot h => next v ⟨at_, last, ?_, slot, h⟩)
  · simp only [CoreSha.Service.writes, lowest call, obj, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl <;> simp [annexSlots, spots]
  · have := effect [] (obj ▸ contextCall call ctx) (by
      have := CompactSize.encode_length_le (UInt64.ofBitVec (t.regs 6))
      simp only [List.length_nil]
      omega)
    rw [obj, r6] at this
    exact this

/-- The hash takes in the annex. -/
private theorem hashBytes (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p)) (input : RowsInput H p.readable S base src rows)
    (at_ : rows[n]? = some row) (some : 0 < row.bytes.length)
    (h : Hashing p H S base start fs vec src C mine k n (programEntry + 1993) bytes u)
    (few : bytes.length ≤ 9)
    (next : ∀ v, Hashing p H S base start fs vec src C mine k n (programEntry + 2025)
      (bytes ++ row.bytes) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, items, bare, witness⟩, last, ctx, slot, h⟩ := h
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have item := input.now h.work lt
  have small := item.small
  have value : (word rows[n].bytes.length).toNat = rows[n].bytes.length :=
    Counts.value (by omega)
  have far := input.rowAway _ (List.getElem_mem lt)
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, call, obj, r6, r2⟩ := annexWrite (f := f) (fs := fsV) linked fixed.room top
    frame slot last (item.read.head 16 (by decide)) item.first item.last some (by omega)
  have away {o : Word × Nat} (fit : programShape.Fits [o]) :
      Apart (C.sp + o.1, o.2) (rows[n].ptr, rows[n].bytes.length) :=
    far.mono (fixed.stacked fit _ (by simp [spots]))
  refine .code path (annexService (s := .write) world cover h call (path.direction.trans df)
    (by decide) obj frame status items bare witness last slot ⟨?_, ?_, ?_⟩ (fun r mem => ?_)
    fun v at_ last effect slot h => next v ⟨at_, last, ?_, slot, h⟩)
  · rw [r6, r2, value]
    exact item.source
  · rw [obj, r6, r2, value]
    exact (away (o := (416#64, 104)) (by decide)).reads
  · rw [r6, r2, value, CoreSha.Below, sha_below call]
    exact (away (o := shaSlots) (by decide)).reads
  · simp only [CoreSha.Service.writes, lowest call, obj, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl <;> simp [annexSlots, spots]
  · have same : argument t.mem rows[n].ptr (word rows[n].bytes.length) = rows[n].bytes :=
      ((callChanges call).argument (.single (by
        rw [value]
        exact (away (o := (18446744073709551608#64, 8)) (by decide)).reads))).trans item.data
    have := effect.1 bytes (obj ▸ contextCall call ctx) (by
      rw [r6, r2, same]
      omega)
    rwa [obj, r6, r2, same] at this

/-- The digest goes into the execution data. -/
private theorem hashEnd (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p))
    (h : Hashing p H S base start fs vec src C mine k n (programEntry + 2025) bytes u)
    (next : ∀ v, Site C fs vec src (programEntry + 1379) v → v.regs 0 = 1 →
      argument v.mem (C.sp + 570#64) 32 = Sha256.sha256 bytes →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (markCells C n) [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, items, bare, witness⟩, last, ctx, slot, h⟩ := h
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, call, obj, r6, keep⟩ := annexFinish (f := f) (fs := fsV) linked
    fixed.room top df frame slot
  have clear {o : Word × Nat} (gap : SlotsApart (176#64, 32) o) :
      Clear (spots C.sp [(176#64, 32)]) (C.sp + o.1) o.2 :=
    .single (SlotsApart.spots (sp := C.sp) gap).reads
  have h1 := h.store (rs := []) (os := [(176#64, 32)]) fixed keep (by simp) (by decide)
    (fun o mem => annex_apart o (by simp [annexSlots] at mem ⊢; simp [mem])) mark_fit
  have ctx1 := ctx.changes keep (clear (o := (416#64, 104)) (by decide))
  have slot1 := (keep.read (clear (o := (24#64, 8)) (by decide))).trans slot
  refine .code path (annexService (s := .finalize) world cover h1 call (path.direction.trans df)
    (by decide) obj frame status items bare witness last slot1 ⟨?_, ?_, ?_⟩ (fun r mem => ?_)
    fun v at_ last effect slot h => ?_)
  · rw [r6]
    exact fixed.room.store _ _ (by decide)
  · rw [obj, r6]
    exact (SlotsApart.spots (r := (416#64, 104)) (s := (176#64, 32)) (by decide)).reads
  · rw [r6, CoreSha.Below, sha_below call]
    exact (SlotsApart.spots (r := shaSlots) (s := (176#64, 32)) (by decide)).reads
  · simp only [CoreSha.Service.writes, lowest call, obj, r6, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [annexSlots, spots]
  have digest := effect bytes (obj ▸ contextCall call ctx1)
  rw [r6] at digest
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨⟨pc, tls, dfV, top, frame⟩, status, items, bare, witness⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, pcW, tlsW, r0, regs, keepW, copied⟩ := annexKeep (f := f) (fs := fsV) linked
    fixed.room frame
  exact .code path (next w ⟨⟨pcW, tlsW, path.direction.trans dfV,
    (regs 4 (by decide) (by decide)).trans top, (regs 5 (by decide) (by decide)).trans frame⟩,
    (regs 13 (by decide) (by decide)).trans status, (regs 14 (by decide) (by decide)).trans items,
    (congrArg (·.truncate 8) (regs 15 (by decide) (by decide))).trans bare,
    (regs 3 (by decide) (by decide)).trans witness⟩
    r0 (copied.trans digest) (h.store (rs := []) (os := [(570#64, 32)]) fixed keepW (by simp)
    (by decide) (by
      simp only [markCells, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
        List.map_nil]
      decide) mark_fit))

/-- The marks are set, and the number of the remaining items chooses the
path. -/
private theorem annexMarks (world : ProgramSetting p H lib S base start fs C)
    (at_ : Site C fs vec src (programEntry + 1379) u) (few : n < 2 ^ 32)
    (flag : u.regs 0 = if annex.isSome then 1 else 0)
    (digest : ∀ a, annex = some a → argument u.mem (C.sp + 570#64) 32#64 = shaAnnex a)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (markCells C n) [])
    (next : ∀ v, Marked p H S base start fs vec src C mine k n annex v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have count := h.cells (32#64, 8, word n) (by simp [markCells])
  obtain ⟨⟨pc, tls, df, top, frame⟩, status, items, bare, witness⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, regsT, memT⟩ := marks (f := f) (fs := fsV) linked fixed.room frame
    few count
  have keep : Changes (spots C.sp [(568#64, 2)]) m t.mem := by
    rw [memT]
    exact StackReads.spot (StackReads.spot .refl _ (by decide)) _ (by decide)
  refine .code path (next t ⟨⟨⟨pcT, tlsT, path.direction.trans df, regsT ▸ top, regsT ▸ frame⟩,
    regsT ▸ status, regsT ▸ items, regsT ▸ bare, regsT ▸ witness⟩, ?_, ?_, fun a some => ?_,
    h.store (rs := []) (os := [(568#64, 2)]) fixed keep (by simp) (by decide) (by
      simp only [markCells, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
        List.map_nil]
      decide) mark_fit⟩)
  · rw [memT]
    exact StackReads.one ..
  · rw [memT, flag]
    refine ((storeLE_changes (n := 1)).read (.single ?_)).trans ((StackReads.one ..).trans ?_)
    · exact Btcd.RiscV.DisjointRead.atOffsets C.sp (by decide)
    · split <;> decide
  · exact (keep.argument (.single (SlotsApart.spots (sp := C.sp) (r := (568#64, 2))
      (s := (570#64, 32)) (by decide)).reads)).trans (digest a some)

/-- The witness as the rest of the function sees it, with `n + 2` items at the
start. The last item is an annex if it starts with 0x50. -/
theorem splitAnnex (world : ProgramSetting p H lib S base start fs C)
    (cover : lib.Covers (CoreSha.library p)) (input : RowsInput H p.readable S base src rows)
    (size : rows.length = n + 2)
    (site : ProgramSite C fs (programEntry + 1328) u) (kind : Kind C vec src rows.length u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem
      (startCells C rows.length) [])
    (next : ∀ v row, rows[n + 1]? = some row → Marked p H S base start fs vec src C mine k
      (if row.bytes.head? = some 0x50 then n + 1 else n + 2)
      (if row.bytes.head? = some 0x50 then some row.bytes else none) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have few := input.few
  have lt : n + 1 < rows.length := by omega
  have linked := world.linked.work fixed.ses h.work
  have count := h.cells (32#64, 8, word rows.length) (by simp [startCells])
  have item := input.now h.work lt
  have small := item.small
  have total := kind.bytes
  rw [size] at count total h
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  have status := kind.status
  have items := kind.items
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, r0, r12, regs, memT⟩ := lastItem (f := f) (fs := fsV) linked
    fixed.room frame (by omega) count total items rfl (item.read.head 16 (by decide)) item.first
      item.last (by omega) item.source
  have dfT := path.direction.trans df
  have at_ {pc : Word} (here : t.pc = pc) : Site C fsV vec src pc t :=
    ⟨⟨here, tlsT, dfT, (regs 4 (by decide) (by decide) (by decide)).trans top,
      (regs 5 (by decide) (by decide) (by decide)).trans frame⟩,
      (regs 13 (by decide) (by decide) (by decide)).trans status,
      (regs 14 (by decide) (by decide) (by decide)).trans items,
      (congrArg (·.truncate 8) (regs 15 (by decide) (by decide) (by decide))).trans kind.bare,
      (regs 3 (by decide) (by decide) (by decide)).trans kind.witness⟩
  have next := fun v => next v _ (List.getElem?_eq_getElem lt)
  have mark := headByte item.data (by omega)
  refine .code path ?_
  simp only [← mark] at pcT
  rw [← memT] at h
  by_cases is : rows[n + 1].bytes.head? = some 0x50
  · simp only [is, ↓reduceIte] at pcT next
    have long : 0 < rows[n + 1].bytes.length := (mark.mp is).1
    have row := List.getElem?_eq_getElem lt
    refine hashBegin world cover (at_ pcT) r12 h fun v h => hashLength world cover input row h
      fun v h => hashBytes world cover input row long h (CompactSize.encode_length_le _)
        fun v h => hashEnd world cover h fun v at_ flag digest h => ?_
    refine annexMarks (annex := some rows[n + 1].bytes) world at_ (by omega) flag
      (fun a same => ?_) h next
    cases same
    exact digest
  · simp only [is, ↓reduceIte] at pcT next
    refine annexMarks (annex := none) world (at_ pcT) (by omega) r0 (by simp)
      (h.forget fun v mem => ?_) next
    simp only [markCells, startCells, execCells, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem ⊢
    tauto

end BtcLean.Impl.ISA.X86.CoreTaproot

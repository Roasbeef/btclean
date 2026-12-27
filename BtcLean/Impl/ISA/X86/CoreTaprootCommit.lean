import BtcLean.Impl.ISA.Core.ControlBytes
import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.CoreTapCheckMain
import BtcLean.Impl.ISA.X86.CoreTapLeafMain
import BtcLean.Impl.ISA.X86.CoreTapRootMain
import BtcLean.Impl.ISA.X86.CoreTaprootCommitCode
import BtcLean.Impl.ISA.X86.CoreTaprootCommitting
import BtcLean.Impl.ISA.X86.CoreTaprootStage
import BtcLean.Impl.ISA.X86.XOnlyCtor

/-!
  # The commitment check inside x86-64 VerifyWitnessProgram

  Checked claims:
  * The leaf hash goes into the execution data.
  * The five calls decide whether the output key commits to the script and the
    control block, as the reference does.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig (Held)
open BtcLean.Script (CheckContext)
open BtcLean.Script.Taproot
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.ControlBytes (path)
open Core.SecpParse (Faithful)
open Hasher (user)
open ShaReply (argument)
open StackBlock (Foreign spots)
open Witness

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m : Memory} {fs vec src row pc back : Word} {C : ProgramCall}
  {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k n depth : Nat} {rows : List StackRow} {script control : StackRow}
  {u v : State} {post : State → Prop} {ctx : CheckContext} {input : TxIn} {out : TxOut}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {root : List UInt8}

/-- A slot of the frame is a readable range outside the block of a callee. -/
private theorem slotForeign {A : FrameShape} {sp : Word} {rest : List (Word × Nat)}
    (fixed : FrameFixed p H lib S base fs A sp rest) {z : Word × Nat} {d o : Word} {n : Nat}
    (fit : A.Fits [(o, n)]) (gap : SlotsApart (d + z.1, z.2) (o, n)) :
    Foreign (user p) z (sp + d) (sp + o) n := by
  refine ⟨fixed.room.load _ _ (fit _ (List.mem_singleton_self _)), ?_⟩
  have := (SlotsApart.spots (sp := sp) gap).reads
  rwa [← BitVec.add_assoc] at this

/-- The block of a callee lies on the shared stack. -/
theorem blockPart (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    {z : Word × Nat} {d : Word} (fit : programShape.Fits [(d + z.1, z.2)]) :
    Part (C.sp + d + z.1, z.2) S := by
  rw [BitVec.add_assoc]
  exact fixed.stacked fit _ (by simp [spots])

/-- The stack pointer of a callee. -/
private theorem calleeTop {t : State} {g : Nat → Word} {d e : Word}
    (call : Calling C.sp fs g m pc back t) (same : d + e = 18446744073709551608#64) :
    t.regs 4 = C.sp + d + e := by
  rw [call.top, linkSlot_eq, BitVec.add_assoc, same]

/-- The header of an item lies outside the stack of the function. -/
theorem rowFar (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (input : RowsInput H p.readable S base src rows) (lt : n < rows.length) :
    Far C.sp (src + word (24 * n)) 16 := by
  have few := input.few
  have value : (word (24 * n)).toNat = 24 * n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ((input.away.mono fixed.frame.inside).mono_right (Part.at_ (s := (src, 24 * rows.length))
    (word (24 * n)) 16 ?_)).reads
  rw [value]
  dsimp only
  omega

/-- The leaf hash of the script. -/
private theorem leafStep (sha : lib.Covers (CoreSha.library p))
    (world : ProgramSetting p H lib S base start fs C) (tools : Committing p H S base)
    (input : RowsInput H p.readable S base src rows) (scriptAt : rows[n]? = some script)
    (controlAt : rows[n + 1]? = some control)
    (before : FrameState H S base start programShape C.sp C.rest mine k first (checkCells C) [])
    (h : Stage C fs vec src (src + word (24 * (n + 1))) (programEntry + 1613) first u)
    (total : u.regs 2 = word (24 * (n + 1))) (here : u.regs 1 = control.ptr)
    (long : 0 < control.bytes.length)
    (slot : readLE u.mem (C.sp + 56#64) 8 = C.program)
    (next : ∀ v, Stage C fs vec src (src + word (24 * (n + 1))) (programEntry + 1666) first v →
      readLE v.mem (C.sp + 56#64) 8 = C.program →
      argument v.mem (C.sp + 64#64) 32#64 = tapLeafHash
        (UInt8.ofBitVec ((readLE u.mem control.ptr 1).truncate 8 &&& 0xfe#8)) script.bytes →
      readLE v.mem (C.sp + 16#64) 8 = src + word (24 * n) →
      readLE v.mem (C.sp + 24#64) 8 = readLE u.mem (C.sp + 24#64) 8 →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp scriptAt
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.mp controlAt
  have item := input.now frame0.work lt
  have other := input.now frame0.work lt'
  have small := item.small
  have h0 := h
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, items, bare⟩, last, keep⟩ := h
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, call, a7, a6, a2, a1, delta, saved⟩ := leafCall (f := f) (fs := fsV)
    linked fixed.room top frame items rfl total here (other.source.head 1 (by omega))
    (item.read.head 16 (by decide)) (rowFar fixed input lt) item.first item.last
  have far : Changes (spots C.sp [(8#64, 16), (18446744073709551608#64, 8)]) m t.mem :=
    (StackBlock.spots_mono delta (by simp)).trans (StackBlock.spots_mono (callChanges call)
      (by simp))
  have now := keep.trans (StackBlock.spots_cover far (by decide))
  have work := (commitFrame world before now).work
  have part := blockPart (z := CoreTapLeaf.routine.zone) (d := 18446744073709551440#64) fixed
    (by decide)
  have go := moves work part
  have topT := calleeTop call (d := 18446744073709551440#64) (e := 168#64) (by decide)
  have request : CoreTap.Request CoreTapLeaf.routine "TapLeaf" CoreTapLeaf.tagged p
      (C.sp + 18446744073709551440#64) t (C.sp + 64#64) := by
    exact {
      pc := call.pc
      top := topT
      direction := path.direction.trans df
      texts := tools.later fixed.ses.write work (by simp)
      room := fixed.room.nested _ (by decide) (by decide) (by decide)
      link := lt_of_eq_of_lt (congrArg BitVec.toNat (topT ▸ call.link)) (by decide)
      destArg := a7
      tagArea := go.range _ _ tools.leafArea
      tag := tools.leaf.moved (go.argument tools.leafArea)
      guard := by
        rw [call.tls]
        exact ⟨fixed.ses.tls, (fixed.ses.away.mono part).reads⟩
      write := fixed.room.store _ _ (by decide)
      dest := slotForeign fixed (by decide) (by decide)
      apart := by
        rw [call.tls, BitVec.add_assoc]
        exact ⟨(fixed.ses.away.mono (fixed.stacked (os := [(64#64, 32)]) (by decide) _
          (by simp [spots]))).reads, DisjointRead.atOffsets C.sp (by decide)⟩ }
  have size : (word rows[n].bytes.length).toNat = rows[n].bytes.length :=
    Counts.value (by omega)
  have body := input.rowAway _ (List.getElem_mem lt)
  have area : Hasher.Foreign CoreTapLeaf.routine p (C.sp + 18446744073709551440#64) rows[n].ptr
      (word rows[n].bytes.length).toNat := by
    rw [size]
    exact ⟨item.source, (body.mono part).reads⟩
  have apart : DisjointRead (C.sp + 64#64) 32 rows[n].ptr (word rows[n].bytes.length).toNat := by
    rw [size]
    exact (body.mono (fixed.stacked (os := [(64#64, 32)]) (by decide) _ (by simp [spots]))).reads
  refine .code path (((CoreTapLeaf.computeTapleafHash request a2 a1 area apart).widen sha).bind
    fun v reply => ?_)
  obtain ⟨site, -, stored, mem⟩ := reply
  rw [show C.sp + 18446744073709551440#64 + Eval.WitnessHash.below.1 =
    C.sp + 18446744073709547336#64 by rw [BitVec.add_assoc]; rfl] at mem
  have after : Changes (spots C.sp [(64#64, 32), (18446744073709547336#64, 4272)]) t.mem v.mem :=
    mem
  have same : argument t.mem rows[n].ptr (word rows[n].bytes.length) = rows[n].bytes :=
    (input.now work lt).data
  refine next v (h0.after (callBack call site) (slotsAppend far after) (by decide)) ?_ ?_ ?_ ?_
  · exact ((slotWord after (by decide)).trans (slotWord far (by decide))).trans slot
  · rw [stored, a6, same]
  · exact (slotWord after (by decide)).trans ((slotWord (callChanges call) (by decide)).trans
      saved)
  · exact (slotWord after (by decide)).trans (slotWord far (by decide))

/-- The code of libsecp256k1 with its context, and the stack guard, for a
callee with the block `z`. -/
private theorem secpLater {z : Word × Nat} {sp : Word}
    (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (spend : Spending p H lib S base P ctx input out) (work : HeapWork H S base m mine k)
    (part : Part (sp + z.1, z.2) S) : XOnly.Globals p z sp fs m := by
  have go := moves work part
  refine ⟨⟨fun k => codeLater fixed.ses.write work (spend.secp.code k),
    (go.read spend.slot).trans spend.secp.slot, spend.secp.slotRead, ?_,
    spend.secp.contextRead⟩, (go.range _ _ spend.slot).2, (go.range _ _ spend.context).2,
    fixed.ses.tls, (fixed.ses.away.mono part).reads⟩
  exact fun i lt => (go.at_ spend.context lt).trans (spend.secp.context i lt)

/-- A slot of the frame is writable. -/
private theorem slotStore {A : FrameShape} {sp : Word} {rest : List (Word × Nat)}
    (fixed : FrameFixed p H lib S base fs A sp rest) {o : Word} {n : Nat}
    (fit : A.Fits [(o, n)]) : UserSpan p.writable (sp + o) n :=
  fixed.room.store _ _ (fit _ (List.mem_singleton_self _))

/-- The constructor of a key copies 32 bytes into a slot of the frame. -/
private theorem ctorStep {t : State} {g : Nat → Word} {from_ o : Word}
    (cover : lib.Covers (XOnly.library p encode))
    (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (spend : Spending p H lib S base P ctx input out)
    (work : HeapWork H S base t.mem mine k) (call : Calling C.sp fs g m XOnly.ctorBase back t)
    (df : t.directionFlag = false) (user_ : back.toNat < 2 ^ 47) (a7 : t.regs 7 = C.sp + o)
    (a6 : t.regs 6 = from_) (a2 : t.regs 2 = 32) (read : UserSpan p.readable from_ 32)
    (away : Apart (programShape.range C.sp) (from_, 32)) (fit : programShape.Fits [(o, 32)])
    (gap : SlotsApart (18446744073709502424#64, 49192) (o, 32))
    (next : ∀ v, CallSite C.sp fs g back v →
      Changes (spots C.sp [(18446744073709502424#64, 49184), (o, 32)]) t.mem v.mem →
      argument v.mem (C.sp + o) 32#64 = argument t.mem from_ 32#64 → Served p lib post v) :
    Served p lib post t := by
  have topT := calleeTop call (d := 18446744073709551584#64) (e := 24#64) (by decide)
  have part := blockPart (z := XOnly.ctorZone) (d := 18446744073709551584#64) fixed (by decide)
  have mineSlot : ∀ q ∈ spots C.sp [(o, 32)], Part q S := fixed.stacked fit
  have own := mineSlot (C.sp + o, 32) (by simp [spots])
  have write : UserSpan p.writable (C.sp + o) 32 := slotStore fixed fit
  have request : XOnly.CtorRequest p (C.sp + 18446744073709551584#64) t (C.sp + o) from_ := {
    pc := call.pc
    top := topT
    direction := df
    text := codeLater fixed.ses.write work spend.texts.ctor
    room := fixed.room.nested _ (by decide) (by decide) (by decide)
    globals := call.tls ▸ secpLater fixed spend work part
    link := lt_of_eq_of_lt (congrArg BitVec.toNat (topT ▸ call.link)) user_
    objArg := a7
    srcArg := a6
    lenArg := a2
    write
    area := (slotForeign fixed fit gap).2
    source := by
      refine ⟨read, ?_⟩
      have := (away.mono (programShape.slots (os := [(18446744073709502424#64, 49192)])
        (by decide) (C.sp + 18446744073709502424#64, 49192) (by simp [spots]))).reads
      unfold StackBlock.Away
      rw [BitVec.add_assoc]
      exact this
    apart := (away.mono (programShape.slots fit _ (by simp [spots]))).reads
    guard := call.tls ▸ (fixed.ses.away.mono own).reads
    avoid := ⟨Clear.single ((Caller.apart spend.slot).mono own).reads,
      Clear.single ((Caller.apart spend.context).mono own).reads⟩ }
  refine (XOnly.construct cover request).bind fun v ⟨site, copied, mem⟩ => ?_
  rw [show C.sp + 18446744073709551584#64 + XOnly.low.1 = C.sp + 18446744073709502424#64 by
    rw [BitVec.add_assoc]; rfl] at mem
  exact next v (callBack call site) mem copied

/-- Part of an item is a range of the outermost caller. -/
theorem rowCaller (input : RowsInput H p.readable S base src rows) {row : StackRow}
    (mem : row ∈ rows) {o : Word} {l : Nat} (fit : o.toNat + l ≤ row.bytes.length) :
    Caller p H S base (row.ptr + o) l := by
  have part : Part (row.ptr + o, l) (row.ptr, row.bytes.length) :=
    Part.at_ (s := (row.ptr, row.bytes.length)) o l fit
  have gap := ((input.rowAway row mem).mono_right part).reads
  rw [show S.1 = S.1 + 0#64 from (BitVec.add_zero _).symm] at gap
  have span := (input.rowRead row mem).at_ o l fit
  exact ⟨⟨span.1, fun i lt => ⟨span.2 i lt,
    (input.rowOwned row mem).hit (part _ (hits_offset lt))⟩⟩, gap⟩

/-- The first byte of an item. -/
theorem firstByte (input : RowsInput H p.readable S base src rows)
    (work : HeapWork H S base m mine k) {z : Word × Nat} {sp : Word} (part : Part (sp + z.1, z.2) S)
    {row : StackRow} (mem : row ∈ rows) (long : 0 < row.bytes.length) :
    (readLE m row.ptr 1).truncate 8 = base row.ptr := by
  have own := rowCaller (o := 0#64) (l := 1) input mem (by
    change 0 + _ ≤ _
    omega)
  rw [BitVec.add_zero] at own
  rw [← (moves work part).byte _ own]
  simp [readLE]

/-- The constructor copies the internal key from the control block. -/
private theorem innerStep (cover : lib.Covers (XOnly.library p encode))
    (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (size : C.hash.length = 32)
    (items : RowsInput H p.readable S base src rows) (lt : n < rows.length)
    (before : FrameState H S base start programShape C.sp C.rest mine k first (checkCells C) [])
    (h : Stage C fs vec src (src + word (24 * n)) (programEntry + 1666) first u)
    (long : 32 < rows[n].bytes.length) (slot : readLE u.mem (C.sp + 56#64) 8 = C.program)
    (next : ∀ v, Stage C fs vec src (src + word (24 * n)) (programEntry + 1773) first v →
      readLE v.mem (C.sp + 56#64) 8 = C.program → readLE v.mem (C.sp + 8#64) 8 = C.sp + 208#64 →
      argument v.mem (C.sp + 529#64) 32#64 = argument u.mem (C.sp + 64#64) 32#64 →
      argument v.mem (C.sp + 208#64) 32#64 = argument base (rows[n].ptr + 1#64) 32#64 →
      readLE v.mem (C.sp + 16#64) 8 = readLE u.mem (C.sp + 16#64) 8 →
      readLE v.mem (C.sp + 24#64) 8 = readLE u.mem (C.sp + 24#64) 8 →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  have item := items.now frame0.work lt
  have small := item.small
  obtain ⟨_, trail, -⟩ := frame0.trail
  have key := world.program.now trail
  have h0 := h
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, at_, bare⟩, last, keep⟩ := h
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, call, a7, a6, a2, delta, saved, copied⟩ := innerCall (f := f)
    (fs := fsV) linked fixed.room top frame last (item.read.head 16 (by decide))
    (rowFar fixed items lt) item.first item.last long (by omega) slot key.read
    (key.clear _ List.mem_cons_self).reads key.first (size ▸ key.last)
  have far : Changes (spots C.sp [(8#64, 8), (529#64, 32), (18446744073709551608#64, 8)]) m
      t.mem :=
    (StackBlock.spots_mono delta (by simp)).trans (StackBlock.spots_mono (callChanges call)
      (by simp))
  have now := keep.trans (StackBlock.spots_cover far (by decide))
  have work := (commitFrame world before now).work
  have own : Caller p H S base (rows[n].ptr + 1#64) 32 :=
    rowCaller items (List.getElem_mem lt) (by change 1 + 32 ≤ _; omega)
  have mineAll := fixed.frame.inside
  have go := moves work (blockPart (z := XOnly.ctorZone) (d := 18446744073709551584#64) fixed
    (by decide))
  refine .code path (ctorStep cover fixed spend work call (path.direction.trans df) (by decide)
    a7 a6 a2 (go.range _ _ own).1 ((Caller.apart own).mono mineAll) (by decide) (by decide)
    fun v site mem stored => ?_)
  have low := StackBlock.spots_mono (qs := [(8#64, 8), (529#64, 32), (18446744073709551608#64, 8)])
    (callChanges call) (by simp)
  refine next v (h0.after site (slotsAppend far mem) (by decide)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((slotWord mem (by decide)).trans (slotWord far (by decide))).trans slot
  · exact ((slotWord mem (by decide)).trans (slotWord (callChanges call) (by decide))).trans saved
  · exact ((slotString mem (by decide)).trans (slotString (callChanges call) (by decide))).trans
      copied
  · exact stored.trans (go.argument own)
  · exact (slotWord mem (by decide)).trans (slotWord far (by decide))
  · exact (slotWord mem (by decide)).trans (slotWord far (by decide))

/-- The constructor copies the output key from the program. -/
private theorem outerStep (cover : lib.Covers (XOnly.library p encode))
    (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (size : C.hash.length = 32)
    (before : FrameState H S base start programShape C.sp C.rest mine k first (checkCells C) [])
    (h : Stage C fs vec src row (programEntry + 1773) first u)
    (slot : readLE u.mem (C.sp + 56#64) 8 = C.program)
    (next : ∀ v, Stage C fs vec src row (programEntry + 1812) first v →
      readLE v.mem (C.sp + 56#64) 8 = C.sp + 240#64 →
      argument v.mem (C.sp + 240#64) 32#64 = C.hash →
      Changes (spots C.sp [(56#64, 8), (18446744073709551608#64, 8),
        (18446744073709502424#64, 49184), (240#64, 32)]) u.mem v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  obtain ⟨_, trail, -⟩ := frame0.trail
  have key := world.program.now trail
  have h0 := h
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, at_, bare⟩, last, keep⟩ := h
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, call, a7, a6, a2, delta, saved⟩ := outerCall (f := f)
    (fs := fsV) linked fixed.room top frame slot key.read key.first (size ▸ key.last)
  have far : Changes (spots C.sp [(56#64, 8), (18446744073709551608#64, 8)]) m t.mem :=
    (StackBlock.spots_mono delta (by simp)).trans (StackBlock.spots_mono (callChanges call)
      (by simp))
  have now := keep.trans (StackBlock.spots_cover far (by decide))
  have frame1 := commitFrame world before now
  obtain ⟨_, trail1, -⟩ := frame1.trail
  have key1 := world.program.now trail1
  refine .code path (ctorStep cover fixed spend frame1.work call (path.direction.trans df)
    (by decide) a7 a6 a2 (size ▸ key.readData) (size ▸ key.clearData _ List.mem_cons_self)
    (by decide) (by decide) fun v site mem stored => ?_)
  refine next v (h0.after site (slotsAppend far mem) (by decide)) ?_ ?_ (slotsAppend far mem)
  · exact ((slotWord mem (by decide)).trans (slotWord (callChanges call) (by decide))).trans saved
  · have data := key1.data
    rw [size] at data
    exact stored.trans data

/-- The merkle root of the path in the control block. -/
private theorem rootStep (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (compareLibrary p)) (world : ProgramSetting p H lib S base start fs C)
    (tools : Committing p H S base) (items : RowsInput H p.readable S base src rows)
    (lt : n < rows.length)
    (before : FrameState H S base start programShape C.sp C.rest mine k first (checkCells C) [])
    (h : Stage C fs vec src (src + word (24 * n)) (programEntry + 1812) first u)
    (length : rows[n].bytes.length = 33 + 32 * depth) (small : depth ≤ 128)
    (next : ∀ v, Stage C fs vec src (src + word (24 * n)) (programEntry + 1856) first v →
      readLE v.mem C.sp 8 = C.sp + 272#64 →
      argument v.mem (C.sp + 272#64) 32#64 = merkleRootOfPath
        (argument u.mem (C.sp + 529#64) 32#64) (path base rows[n].ptr depth) →
      Changes (spots C.sp [(0#64, 8), (18446744073709551608#64, 8), (272#64, 32),
        (18446744073709547240#64, 4368)]) u.mem v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  have item := items.now frame0.work lt
  have h0 := h
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, at_, bare⟩, last, keep⟩ := h
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, call, a7, a6, a2, a1, delta, saved⟩ := rootCall (f := f)
    (fs := fsV) linked fixed.room top frame last (item.read.head 16 (by decide)) item.first
    item.last
  have far : Changes (spots C.sp [(0#64, 8), (18446744073709551608#64, 8)]) m t.mem :=
    (StackBlock.spots_mono delta (by simp)).trans (StackBlock.spots_mono (callChanges call)
      (by simp))
  have now := keep.trans (StackBlock.spots_cover far (by decide))
  have work := (commitFrame world before now).work
  have part := blockPart (z := CoreTapRoot.block) (d := 18446744073709551520#64) fixed (by decide)
  have go := moves work part
  have topT := calleeTop call (d := 18446744073709551520#64) (e := 88#64) (by decide)
  have mem := List.getElem_mem lt
  have whole : Caller p H S base rows[n].ptr (33 + 32 * depth) := by
    have := rowCaller (o := 0#64) (l := 33 + 32 * depth) items mem (by
      change 0 + _ ≤ _
      omega)
    rwa [BitVec.add_zero] at this
  have slotPart := fixed.stacked (os := [(272#64, 32)]) (by decide) (C.sp + 272#64, 32)
    (by simp [spots])
  have request : CoreTapRoot.Request p (C.sp + 18446744073709551520#64) t (C.sp + 272#64)
      rows[n].ptr (C.sp + 529#64) depth := {
    pc := call.pc
    top := topT
    direction := path.direction.trans df
    texts := tools.later fixed.ses.write work (by simp)
    room := fixed.room.nested _ (by decide) (by decide) (by decide)
    link := lt_of_eq_of_lt (congrArg BitVec.toNat (topT ▸ call.link)) (by decide)
    destArg := a7
    controlArg := a6
    lenArg := length ▸ a2
    small
    leafArg := a1
    controlArea := go.range _ _ whole
    leafArea := slotForeign fixed (by decide) (by decide)
    tagArea := go.range _ _ tools.branchArea
    tag := tools.branch.moved (go.argument tools.branchArea)
    guard := by
      rw [call.tls]
      exact ⟨fixed.ses.tls, (fixed.ses.away.mono part).reads⟩
    write := slotStore fixed (by decide)
    dest := slotForeign fixed (by decide) (by decide)
    apart := by
      rw [call.tls, BitVec.add_assoc]
      exact ⟨((Caller.apart whole).mono slotPart).reads, DisjointRead.atOffsets C.sp (by decide),
        (fixed.ses.away.mono slotPart).reads, ((Caller.apart tools.branchArea).mono slotPart).reads,
        DisjointRead.atOffsets C.sp (by decide)⟩ }
  refine .code path ((CoreTapRoot.computeTaprootMerkleRoot sha order request).bind
    fun v reply => ?_)
  obtain ⟨site, -, stored, mem'⟩ := reply
  rw [show C.sp + 18446744073709551520#64 + CoreTapRoot.block.1 =
    C.sp + 18446744073709547240#64 by rw [BitVec.add_assoc]; rfl] at mem'
  have after : Changes (spots C.sp [(272#64, 32), (18446744073709547240#64, 4368)]) t.mem v.mem :=
    mem'
  have levels : Core.ControlBytes.path t.mem rows[n].ptr depth =
      Core.ControlBytes.path base rows[n].ptr depth := by
    refine List.map_congr_left fun j own => ?_
    have := List.mem_range.mp own
    refine go.argument (rowCaller items mem ?_)
    rw [Counts.value (by omega)]
    change _ + 32 ≤ _
    omega
  refine next v (h0.after (callBack call site) (slotsAppend far after) (by decide)) ?_ ?_
    (slotsAppend far after)
  · have one := slotWord (o := 0#64) (n := 8) after (by decide)
    have two := slotWord (o := 0#64) (n := 8) (callChanges call) (by decide)
    rw [BitVec.add_zero] at one two
    exact (one.trans two).trans saved
  · rw [stored, levels, slotString far (by decide)]

/-- The check of the output key against the internal key and the root. -/
private theorem tweakStep (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (items : RowsInput H p.readable S base src rows) (lt : n < rows.length)
    (before : FrameState H S base start programShape C.sp C.rest mine k first (checkCells C) [])
    (h : Stage C fs vec src (src + word (24 * n)) (programEntry + 1856) first u)
    (long : 0 < rows[n].bytes.length) (rootSlot : readLE u.mem C.sp 8 = C.sp + 272#64)
    (inner : readLE u.mem (C.sp + 8#64) 8 = C.sp + 208#64)
    (outer : readLE u.mem (C.sp + 56#64) 8 = C.sp + 240#64)
    (next : ∀ v, Stage C fs vec src (src + word (24 * n)) (programEntry + 1892) first v →
      (v.regs 0).truncate 8 = (if decide (tweakPubKey (argument u.mem (C.sp + 208#64) 32#64)
        (argument u.mem (C.sp + 272#64) 32#64) = some (UInt8.ofBitVec (base rows[n].ptr) &&& 1 == 1,
          argument u.mem (C.sp + 240#64) 32#64)) then (1 : BitVec 8) else 0) →
      Changes (spots C.sp [(18446744073709551608#64, 8), (18446744073709502280#64, 49328)])
        u.mem v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  have item := items.now frame0.work lt
  have h0 := h
  obtain ⟨⟨⟨pc, tls, df, top, frame⟩, status, at_, bare⟩, last, keep⟩ := h
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, call, a7, a6, a2, a1⟩ := tweakCall (f := f) (fs := fsV) linked fixed.room
    top frame last (item.read.head 16 (by decide)) item.first (item.source.head 1 (by omega))
    rootSlot inner outer
  have far := callChanges call
  have now := keep.trans (StackBlock.spots_cover far (by decide))
  have work := (commitFrame world before now).work
  have part := blockPart (z := CoreTapCheck.block) (d := 18446744073709551440#64) fixed
    (by decide)
  have go := moves work part
  have topT := calleeTop call (d := 18446744073709551440#64) (e := 168#64) (by decide)
  have byte := firstByte items frame0.work part (List.getElem_mem lt) long
  have request : CoreTapCheck.Request p (C.sp + 18446744073709551440#64) t (C.sp + 240#64)
      (C.sp + 208#64) (C.sp + 272#64) (UInt8.ofBitVec (base rows[n].ptr) &&& 1 == 1) := {
    pc := call.pc
    top := topT
    direction := path.direction.trans df
    texts := tools.later fixed.ses.write work (by simp)
    room := fixed.room.nested _ (by decide) (by decide) (by decide)
    globals := call.tls ▸ secpLater fixed spend work part
    link := lt_of_eq_of_lt (congrArg BitVec.toNat (topT ▸ call.link)) (by decide)
    outArg := a7
    keyArg := a6
    rootArg := a2
    some := fun zero => by
      have low := fixed.room.read.1
      rw [(BitVec.eq_sub_iff_add_eq.mpr zero : C.sp = 0 - 272#64)] at low
      exact absurd low (by decide)
    parityArg := by
      rw [a1, byte]
      generalize base rows[n].ptr = b
      revert b
      decide
    outArea := slotForeign fixed (by decide) (by decide)
    keyArea := slotForeign fixed (by decide) (by decide)
    rootArea := slotForeign fixed (by decide) (by decide)
    tagArea := go.range _ _ tools.tweakArea
    tag := tools.tweak.moved (go.argument tools.tweakArea) }
  refine .code path ((CoreTapCheck.checkTapTweak sha cover rep request).bind fun v reply => ?_)
  obtain ⟨site, result, mem⟩ := reply
  rw [show C.sp + 18446744073709551440#64 + CoreTapCheck.block.1 =
    C.sp + 18446744073709502280#64 by rw [BitVec.add_assoc]; rfl] at mem
  have after : Changes (spots C.sp [(18446744073709502280#64, 49328)]) t.mem v.mem := mem
  rw [slotString far (by decide), slotString far (by decide), slotString far (by decide)] at result
  exact next v (h0.after (callBack call site) (slotsAppend far after) (by decide)) result
    (slotsAppend far after)

/-- The calls decide BIP341 script-path verification for the last two items.
The leaf hash of the script stays in the execution data. -/
theorem commitment (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (compareLibrary p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (size : C.hash.length = 32) (items : RowsInput H p.readable S base src rows)
    (scriptAt : rows[n]? = some script) (controlAt : rows[n + 1]? = some control)
    (length : control.bytes.length = 33 + 32 * depth) (small : depth ≤ 128)
    (before : FrameState H S base start programShape C.sp C.rest mine k first (checkCells C) [])
    (h : Stage C fs vec src (src + word (24 * (n + 1))) (programEntry + 1613) first u)
    (total : u.regs 2 = word (24 * (n + 1))) (here : u.regs 1 = control.ptr)
    (slot : readLE u.mem (C.sp + 56#64) 8 = C.program)
    (next : ∀ v, Stage C fs vec src (src + word (24 * (n + 1))) (programEntry + 1892) first v →
      (v.regs 0).truncate 8 =
        (if verifyScriptPath C.hash control.bytes script.bytes then (1 : BitVec 8) else 0) →
      argument v.mem (C.sp + 529#64) 32#64 =
        tapLeafHash (UInt8.ofBitVec (base control.ptr) &&& 0xfe) script.bytes →
      readLE v.mem (C.sp + 16#64) 8 = src + word (24 * n) →
      readLE v.mem (C.sp + 24#64) 8 = readLE u.mem (C.sp + 24#64) 8 →
      Served p lib post v) : Served p lib post u := by
  refine leafStep sha world tools items scriptAt controlAt before h total here (by omega) slot
    fun v1 h1 slot1 hash1 row1 index1 => ?_
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp controlAt
  have mem := List.getElem_mem lt
  have byte := firstByte items (commitFrame world before h.keep).work
    (blockPart (z := CoreTapCheck.block) (d := 18446744073709551440#64) world.fixed (by decide))
    mem (by omega)
  rw [byte] at hash1
  refine innerStep cover world spend size items lt before h1 (by omega) slot1
    fun v2 h2 slot2 inner2 leaf2 key2 row2 index2 => ?_
  refine outerStep cover world spend size before h2 slot2 fun v3 h3 outer3 out3 keep3 => ?_
  refine rootStep sha order world tools items lt before h3 length small
    fun v4 h4 slot4 root4 keep4 => ?_
  have inner4 := (slotWord keep4 (by decide)).trans ((slotWord keep3 (by decide)).trans inner2)
  have outer4 := (slotWord keep4 (by decide)).trans outer3
  have key4 := (slotString keep4 (by decide)).trans ((slotString keep3 (by decide)).trans key2)
  have out4 := (slotString keep4 (by decide)).trans out3
  have leaf3 := (slotString keep3 (by decide)).trans (leaf2.trans hash1)
  refine tweakStep sha cover rep world spend tools items lt before h4 (by omega) slot4 inner4
    outer4 fun v5 h5 result keep5 => ?_
  have data : argument base rows[n + 1].ptr (word (33 + 32 * depth)) = rows[n + 1].bytes := by
    rw [← length]
    exact (items.headers (n + 1) lt).data
  refine next v5 h5 ?_ ?_ ?_ ?_
  · rw [result, key4, root4, out4, leaf3, ← data, ← Core.ControlBytes.verdict small size]
    rfl
  · exact (slotString keep5 (by decide)).trans ((slotString keep4 (by decide)).trans leaf3)
  · exact (slotWord keep5 (by decide)).trans ((slotWord keep4 (by decide)).trans
      ((slotWord keep3 (by decide)).trans (row2.trans row1)))
  · exact (slotWord keep5 (by decide)).trans ((slotWord keep4 (by decide)).trans
      ((slotWord keep3 (by decide)).trans (index2.trans index1)))

end BtcLean.Impl.ISA.X86.CoreTaproot

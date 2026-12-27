import BtcLean.Impl.ISA.Core.ControlBytes
import BtcLean.Impl.ISA.RV64.CoreRowsInput
import BtcLean.Impl.ISA.RV64.CoreTapCheckMain
import BtcLean.Impl.ISA.RV64.CoreTapLeafMain
import BtcLean.Impl.ISA.RV64.CoreTapRootMain
import BtcLean.Impl.ISA.RV64.CoreTaprootCommitting
import BtcLean.Impl.ISA.RV64.CoreTaprootStage
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.RV64.XOnlyCtor
import BtcLean.Impl.ISA.StackNested

/-!
  # The commitment check inside RV64 VerifyWitnessProgram

  Checked claims:
  * The leaf hash goes into the execution data.
  * The five calls decide whether the output key commits to the script and the
    control block, as the reference does.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CheckContext)
open BtcLean.Script.Taproot
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.ControlBytes (path)
open Core.SecpParse (Faithful)
open CoreEval (Regs)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness
open ShaReply (argument)
open StackBlock (Foreign spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m : Memory} {vec src row pc back : Word} {C : ProgramCall}
  {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k n depth : Nat} {rows : List StackRow} {script control : StackRow}
  {u v : State} {post : State → Prop} {ctx : CheckContext} {input : TxIn} {out : TxOut}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {root : List UInt8}

/-- The fixed facts of the frame. -/
abbrev ProgramFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (C : ProgramCall) : Prop :=
  FrameFixed p H lib S base C.cell programShape C.sp C.rest

/-- A slot of the frame is a readable range outside the block of a callee. -/
private theorem slotForeign (fixed : ProgramFixed p H lib S base C) {z : Word × Nat} {d o : Word}
    {n : Nat} (fit : programShape.Fits [(o, n)]) (gap : SlotsApart (d + z.1, z.2) (o, n)) :
    Foreign p.readable z (C.sp + d) (C.sp + o) n := by
  have fit := fit _ (List.mem_singleton_self _)
  refine ⟨fixed.room.span _ _ fit, ?_⟩
  have := (SlotsApart.spots (sp := C.sp) gap).reads
  rwa [← BitVec.add_assoc] at this

/-- The block of a callee lies on the shared stack. -/
theorem blockPart (fixed : ProgramFixed p H lib S base C) {z : Word × Nat} {d : Word}
    (fit : programShape.Fits [(d + z.1, z.2)]) : Part (C.sp + d + z.1, z.2) S := by
  rw [BitVec.add_assoc]
  exact fixed.stacked fit _ (by simp [spots])

/-- The block of a callee can be used. -/
private theorem blockRoom (fixed : ProgramFixed p H lib S base C) {z : Word × Nat} {d : Word}
    (fit : programShape.Fits [(d + z.1, z.2)]) (even : d.toNat % 16 = 0) :
    Hasher.Room p z (C.sp + d) := by
  have fit := fit _ (List.mem_singleton_self _)
  refine ⟨fixed.room.even _ 16 ⟨dvd_refl _, even⟩, ?_, ?_⟩ <;> rw [BitVec.add_assoc]
  · exact fixed.room.span _ _ fit
  · exact fixed.room.own _ _ fit

/-- The stack pointer of a callee. -/
private theorem calleeTop {t : Nat → Word} {d e : Word} (top : t 2 = C.sp) (same : d + e = 0#64) :
    t 2 = C.sp + d + e := by
  rw [top, BitVec.add_assoc, same, BitVec.add_zero]

/-- The header of an item lies outside the stack of the function. -/
theorem rowFar (fixed : ProgramFixed p H lib S base C)
    (input : RowsInput H p.readable S base src rows) (lt : n < rows.length) :
    Far C.sp (src + word (24 * n)) 16 := by
  have few := input.few
  have value : (word (24 * n)).toNat = 24 * n := X86.Counts.value (by omega)
  refine ((input.away.mono fixed.frame.inside).mono_right (Part.at_ (s := (src, 24 * rows.length))
    (word (24 * n)) 16 ?_)).reads
  rw [value]
  dsimp only
  omega

/-- Part of an item is a range of the outermost caller. -/
theorem rowCaller (input : RowsInput H p.readable S base src rows) {row : StackRow}
    (mem : row ∈ rows) {o : Word} {l : Nat} (fit : o.toNat + l ≤ row.bytes.length) :
    HeldRange p H S base (row.ptr + o) l := by
  have part : Part (row.ptr + o, l) (row.ptr, row.bytes.length) :=
    Part.at_ (s := (row.ptr, row.bytes.length)) o l fit
  have gap := ((input.rowAway row mem).mono_right part).reads
  rw [show S.1 = S.1 + 0#64 from (BitVec.add_zero _).symm] at gap
  have span := (input.rowRead row mem).field o.toNat l fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at span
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

/-- The leaf hash of the script. -/
private theorem leafStep (sha : lib.Covers (CoreSha.library p))
    (world : ProgramSetting p H lib S base start C) (tools : Committing p H S base)
    (input : RowsInput H p.readable S base src rows) (scriptAt : rows[n]? = some script)
    (controlAt : rows[n + 1]? = some control)
    (before : FrameState H S base start programShape C.sp C.rest mine k u.mem (markedCells C) [])
    (site : VerifySite (C.marking vec src (n + 2)) (programEntry + 1188) u)
    (r25 : u.regs 25 = src + word (24 * (n + 1))) (r15 : u.regs 15 = word (24 * (n + 1)))
    (r13 : u.regs 13 = control.ptr) (long : 0 < control.bytes.length)
    (next : ∀ v, Stage C vec src (n + 2) (src + word (24 * n)) (src + word (24 * (n + 1)))
        (programEntry + 1228) u.mem v →
      argument v.mem (C.sp + 16#64) 32#64 = tapLeafHash
        (UInt8.ofBitVec ((readLE u.mem control.ptr 1 &&& 254#64).truncate 8)) script.bytes →
      v.regs 23 = C.sp + 553#64 → v.regs 26 = C.program → v.regs 27 = C.sp + 16#64 →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses before.work
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp scriptAt
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.mp controlAt
  have item := input.now before.work lt
  have other := input.now before.work lt'
  have small := item.small
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, r1, r10, r11, r12, r13, regs, r23, r26, r27, keep⟩ := leafCall linked
    fixed.room hold r25 r15 r13 (by simpa using item.read.field 0 16 (by decide)) item.even
    (rowFar fixed input lt) item.first item.last
    (by simpa using other.source.field 0 1 (by omega))
  have now := StackBlock.spots_cover keep (show ∀ q ∈ _, ∃ r ∈ commitSlots, _ by decide)
  have frame1 := commitFrame world before now
  have work : HeapWork H S base t.mem mine k := frame1.work
  have part := blockPart (z := CoreTapLeaf.routine.zone) (d := 18446744073709551424#64) fixed
    (by decide)
  have go := moves work part
  have top : t.regs 2 = C.sp := (committingRegs regs).1
  have slotPart := fixed.stacked (os := [(16#64, 32)]) (by decide) (C.sp + 16#64, 32)
    (by simp [spots])
  have texts := tools.later (some := [(CoreTapLeaf.here, CoreTapLeaf.routine.code)])
    fixed.ses.write work (by simp)
  have room := blockRoom (z := CoreTapLeaf.routine.zone) (d := 18446744073709551424#64) fixed
    (by decide) (by decide)
  have request : CoreTap.Request CoreTapLeaf.routine "TapLeaf" CoreTapLeaf.tagged p
      (C.sp + 18446744073709551424#64) C.cell t (C.sp + 16#64) := {
    pc := pcT
    top := calleeTop top (by decide)
    env := ⟨texts.routines _ List.mem_cons_self, texts.services, room.aligned, room.read,
      room.write⟩
    link := by rw [r1]; decide
    destArg := r10
    tagArea := go.range _ _ tools.leafArea
    tag := tools.leaf.moved (go.argument tools.leafArea)
    got := ⟨fixed.ses.slotRead.2, (fixed.ses.slotAway.mono part).reads⟩
    gotEntry := fixed.ses.slot work
    guard := ⟨fixed.ses.tls.2, (fixed.ses.away.mono part).reads⟩
    round := fixed.ses.tls.1
    write := fixed.room.own _ _ (by decide)
    dest := slotForeign fixed (by decide) (by decide)
    apart := (fixed.ses.away.mono slotPart).reads }
  have size : (word rows[n].bytes.length).toNat = rows[n].bytes.length :=
    X86.Counts.value (by omega)
  have body := input.rowAway _ (List.getElem_mem lt)
  refine .code path (((CoreTapLeaf.computeTapleafHash request r12 r13
    (by rw [size]; exact ⟨item.source, (body.mono part).reads⟩)
    (by rw [size]; exact (body.mono slotPart).reads)).widen sha).bind fun v reply => ?_)
  obtain ⟨pcV, topV, kept, -, stored, mem⟩ := reply
  rw [show C.sp + 18446744073709551424#64 + Eval.WitnessHash.below.1 =
    C.sp + 18446744073709547328#64 by rw [BitVec.add_assoc]; rfl] at mem
  have after : Changes (spots C.sp [(16#64, 32), (18446744073709547328#64, 4288)]) t.mem v.mem :=
    mem
  have same : argument t.mem rows[n].ptr (word rows[n].bytes.length) = rows[n].bytes :=
    (input.now work lt).data
  refine next v (.after regs now (pcV.trans r1) topV kept after (by decide)) ?_ ?_ ?_ ?_
  · rw [stored, r11, same]
  · exact (kept 23 (by decide)).trans r23
  · exact (kept 26 (by decide)).trans r26
  · exact (kept 27 (by decide)).trans r27

/-- The leaf hash is copied into the execution data. -/
private theorem copyStep (world : ProgramSetting p H lib S base start C)
    {script control : Word} {c : Nat}
    (before : FrameState H S base start programShape C.sp C.rest mine k first (markedCells C) [])
    (h : Stage C vec src c script control (programEntry + 1228) first u)
    (r23 : u.regs 23 = C.sp + 553#64) (r26 : u.regs 26 = C.program)
    (r27 : u.regs 27 = C.sp + 16#64)
    (next : ∀ v, Stage C vec src c script control (programEntry + 1244) first v →
      argument v.mem (C.sp + 553#64) 32#64 = argument u.mem (C.sp + 16#64) 32#64 →
      v.regs 23 = C.sp + 553#64 → v.regs 26 = C.program →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  have h0 := h
  obtain ⟨⟨pc, hold⟩, keep⟩ := h
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, r1, r10, r11, r12, regs, r23, rest, memT⟩ := leafCopy linked hold r23 r27
  rw [← memT] at frame0 keep
  obtain ⟨names, trail, listed⟩ := frame0.trail
  have data : programShape.Fits [(553#64, 32)] := by decide
  have mineData : (C.sp + 553#64, 32) ∈ spots C.sp [(553#64, 32)] := by simp [spots]
  refine .code path (transfer (s := .copy) (g := t.regs) (m := t.mem) (back := programEntry + 1244)
    (d := C.sp + 553#64) (a := C.sp + 16#64) (n := 32)
    fixed.ses fixed.frame (by decide)
    ⟨pcT, rfl, r1, (committingRegs regs).1, fun _ _ => rfl⟩ (by decide)
    (.inr ⟨rfl, (show SlotsApart (553#64, 32) (16#64, 32) by decide).spots⟩)
    frame0.work trail fixed.scratch r10 r11 r12 (by decide)
    (fixed.room.span _ _ (by decide))
    ((show SlotsApart (18446744073709547520#64, 4096) (16#64, 32) by decide).spots)
    ⟨_, List.mem_cons_self, fixed.stacked data _ mineData⟩
    ((show SlotsApart (18446744073709547520#64, 4096) (553#64, 32) by decide).spots)
    ⟨_, List.mem_append_left _ List.mem_cons_self, programShape.slots data _ mineData⟩
    fun v site keepV same r10V workV trailV => ?_)
  have keepV : Changes (spots C.sp [(553#64, 32), (18446744073709547520#64, 4096)]) m v.mem :=
    memT ▸ keepV
  refine next v ⟨⟨site.pc, returnRegs regs site committingOwn⟩, (memT ▸ keep).trans
    (StackBlock.spots_cover keepV (by decide))⟩ ?_ ?_ ?_
  · rw [← memT]
    exact moved_argument (n := 32) (by decide) same
  · exact (site.kept 23 (by decide)).trans r23
  · exact (site.kept 26 (by decide)).trans ((rest 26 (by simp)).trans r26)

/-- The code of libsecp256k1 with its context, and the stack guard, for a
callee with the block `z`. -/
private theorem secpLater {z : Word × Nat} {sp : Word} (fixed : ProgramFixed p H lib S base C)
    (spend : Spending p H lib S base P ctx input out) (work : HeapWork H S base m mine k)
    (part : Part (sp + z.1, z.2) S) : XOnly.Globals p z sp C.cell m := by
  have ses := fixed.ses
  have go := moves work part
  refine ⟨⟨fun k => codeLater ses.write work (spend.secp.code k),
    (go.read spend.table).trans spend.secp.got, spend.secp.gotRead,
    (go.read spend.slot).trans spend.secp.slot, spend.secp.slotRead, ?_,
    spend.secp.contextRead⟩, (go.range _ _ spend.table).2, (go.range _ _ spend.slot).2,
    (go.range _ _ spend.context).2, ⟨ses.slotRead.2, (ses.slotAway.mono part).reads⟩,
    ses.slot work, ⟨ses.tls.2, (ses.away.mono part).reads⟩, ses.tls.1⟩
  exact fun i lt => (go.at_ spend.context lt).trans (spend.secp.context i lt)

/-- The stack block of a constructor and the keys in the frame above it. -/
private abbrev ctorBlock : Word × Nat := XOnly.zone 392

/-- The constructor of a key copies 32 bytes into a slot of the frame. -/
private theorem ctorStep (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (fixed : ProgramFixed p H lib S base C)
    (spend : Spending p H lib S base P ctx input out) {t : State} {from_ o : Word}
    (work : HeapWork H S base t.mem mine k) (pc : t.pc = XOnly.ctorBase) (top : t.regs 2 = C.sp)
    (link : t.regs 1 = back) (even : back.toNat % 2 = 0)
    (a0 : t.regs 10 = C.sp + o) (a1 : t.regs 11 = from_) (a2 : t.regs 12 = 32)
    (read : Span p.readable from_ 32) (away : Apart (programShape.range C.sp) (from_, 32))
    (inside : StackBlock.Within ctorBlock (XOnly.ctorWrites (80#64 + o)))
    (apart : XOnly.Clears (80#64 + o))
    (next : ∀ v, v.pc = back → v.regs 2 = t.regs 2 → (∀ j ∈ CoreSha.saved, v.regs j = t.regs j) →
      Changes (spots C.sp [(18446744073709502384#64, 49232), (o, 32)]) t.mem v.mem →
      argument v.mem (C.sp + o) 32#64 = argument t.mem from_ 32#64 → Served p lib post v) :
    Served p lib post t := by
  have fit : programShape.Fits [(18446744073709551536#64 + ctorBlock.1, ctorBlock.2)] := by decide
  have part := blockPart (z := ctorBlock) (d := 18446744073709551536#64) fixed fit
  have room := blockRoom (z := ctorBlock) (d := 18446744073709551536#64) fixed fit (by decide)
  have object : C.sp + 18446744073709551536#64 + (80#64 + o) = C.sp + o := by
    rw [BitVec.add_assoc, ← BitVec.add_assoc _ (80#64) o,
      show (18446744073709551536#64 : Word) + 80#64 = 0#64 by decide, BitVec.zero_add]
  have small := blockRoom (z := XOnly.ctorRoutine.zone) (d := 18446744073709551536#64) fixed
    (by decide) (by decide)
  have text := codeLater fixed.ses.write work (spend.texts.routines XOnly.ctorRoutine (by simp))
  have request : XOnly.CtorRequest p (C.sp + 18446744073709551536#64) C.cell 392 t (80#64 + o)
      from_ := {
    pc := pc
    top := calleeTop top (by decide)
    env := ⟨text, fun k => codeLater fixed.ses.write work (spend.texts.services k), small.aligned,
      small.read, small.write⟩
    room := ⟨room.aligned, room.read, room.write⟩
    globals := secpLater fixed spend work part
    link := link ▸ even
    objArg := a0.trans object.symm
    srcArg := a1
    lenArg := a2
    inside := inside
    apart := apart
    source := by
      refine ⟨read, ?_⟩
      have := (away.mono (programShape.slots fit _ (List.mem_singleton_self _))).reads
      unfold StackBlock.Away
      rw [BitVec.add_assoc]
      exact this }
  refine (XOnly.construct sha cover request).bind fun v reply => ?_
  obtain ⟨pcV, topV, kept, stored, mem⟩ := reply
  have mem : Changes (spots C.sp [(18446744073709502384#64, 49232), (o, 32)]) t.mem v.mem := by
    simp only [spots, XOnly.ctorWrites, List.map_cons, List.map_nil, object] at mem ⊢
    rwa [BitVec.add_assoc] at mem
  exact next v (pcV.trans link) topV kept mem (object ▸ stored)

/-- The constructor copies the internal key from the control block. -/
private theorem innerStep (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (size : C.hash.length = 32)
    (items : RowsInput H p.readable S base src rows) (lt : n < rows.length)
    {row : Word} {c : Nat}
    (before : FrameState H S base start programShape C.sp C.rest mine k first (markedCells C) [])
    (h : Stage C vec src c row (src + word (24 * n)) (programEntry + 1244) first u)
    (long : 32 < rows[n].bytes.length) (r23 : u.regs 23 = C.sp + 553#64)
    (r26 : u.regs 26 = C.program)
    (next : ∀ v, Stage C vec src c row (src + word (24 * n)) (programEntry + 1298) first v →
      argument v.mem (C.sp + 553#64) 32#64 = argument u.mem (C.sp + 553#64) 32#64 →
      argument v.mem (C.sp + 248#64) 32#64 = argument base (rows[n].ptr + 1#64) 32#64 →
      v.regs 23 = C.sp + 553#64 → v.regs 26 = C.program → v.regs 20 = C.sp + 248#64 →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  have item := items.now frame0.work lt
  have small := item.small
  obtain ⟨_, trail, -⟩ := frame0.trail
  have key := world.program.now trail
  obtain ⟨⟨pc, hold⟩, keep⟩ := h
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, r1, r10, r11, r12, regs, r23, r26, r20, delta⟩ := innerCall linked
    fixed.room hold r23 r26 (by simpa using item.read.field 0 16 (by decide)) item.even
    (rowFar fixed items lt) item.first item.last long small key.read key.even
    (key.clear _ List.mem_cons_self).reads key.first (size ▸ key.last)
  have now := keep.trans (StackBlock.spots_cover delta (by decide))
  have work := (commitFrame world before now).work
  have own : HeldRange p H S base (rows[n].ptr + 1#64) 32 :=
    rowCaller items (List.getElem_mem lt) (by change 1 + 32 ≤ _; omega)
  have go := moves work (blockPart (z := ctorBlock) (d := 18446744073709551536#64) fixed
    (by decide))
  refine .code path (ctorStep sha cover fixed spend (o := 248#64) work pcT
    (committingRegs regs).1 r1 (by decide) r10 r11 r12 (go.range _ _ own).1
    ((HeldRange.apart own).mono fixed.frame.inside) (by decide) (by decide)
    fun v pcV top kept mem stored => ?_)
  refine next v (.after regs now pcV top kept mem (by decide)) ?_ (stored.trans (go.argument own))
    ((kept 23 (by decide)).trans r23) ((kept 26 (by decide)).trans r26)
    ((kept 20 (by decide)).trans r20)
  exact (slotString mem (by decide)).trans (slotString delta (by decide))

/-- The constructor copies the output key from the program. -/
private theorem outerStep (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (size : C.hash.length = 32)
    {row last : Word} {c : Nat}
    (before : FrameState H S base start programShape C.sp C.rest mine k first (markedCells C) [])
    (h : Stage C vec src c row last (programEntry + 1298) first u)
    (r23 : u.regs 23 = C.sp + 553#64) (r26 : u.regs 26 = C.program)
    (r20 : u.regs 20 = C.sp + 248#64)
    (next : ∀ v, Stage C vec src c row last (programEntry + 1322) first v →
      argument v.mem (C.sp + 280#64) 32#64 = C.hash →
      Changes (spots C.sp [(120#64, 16), (18446744073709502384#64, 49232), (280#64, 32)])
        u.mem v.mem →
      v.regs 23 = C.sp + 553#64 → v.regs 26 = C.sp + 280#64 → v.regs 20 = C.sp + 248#64 →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  obtain ⟨_, trail, -⟩ := frame0.trail
  have key := world.program.now trail
  obtain ⟨⟨pc, hold⟩, keep⟩ := h
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, r1, r10, r11, r12, regs, r23, r26, r20, delta⟩ := outerCall linked
    fixed.room hold r23 r26 r20 key.read key.even (key.clear _ List.mem_cons_self).reads key.first
    (size ▸ key.last)
  have now := keep.trans (StackBlock.spots_cover delta (by decide))
  have frame1 := commitFrame world before now
  obtain ⟨_, trail1, -⟩ := frame1.trail
  have key1 := world.program.now trail1
  refine .code path (ctorStep sha cover fixed spend (o := 280#64) frame1.work pcT
    (committingRegs regs).1 r1 (by decide) r10 r11 r12 (size ▸ key.readData)
    (size ▸ key.clearData _ List.mem_cons_self) (by decide) (by decide)
    fun v pcV top kept mem stored => ?_)
  refine next v (.after regs now pcV top kept mem (by decide)) (stored.trans ?_)
    (slotsAppend delta mem) ((kept 23 (by decide)).trans r23) ((kept 26 (by decide)).trans r26)
    ((kept 20 (by decide)).trans r20)
  have data := key1.data
  rwa [size] at data

/-- The merkle root of the path in the control block. -/
private theorem rootStep (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (Compare.library p)) (world : ProgramSetting p H lib S base start C)
    (tools : Committing p H S base) (items : RowsInput H p.readable S base src rows)
    (lt : n < rows.length) {row : Word} {c : Nat}
    (before : FrameState H S base start programShape C.sp C.rest mine k first (markedCells C) [])
    (h : Stage C vec src c row (src + word (24 * n)) (programEntry + 1322) first u)
    (length : rows[n].bytes.length = 33 + 32 * depth) (small : depth ≤ 128)
    (r23 : u.regs 23 = C.sp + 553#64) (r26 : u.regs 26 = C.sp + 280#64)
    (r20 : u.regs 20 = C.sp + 248#64)
    (next : ∀ v, Stage C vec src c row (src + word (24 * n)) (programEntry + 1348) first v →
      argument v.mem (C.sp + 312#64) 32#64 = merkleRootOfPath
        (argument u.mem (C.sp + 553#64) 32#64) (path base rows[n].ptr depth) →
      Changes (spots C.sp [(104#64, 16), (312#64, 32), (18446744073709547168#64, 4448)])
        u.mem v.mem →
      v.regs 26 = C.sp + 280#64 → v.regs 20 = C.sp + 248#64 → v.regs 27 = C.sp + 312#64 →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  have item := items.now frame0.work lt
  obtain ⟨⟨pc, hold⟩, keep⟩ := h
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, r1, r10, r11, r12, r13, regs, r26, r20, r27, delta⟩ := rootCall linked
    fixed.room hold r23 r26 r20 (by simpa using item.read.field 0 16 (by decide)) item.even
    (rowFar fixed items lt) item.first item.last
  have now := keep.trans (StackBlock.spots_cover delta (by decide))
  have work := (commitFrame world before now).work
  have part := blockPart (z := CoreTapRoot.block) (d := 18446744073709551472#64) fixed (by decide)
  have go := moves work part
  have mem := List.getElem_mem lt
  have whole : HeldRange p H S base rows[n].ptr (33 + 32 * depth) := by
    have := rowCaller (o := 0#64) (l := 33 + 32 * depth) items mem (by
      change 0 + _ ≤ _
      omega)
    rwa [BitVec.add_zero] at this
  have slotPart := fixed.stacked (os := [(312#64, 32)]) (by decide) (C.sp + 312#64, 32)
    (by simp [spots])
  have request : CoreTapRoot.Request p (C.sp + 18446744073709551472#64) C.cell t (C.sp + 312#64)
      rows[n].ptr (C.sp + 553#64) depth := {
    pc := pcT
    top := calleeTop (committingRegs regs).1 (by decide)
    texts := tools.later fixed.ses.write work (by simp)
    room := blockRoom (z := CoreTapRoot.block) fixed (by decide) (by decide)
    link := by rw [r1]; decide
    destArg := r10
    controlArg := r11
    lenArg := length ▸ r12
    small
    leafArg := r13
    controlArea := go.range _ _ whole
    leafArea := slotForeign fixed (by decide) (by decide)
    tagArea := go.range _ _ tools.branchArea
    tag := tools.branch.moved (go.argument tools.branchArea)
    got := ⟨fixed.ses.slotRead.2, (fixed.ses.slotAway.mono part).reads⟩
    gotEntry := fixed.ses.slot work
    guard := ⟨fixed.ses.tls.2, (fixed.ses.away.mono part).reads⟩
    round := fixed.ses.tls.1
    write := fixed.room.own _ _ (by decide)
    dest := slotForeign fixed (by decide) (by decide)
    apart := ⟨((HeldRange.apart whole).mono slotPart).reads,
      DisjointRead.atOffsets C.sp (by decide), (fixed.ses.away.mono slotPart).reads,
      ((HeldRange.apart tools.branchArea).mono slotPart).reads,
      (fixed.ses.slotAway.mono slotPart).reads⟩ }
  refine .code path ((CoreTapRoot.computeTaprootMerkleRoot sha order request).bind
    fun v reply => ?_)
  obtain ⟨pcV, top, kept, -, stored, mem'⟩ := reply
  rw [show C.sp + 18446744073709551472#64 + CoreTapRoot.block.1 =
    C.sp + 18446744073709547168#64 by rw [BitVec.add_assoc]; rfl] at mem'
  have after : Changes (spots C.sp [(312#64, 32), (18446744073709547168#64, 4448)]) t.mem v.mem :=
    mem'
  have levels : Core.ControlBytes.path t.mem rows[n].ptr depth =
      Core.ControlBytes.path base rows[n].ptr depth := by
    refine List.map_congr_left fun j own => ?_
    have := List.mem_range.mp own
    refine go.argument (rowCaller items mem ?_)
    rw [X86.Counts.value (by omega)]
    change _ + 32 ≤ _
    omega
  refine next v (.after regs now (pcV.trans r1) top kept after (by decide)) ?_
    (slotsAppend delta after) ((kept 26 (by decide)).trans r26) ((kept 20 (by decide)).trans r20)
    ((kept 27 (by decide)).trans r27)
  rw [stored, levels, slotString delta (by decide)]

/-- The check of the output key against the internal key and the root. -/
private theorem tweakStep (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (items : RowsInput H p.readable S base src rows) (lt : n < rows.length)
    {row : Word} {c : Nat}
    (before : FrameState H S base start programShape C.sp C.rest mine k first (markedCells C) [])
    (h : Stage C vec src c row (src + word (24 * n)) (programEntry + 1348) first u)
    (long : 0 < rows[n].bytes.length) (r26 : u.regs 26 = C.sp + 280#64)
    (r20 : u.regs 20 = C.sp + 248#64) (r27 : u.regs 27 = C.sp + 312#64)
    (next : ∀ v, Stage C vec src c row (src + word (24 * n)) (programEntry + 1368) first v →
      v.regs 10 = (if decide (tweakPubKey (argument u.mem (C.sp + 248#64) 32#64)
        (argument u.mem (C.sp + 312#64) 32#64) = some (UInt8.ofBitVec (base rows[n].ptr) &&& 1 == 1,
          argument u.mem (C.sp + 280#64) 32#64)) then 1 else 0) →
      Changes (spots C.sp [(18446744073709502272#64, 49344)]) u.mem v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have frame0 := commitFrame world before h.keep
  have linked := world.linked.work fixed.ses frame0.work
  have item := items.now frame0.work lt
  obtain ⟨⟨pc, hold⟩, keep⟩ := h
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, r1, r10, r11, r12, r13, regs, rfl⟩ := tweakCall linked hold r26 r20 r27
    (by simpa using item.read.field 0 8 (by decide)) item.even item.first
    (by simpa using item.source.field 0 1 (by omega))
  have work := frame0.work
  have part := blockPart (z := CoreTapCheck.block) (d := 18446744073709551424#64) fixed
    (by decide)
  have go := moves work part
  have byte := firstByte items work part (List.getElem_mem lt) long
  have wide : readLE t.mem rows[n].ptr 1 = (base rows[n].ptr).zeroExtend 64 := by
    rw [← byte]
    simp [readLE]
  have request : CoreTapCheck.Request p (C.sp + 18446744073709551424#64) C.cell t (C.sp + 280#64)
      (C.sp + 248#64) (C.sp + 312#64) (UInt8.ofBitVec (base rows[n].ptr) &&& 1 == 1) := {
    pc := pcT
    top := calleeTop (committingRegs regs).1 (by decide)
    texts := tools.later fixed.ses.write work (by simp)
    room := blockRoom (z := CoreTapCheck.block) fixed (by decide) (by decide)
    globals := secpLater fixed spend work part
    link := by rw [r1]; decide
    outArg := r10
    keyArg := r11
    rootArg := r12
    some := fun zero => by
      have low := (fixed.room.span 0#64 800 (by decide)).1
      rw [(BitVec.eq_sub_iff_add_eq.mpr zero : C.sp = 0 - 312#64)] at low
      exact absurd low (by decide)
    parityArg := by
      rw [r13, wide]
      generalize base rows[n].ptr = b
      revert b
      decide
    outArea := slotForeign fixed (by decide) (by decide)
    keyArea := slotForeign fixed (by decide) (by decide)
    rootArea := slotForeign fixed (by decide) (by decide)
    tagArea := go.range _ _ tools.tweakArea
    tag := tools.tweak.moved (go.argument tools.tweakArea) }
  refine .code path ((CoreTapCheck.checkTapTweak sha cover rep request).bind fun v reply => ?_)
  obtain ⟨pcV, top, kept, result, mem⟩ := reply
  rw [show C.sp + 18446744073709551424#64 + CoreTapCheck.block.1 =
    C.sp + 18446744073709502272#64 by rw [BitVec.add_assoc]; rfl] at mem
  have after : Changes (spots C.sp [(18446744073709502272#64, 49344)]) t.mem v.mem := mem
  exact next v (.after regs keep (pcV.trans r1) top kept after (by decide)) result after

/-- The calls decide BIP341 script-path verification for the last two items.
The leaf hash of the script stays in the execution data. -/
theorem commitment (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (size : C.hash.length = 32) (items : RowsInput H p.readable S base src rows)
    (scriptAt : rows[n]? = some script) (controlAt : rows[n + 1]? = some control)
    (length : control.bytes.length = 33 + 32 * depth) (small : depth ≤ 128)
    (before : FrameState H S base start programShape C.sp C.rest mine k u.mem (markedCells C) [])
    (site : VerifySite (C.marking vec src (n + 2)) (programEntry + 1188) u)
    (r25 : u.regs 25 = src + word (24 * (n + 1))) (r15 : u.regs 15 = word (24 * (n + 1)))
    (r13 : u.regs 13 = control.ptr)
    (next : ∀ v, Stage C vec src (n + 2) (src + word (24 * n)) (src + word (24 * (n + 1)))
        (programEntry + 1368) u.mem v →
      v.regs 10 = (if verifyScriptPath C.hash control.bytes script.bytes then 1 else 0) →
      argument v.mem (C.sp + 553#64) 32#64 =
        tapLeafHash (UInt8.ofBitVec (base control.ptr) &&& 0xfe) script.bytes →
      Served p lib post v) : Served p lib post u := by
  refine leafStep sha world tools items scriptAt controlAt before site r25 r15 r13 (by omega)
    fun v0 h0 hash0 r23 r26 r27 => ?_
  refine copyStep world before h0 r23 r26 r27 fun v1 h1 hash1 r23 r26 => ?_
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp controlAt
  have mem := List.getElem_mem lt
  have byte := firstByte items before.work
    (blockPart (z := CoreTapCheck.block) (d := 18446744073709551424#64) world.fixed (by decide))
    mem (by omega)
  have version : (readLE u.mem rows[n + 1].ptr 1 &&& 254#64).truncate 8 =
      base rows[n + 1].ptr &&& 0xfe#8 := by
    rw [← byte]
    generalize readLE u.mem rows[n + 1].ptr 1 = b
    bv_decide
  rw [version] at hash0
  refine innerStep sha cover world spend size items lt before h1 (by omega) r23 r26
    fun v2 h2 leaf2 key2 r23 r26 r20 => ?_
  refine outerStep sha cover world spend size before h2 r23 r26 r20
    fun v3 h3 out3 keep3 r23 r26 r20 => ?_
  refine rootStep sha order world tools items lt before h3 length small r23 r26 r20
    fun v4 h4 root4 keep4 r26 r20 r27 => ?_
  have key4 := (slotString keep4 (by decide)).trans ((slotString keep3 (by decide)).trans key2)
  have out4 := (slotString keep4 (by decide)).trans out3
  have leaf3 := (slotString keep3 (by decide)).trans (leaf2.trans (hash1.trans hash0))
  refine tweakStep sha cover rep world spend tools items lt before h4 (by omega) r26 r20 r27
    fun v5 h5 result keep5 => ?_
  have data : argument base rows[n + 1].ptr (word (33 + 32 * depth)) = rows[n + 1].bytes := by
    rw [← length]
    exact (items.headers (n + 1) lt).data
  refine next v5 h5 ?_ ?_
  · rw [result, key4, root4, out4, leaf3, ← data, ← Core.ControlBytes.verdict small size]
    rfl
  · exact (slotString keep5 (by decide)).trans ((slotString keep4 (by decide)).trans leaf3)

end BtcLean.Impl.ISA.RV64.CoreTaproot

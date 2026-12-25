import BtcLean.Impl.ISA.X86.CoreTaprootCall
import BtcLean.Impl.ISA.X86.CoreTaprootLeave
import BtcLean.Impl.ISA.X86.CoreTaprootSchnorr
import BtcLean.Impl.ISA.X86.CoreTaprootStart

/-!
  # The Taproot key path in x86-64 VerifyWitnessProgram

  One witness item without an annex is a signature for the output key.

  Checked claims:
  * With the annex in the execution data the function returns the verdict of
    the reference Schnorr check and sets the matching status.
  * One witness item alone has no annex and follows the same path.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked Spending
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.Bip341 (ExecData)
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open Core.SecpParse (Faithful)
open Hasher (user)
open ShaReply (argument)
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

/-- The Schnorr check has three errors, and Core numbers them alike. -/
theorem number_eq {ctx : SpendContext} {annex : Option (List UInt8)}
    {ext : Option ScriptPathExtension} {sig key : List UInt8} {e : SpendError}
    (h : ctx.checkSchnorrSignature annex ext sig key = .error e) :
    Core.SchnorrVerdict.number e = spendStatus (.error e : Except SpendError Unit) := by
  have three : e = .schnorrSigSize ∨ e = .schnorrSigHashType ∨ e = .schnorrSig := by
    unfold SpendContext.checkSchnorrSignature SpendContext.verifySchnorrWith at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> simp_all
  rcases three with rfl | rfl | rfl <;> rfl

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs vec src : Word} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k : Nat} {row : StackRow} {rows : List StackRow} {u : State}
  {post : State → Prop} {annex : Option (List UInt8)}
  {ctx : SpendContext} {input : TxIn} {out : TxOut}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The slots of the check are apart from the variables. -/
private theorem check_gap : ∀ o ∈ (18446744073709551592#64, 24) :: checkSlots,
    ∀ z ∈ cellSlots (checkCells C), SlotsApart o z := by
  simp only [checkSlots, checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The execution data for the key path. -/
private theorem execData (world : ProgramSetting p H lib S base start fs C) {i : Nat}
    {body : TxBody} (checked : readLE m (C.sp + 568#64) 1 = 1)
    (present : readLE m (C.sp + 569#64) 1 = if annex.isSome then 1 else 0)
    (digest : ∀ a, annex = some a → argument m (C.sp + 570#64) 32#64 = shaAnnex a)
    (unset : readLE m (C.sp + 648#64) 1 = 0) :
    ExecData (user p) CheckSchnorr.block (checkSp C) m (C.sp + 528#64) i body annex none := by
  have room := world.fixed.room
  refine ⟨⟨room.load _ _ (by decide), ?_⟩, ?_, ?_, ?_, fun a some => ?_, fun _ => .inl ?_, by simp⟩
  · unfold StackBlock.Away
    rw [checkSp, BitVec.add_assoc]
    exact Btcd.RiscV.DisjointRead.atOffsets C.sp (by decide)
  · have := room.vector 528#64 (by decide)
    omega
  · rw [BitVec.add_assoc]; exact checked
  · rw [BitVec.add_assoc]; exact present
  · rw [BitVec.add_assoc]; exact digest a some
  · rw [BitVec.add_assoc]; exact unset

/-- The verdict of the check is the result of the function. -/
private theorem finish (world : ProgramSetting p H lib S base start fs C)
    (site : CallSite (C.sp + 18446744073709551600#64) fs u.regs (programEntry + 1544) u)
    (frame : u.regs 5 = C.sp + 720#64) (status : u.regs 13 = C.err)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (checkCells C) [])
    {verdict : Except SpendError Unit}
    (value : (u.regs 0).truncate 8 = if verdict.isOk then 1#8 else 0#8)
    (stored : ∀ e, verdict = .error e →
      readLE u.mem C.err 4 = spendStatus (.error e : Except SpendError Unit))
    (next : ∀ v, ProgramDone p H S base start fs C mine k (spendValue verdict)
      (spendStatus verdict) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have size := h.cells (140#64, 4, 0) List.mem_cons_self
  have gap := statusApart world (o := 56#64) (n := 1) (by decide)
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, top, -, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, sizeT, memT⟩ := keyResume (f := f) (fs := fsV)
    linked fixed.room top frame status world.errSome value size world.stored
  have keep : Changes ([(C.err, 4)] ++ spots C.sp [(56#64, 1)]) m t.mem := by
    rw [memT]
    split
    · exact ((storeLE_changes (n := 1)).mono (by simp [spots])).trans
        ((storeLE_changes (n := 4)).mono (by simp))
    · exact (storeLE_changes (n := 1)).mono (by simp [spots])
  have result : readLE t.mem (C.sp + 56#64) 1 = spendValue verdict := by
    rw [memT]
    cases verdict with
    | ok _ =>
      refine ((storeLE_changes (n := 4)).read (.single gap.symm.reads)).trans ?_
      exact StackReads.one ..
    | error e => exact StackReads.one ..
  have code : readLE t.mem C.err 4 = spendStatus verdict := by
    rw [memT]
    cases verdict with
    | ok _ => exact StackReads.four ..
    | error e => exact ((storeLE_changes (n := 1)).read (.single gap.reads)).trans (stored e rfl)
  exact .code path (leave world h ⟨pcT, tlsT, path.direction.trans df, topT, frameT⟩ sizeT keep
    result code next)

/-- The function calls the Schnorr check for the first witness item and
returns its verdict. The execution data holds the annex. -/
theorem keyCheck (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (items : RowsInput H p.readable S base src (row :: rows)) (sigAt : P.sig = row.ptr)
    (lenAt : P.len = word row.bytes.length)
    (site : ProgramSite C fs (programEntry + 1481) u) (status : u.regs 13 = C.err)
    (itemsAt : u.regs 14 = src)
    (h1 : FrameState H S base start programShape C.sp C.rest mine k u.mem
      ((648#64, 1, 0) :: (56#64, 8, C.program) :: checkCells C) [])
    (checked : readLE u.mem (C.sp + 568#64) 1 = 1)
    (present : readLE u.mem (C.sp + 569#64) 1 = if annex.isSome then 1 else 0)
    (digest : ∀ a, annex = some a → argument u.mem (C.sp + 570#64) 32#64 = shaAnnex a)
    (next : ∀ v, ProgramDone p H S base start fs C mine k
      (spendValue (ctx.checkSchnorrSignature annex none row.bytes C.hash))
      (spendStatus (ctx.checkSchnorrSignature annex none row.bytes C.hash)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  -- The arguments of the check.
  have linked1 := world.linked.work fixed.ses h1.work
  obtain ⟨_, trail, -⟩ := h1.trail
  have key := world.program.now trail
  have item := items.now h1.work (i := 0) (by simp)
  simp only [Nat.mul_zero, List.getElem_cons_zero] at item
  rw [show src + word 0 = src from BitVec.add_zero src] at item
  have part : Part (C.sp + 18446744073709502168#64, 49448) S :=
    fixed.stacked (os := [(18446744073709502168#64, 49448)]) (by decide) _ (by simp [spots])
  have go := moves (sp := C.sp) (z := (18446744073709502168#64, 49448)) h1.work part
  obtain ⟨pcU, r1, f1, m1, fsV⟩ := u
  obtain ⟨pc, tls, dfT, r4, r5⟩ := site
  dsimp only at *
  subst pc tls
  have cell1 (v) (mem) := h1.cells v mem
  obtain ⟨-, w, path1, pcW, tlsW, topW, keptW, methodW, r7, r6, r2, a1, r8, r9, keepW, cellsW⟩ :=
    keyArguments (f := f1) (fs := fsV) (checker := C.checker) (len := row.bytes.length) linked1
      fixed.room r4 r5 itemsAt
      (cell1 (40#64, 8, C.checker) (by simp [checkCells, ProgramCall.cells]))
      (cell1 (56#64, 8, C.program) (by simp)) key.read key.first (size ▸ key.last)
      (item.read.head 16 (by decide)) item.first item.last
      (at_.this ▸ (go.range _ _ (spend.checker.head 8 (by decide))).1)
      (at_.this ▸ (go.read (spend.checker.head 8 (by decide))).trans spend.first)
      (go.range _ _ spend.entry).1 ((go.read spend.entry).trans spend.method)
  have h2 := h1.store (rs := []) (os := [(18446744073709551600#64, 16)]) fixed keepW (by simp)
    (by decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide)
  have linked2 := world.linked.work fixed.ses h2.work
  have dfW := path1.direction.trans dfT
  refine .code path1 ?_
  obtain ⟨pcW, r3, f3, m3, fsV⟩ := w
  dsimp only at *
  subst pcW tlsW
  -- The call through the virtual table.
  obtain ⟨-, x, path2, pcX, tlsX, topX, regsX, memX⟩ := keyTransfer (f := f3) (fs := fsV) linked2
    fixed.room topW (by rw [methodW]; decide)
  have keepX : Changes (spots C.sp [(18446744073709551592#64, 8)]) m3 x.mem := by
    rw [memX]
    exact StackReads.spot .refl _ (by decide)
  have h3 := h2.store (rs := []) (os := [(18446744073709551592#64, 8)]) fixed keepX (by simp)
    (by decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide)
  have both := (StackBlock.spots_cover (qs := [(18446744073709551592#64, 24)]) keepW
    (by decide)).trans (StackBlock.spots_cover keepX (by decide))
  have away : ∀ o n, SlotsApart (18446744073709551592#64, 24) (o, n) →
      readLE x.mem (C.sp + o) n = readLE m1 (C.sp + o) n := fun o n gap =>
    both.read (.single (SlotsApart.spots (sp := C.sp) gap).reads)
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cellsW
  have up : ∀ o, SlotsApart (18446744073709551592#64, 8) (o, 8) →
      readLE x.mem (C.sp + o) 8 = readLE m3 (C.sp + o) 8 := fun o gap =>
    keepX.read (.single (SlotsApart.spots (sp := C.sp) gap).reads)
  have asked : Asked C fsV P.sig P.len (programEntry + 1544) x := by
    refine ⟨pcX.trans methodW, tlsX, path2.direction.trans dfW, topX,
      (regsX 7 (by decide)).trans r7, ((regsX 6 (by decide)).trans r6).trans sigAt.symm,
      ((regsX 2 (by decide)).trans r2).trans lenAt.symm, (regsX 1 (by decide)).trans a1,
      (regsX 8 (by decide)).trans r8, (regsX 9 (by decide)).trans r9, ?_⟩
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨by rw [memX]; exact StackReads.eight .., (up _ (by decide)).trans cellsW.1,
      (up _ (by decide)).trans (cellsW.2.trans status)⟩
  have exec : ExecData (user p) CheckSchnorr.block (checkSp C) x.mem P.exec ctx.index ctx.tx.body
      annex none := by
    rw [at_.exec]
    exact execData world ((away _ _ (by decide)).trans checked)
      ((away _ _ (by decide)).trans present)
      (fun a some => (both.argument (.single (SlotsApart.spots (sp := C.sp)
        (r := (18446744073709551592#64, 24)) (s := (570#64, 32)) (by decide)).reads)).trans
          (digest a some))
      ((away _ _ (by decide)).trans (cell1 (648#64, 1, 0) (by simp)))
  have len : P.len.toNat = row.bytes.length := by
    rw [lenAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := item.small; omega)]
  have item3 := items.now h3.work (i := 0) (by simp)
  simp only [List.getElem_cons_zero] at item3
  refine .code path2 (schnorrCall sha cover rep world spend at_ size h3 asked (by decide)
    (by rw [len, sigAt]; exact item.source)
    (by rw [len, sigAt]; exact items.rowAway row (by simp)) exec
    fun v site verdict same value stored keepV => ?_)
  rw [sigAt, lenAt, item3.data] at same
  subst same
  have h4 := (h3.forget (news := checkCells C) (by
      intro v mem
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).store fixed keepV
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_left _ (by simp [ProgramCall.rest]),
      .refl⟩) (by decide) (fun o mem => check_gap o (List.mem_cons_of_mem _ mem)) check_fit
  have kept := calleeSaved_all.mp site.kept
  have r5V : v.regs 5 = C.sp + 720#64 := (kept.2.1.trans (regsX 5 (by decide))).trans
    ((keptW 5 (by decide) (by decide)).trans r5)
  have r13V : v.regs 13 = C.err := ((site.kept 13 (by decide)).trans (regsX 13 (by decide))).trans
    ((keptW 13 (by decide) (by decide)).trans status)
  exact finish world ⟨site.pc, site.top, fun _ _ => rfl, site.tls, site.direction⟩ r5V r13V h4
    value (fun e eq => (stored e eq).trans (number_eq eq)) next

/-- A witness of one item has no annex, so the item is the signature. -/
theorem oneSignature (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (items : RowsInput H p.readable S base src [row]) (sigAt : P.sig = row.ptr)
    (lenAt : P.len = word row.bytes.length)
    (site : ProgramSite C fs (programEntry + 1328) u) (kind : Kind C vec src 1 u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C 1) [])
    (next : ∀ v, ProgramDone p H S base start fs C mine k
      (spendValue (ctx.checkSchnorrSignature none none row.bytes C.hash))
      (spendStatus (ctx.checkSchnorrSignature none none row.bytes C.hash)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have count := h.cells (32#64, 8, word 1) (by simp [startCells])
  have keptOf : ∀ v ∈ (648#64, 1, 0) :: (56#64, 8, C.program) :: checkCells C,
      v ∈ startCells C 1 := by
    simp only [startCells, execCells, checkCells, ProgramCall.building, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false]
    tauto
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, regsT, memT⟩ := oneItem (f := f) (fs := fsV) linked fixed.room
    frame count kind.bytes
  have keep : Changes (spots C.sp [(568#64, 2)]) m t.mem := by
    rw [memT]
    exact StackReads.spot (StackReads.spot .refl _ (by decide)) _ (by decide)
  have h1 := (h.forget keptOf).store (rs := []) (os := [(568#64, 2)]) fixed keep (by simp)
    (by decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide)
  refine .code path (keyCheck (annex := none) sha cover rep world spend at_ size items sigAt lenAt
    ⟨pcT, tlsT, path.direction.trans df, (regsT 4 (by decide)).trans top,
      (regsT 5 (by decide)).trans frame⟩ ((regsT 13 (by decide)).trans kind.status)
    ((regsT 14 (by decide)).trans kind.items) h1 ?_ ?_ (by simp) next)
  · rw [memT]; exact StackReads.one ..
  · rw [memT]
    refine ((storeLE_changes (n := 1)).read (.single ?_)).trans (StackReads.one ..)
    exact Btcd.RiscV.DisjointRead.atOffsets C.sp (by decide)

end BtcLean.Impl.ISA.X86.CoreTaproot

import BtcLean.Impl.ISA.Core.SchnorrStatus
import BtcLean.Impl.ISA.RV64.CoreTaprootKeyCode
import BtcLean.Impl.ISA.RV64.CoreTaprootSchnorr
import BtcLean.Impl.ISA.RV64.CoreTaprootStart

/-!
  # The Taproot key path in RV64 VerifyWitnessProgram

  The witness has one item left once the annex is taken off, and the item is
  a signature for the output key.

  Checked claims:
  * With the annex in the execution data the function returns the verdict of
    the reference Schnorr check and sets the matching status.
  * One witness item alone has no annex and follows the same path.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core (SchnorrPlaces)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (CheckContext SpendError)
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.Bip341 (ExecData)
open Core.SchnorrVerdict (number_eq)
open Core.SecpParse (Faithful)
open CoreEval (Regs)
open CoreScriptHash (VerifySite keepRegs)
open CoreSpend hiding Linked
open CoreWitness
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src : Word} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k : Nat} {row : BtcLean.Impl.ISA.Core.StackRow}
  {rows : List BtcLean.Impl.ISA.Core.StackRow} {u : State}
  {post : State → Prop} {annex : Option (List UInt8)}
  {ctx : CheckContext} {input : TxIn} {out : TxOut}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The local variables at the key call: the size field of the empty script,
the unset output cache and those that never change. -/
def keyCells (C : ProgramCall) : List (Word × Nat × Word) :=
  (176#64, 8, 0) :: (672#64, 1, 0) :: C.cells

/-- The execution data for the key path. -/
private theorem execData (world : ProgramSetting p H lib S base start C) {m : Memory} {i : Nat}
    {body : TxBody} (checked : readLE m (C.sp + 592#64) 1 = 1)
    (present : readLE m (C.sp + 593#64) 1 = if annex.isSome then 1 else 0)
    (digest : ∀ a, annex = some a → argument m (C.sp + 594#64) 32#64 = shaAnnex a)
    (unset : readLE m (C.sp + 672#64) 1 = 0) :
    ExecData p.readable CheckSchnorr.block (checkSp C) m (C.sp + 552#64) i body annex none := by
  have room := world.fixed.room
  refine ⟨⟨room.span _ _ (by decide), ?_⟩, room.even _ 8 ⟨by decide, by decide⟩, ?_, ?_,
    fun a some => ?_, fun _ => .inl ?_, by simp⟩
  · unfold StackBlock.Away
    rw [checkSp, BitVec.add_assoc]
    exact Btcd.RiscV.DisjointRead.atOffsets C.sp (by decide)
  · rw [BitVec.add_assoc]; exact checked
  · rw [BitVec.add_assoc]; exact present
  · rw [BitVec.add_assoc]; exact digest a some
  · rw [BitVec.add_assoc]; exact unset

/-- The marks of the annex are apart from the cells at the key call. -/
private theorem mark_gap : ∀ o ∈ markSlots, ∀ z ∈ cellSlots (keyCells C), SlotsApart o z := by
  simp only [markSlots, keyCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The cells at the key call lie in the frame. -/
private theorem key_fit : programShape.Fits (cellSlots (keyCells C)) := by
  simp only [keyCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The function calls the Schnorr check for the first witness item and
returns its verdict. The execution data holds the annex. -/
theorem keyCheck (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (items : RowsInput H p.readable S base src (row :: rows)) (sigAt : P.sig = row.ptr)
    (lenAt : P.len = word row.bytes.length)
    (site : VerifySite (C.marking vec src 1) (programEntry + 1014) u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (keyCells C) [])
    (checked : readLE u.mem (C.sp + 592#64) 1 = 1)
    (present : readLE u.mem (C.sp + 593#64) 1 = if annex.isSome then 1 else 0)
    (digest : ∀ a, annex = some a → argument u.mem (C.sp + 594#64) 32#64 = shaAnnex a)
    (next : ∀ v, ProgramDone p H S base start C mine k
      (spendValue (ctx.checkSchnorrSignature annex none row.bytes C.hash))
      (spendStatus (ctx.checkSchnorrSignature annex none row.bytes C.hash)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have key := world.program.now trail
  have item := items.now h.work (i := 0) (by simp)
  simp only [Nat.mul_zero, List.getElem_cons_zero] at item
  rw [show src + word 0 = src from BitVec.add_zero src] at item
  have blockFit : programShape.Fits [(18446744073709502000#64, 49616)] := by decide
  have part : Part (C.sp + 18446744073709502000#64, 49616) S :=
    fixed.stacked blockFit _ (by simp [spots])
  have work : HeapWork H S base u.mem mine k := by simpa using h.work
  have go := moves (p := p) (sp := C.sp) (z := (18446744073709502000#64, 49616)) work part
  have frame := fixed.frame.inside
  have srcAway := ((items.away.mono_right (.head (k := 16) (by simp; omega))).mono frame).reads
  have keyAway := (key.clear _ List.mem_cons_self).reads
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, r1, r10, r11, r12, r13, r14, r15, r16, r17, regs, keep⟩ :=
    keyCall (sig := row.ptr) (l := row.bytes.length) linked fixed.room hold
      (h.cells (8#64, 8, C.checker) (by simp [keyCells, ProgramCall.cells]))
      (by simpa using item.read.field 0 16 (by decide)) item.even srcAway item.first item.last
      key.read key.even
      keyAway key.first (size ▸ key.last)
      ⟨at_.this ▸ spend.checkerEven, at_.this ▸ (go.range _ _ (spend.checker.head 8
        (by decide))).1⟩
      (at_.this ▸ (go.read (spend.checker.head 8 (by decide))).trans spend.first)
      ⟨spend.entryEven, (go.range _ _ spend.entry).1⟩ ((go.read spend.entry).trans spend.method)
  have keyGap : ∀ o ∈ keySlots, ∀ z ∈ cellSlots (keyCells C), SlotsApart o z := by
    simp only [keyCells, keySlots, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h2 := h.store (rs := []) (os := keySlots) fixed (by simpa using keep) (by simp)
    (by decide) keyGap key_fit
  have away {o : Word} {n : Nat} (gap : SlotsApart (56#64, 8) (o, n)) :
      readLE t.mem (C.sp + o) n = readLE m (C.sp + o) n :=
    keep.read (.single (SlotsApart.spots (sp := C.sp) gap).reads)
  have top : t.regs 2 = C.sp := regs (2, C.sp) (by simp [ProgramCall.marking,
    ProgramCall.ground, ProgramCall.live])
  have asked : Asked C P t := ⟨by rw [pcT]; decide, top, r1,
    r10.trans at_.this.symm, r11.trans sigAt.symm, r12.trans lenAt.symm, r13.trans at_.key.symm,
    r14, r15, r16.trans at_.exec.symm, r17.trans at_.err.symm⟩
  have exec : ExecData p.readable CheckSchnorr.block (checkSp C) t.mem P.exec ctx.index
      ctx.tx.body annex none := by
    rw [at_.exec]
    exact execData world ((away (by decide)).trans checked) ((away (by decide)).trans present)
      (fun a some => (keep.argument (.single (SlotsApart.spots (sp := C.sp)
        (r := (56#64, 8)) (s := (594#64, 32)) (by decide)).reads)).trans (digest a some))
      ((away (by decide)).trans (h.cells (672#64, 1, 0) (by simp [keyCells])))
  have len : P.len.toNat = row.bytes.length := by
    rw [lenAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := item.small; omega)]
  have item2 := items.now h2.work (i := 0) (by simp)
  simp only [Nat.mul_zero, List.getElem_cons_zero] at item2
  refine .code path (schnorrCall sha cover rep world spend at_ size h2 asked
    (by rw [len, sigAt]; exact item.source)
    (by rw [len, sigAt]; exact items.rowAway row (by simp))
    (by rw [len, sigAt]; exact fun i lt => h2.work.old (items.rowOwned row (by simp) i lt)) exec
    fun v pcV topV kept verdict same value stored keepV => ?_)
  rw [sigAt, lenAt, item2.data] at same
  subst same
  generalize eq : ctx.checkSchnorrSignature annex none row.bytes C.hash = verdict at *
  have checkGap : ∀ o ∈ checkSlots, ∀ z ∈ cellSlots ((176#64, 8, 0) :: C.cells),
      SlotsApart o z := by
    simp only [checkSlots, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have checkFit : programShape.Fits (cellSlots ((176#64, 8, 0) :: C.cells)) := by
    simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h3 := (h2.forget (news := (176#64, 8, 0) :: C.cells) (by
      intro v mem
      simp only [keyCells, List.mem_cons] at mem ⊢
      tauto)).quiet fixed keepV
    (List.forall_mem_singleton.mpr ⟨_, by simp [ProgramCall.rest], .refl⟩) (by decide) checkGap
      checkFit
  have zero : readLE v.mem (C.sp + 152#64 + 24#64) 8 = 0 := by
    rw [BitVec.add_assoc]
    exact h3.cells (176#64, 8, 0) List.mem_cons_self
  have script := emptyScript zero
  have field : readLE v.mem (C.sp + 180#64) 4 = 0 := by
    rcases script.form with ⟨-, -, -, f⟩ | ⟨bad, -⟩
    · rw [BitVec.add_assoc] at f; exact f
    · exact absurd bad (by decide)
  have linked := world.linked.work fixed.ses h3.work
  obtain ⟨pcV', rv, mv⟩ := v
  dsimp only at *
  subst pcV
  obtain ⟨w, path, pcW, regsW, r14W, memW⟩ := keyResume linked fixed.room
    (keepRegs regs fun x mem => (markingOwn x mem).elim (kept _) fun eq => by
      rw [eq, topV, top])
    verdict.isOk value field world.errSome world.stored
  have h4 := h3.forget (news := C.cells) fun x mem => List.mem_cons_of_mem _ mem
  have status : readLE w.mem C.err 4 = spendStatus verdict := by
    rw [memW]
    cases verdict with
    | ok _ => exact status_read (by decide)
    | error e => exact (stored e rfl).trans (number_eq eq)
  have valueEq : (if verdict.isOk then 1 else 0 : Word) = spendValue verdict := by
    cases verdict <;> rfl
  rw [valueEq] at regsW
  refine .code path (programRelease world ⟨pcW, regsW⟩ (data := C.sp + 152#64) (cap := 0)
    (bytes := []) (r14W.trans rfl) ?_ ?_ status next)
  · rw [memW]
    split
    · have gap := (fixed.apart _ (by simp [ProgramCall.rest] : (C.err, 4) ∈ C.rest)).mono
        (programShape.slots (sp := C.sp) (os := [(152#64, 32)]) (by decide) (C.sp + 152#64, 32)
          (by simp [spots]))
      exact script.after storeLE_changes (.single gap.symm.reads)
        fun _ _ _ lt => absurd lt (Nat.not_lt_zero _)
    · exact script
  · rw [memW]
    split
    · exact storeStatus world h4 rfl
    · exact h4

/-- A witness of one item has no annex, so the item is the signature. -/
theorem oneSignature (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (items : RowsInput H p.readable S base src [row]) (sigAt : P.sig = row.ptr)
    (lenAt : P.len = word row.bytes.length)
    (site : VerifySite (C.tap vec src 1) (programEntry + 870) u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (next : ∀ v, ProgramDone p H S base start C mine k
      (spendValue (ctx.checkSchnorrSignature none none row.bytes C.hash))
      (spendStatus (ctx.checkSchnorrSignature none none row.bytes C.hash)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have h0 := h.forget (news := keyCells C) fun v mem => by
    simp only [keyCells, startCells, execCells, List.mem_cons, List.cons_append,
      List.nil_append] at mem ⊢
    tauto
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regsT, r14, memT⟩ := oneItem linked hold
  refine .code path ?_
  obtain ⟨pcT', rt, mt⟩ := t
  dsimp only at *
  subst pcT memT
  obtain ⟨w, path, pcW, regsW, keep, checked, present⟩ := marks linked fixed.room regsT false
    (by simpa using r14) (by decide)
  have h1 := h0.store (rs := []) (os := markSlots) fixed (by simpa using keep) (by simp)
    (by decide) mark_gap key_fit
  refine .code path (keyCheck (annex := none) sha cover rep world spend at_ size items sigAt
    lenAt ⟨by simpa using pcW, regsW⟩ h1 checked (by simpa using present) (by simp) next)

end BtcLean.Impl.ISA.RV64.CoreTaproot

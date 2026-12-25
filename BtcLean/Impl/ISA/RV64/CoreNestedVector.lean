import BtcLean.Impl.ISA.RV64.CoreNestedFound

/-!
  # A copy of the redeem script on RV64

  VerifyScript copies the redeem script into a vector, because the push takes
  a vector.

  Checked claims:
  * The block of the vector holds the bytes of the redeem script.
  * The object for the push is an empty script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' dst new cp : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k pl version cap cap' : Nat} {rows rows' : List StackRow}
  {code program : List UInt8} {u : State} {post : State → Prop}

/-- Between two steps of the copy. The redeem script is at `x`. -/
private structure Copying (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (new out : Word) (cap : Nat) (rows : List StackRow)
    (out' : Word) (cap' : Nat) (rows' : List StackRow) (temp : List (Word × Nat)) (x : Word)
    (vals : List (Word × Nat × Word)) (pc : Word) (v : State) : Prop where
  /-- The registers. -/
  site : VerifySite (R.nesting out' rows'.length cap') pc v
  /-- The redeem script. -/
  redeem : ShaReply.argument v.mem x (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument v.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp

/-- The variables before the block of the vector is there. -/
private abbrev askedCells (dst : Word) (l : Nat) : List (Word × Nat × Word) :=
  (208#64, 8, 0) :: spanCells dst l

/-- They lie above the scratch space. -/
private theorem askedAbove {l : Nat} :
    Above (askedCells dst l ++ nestCells R dst l version new pl) :=
  nestAbove [(208#64, 8), (8#64, 8), (16#64, 8), (24#64, 8)] rfl (by decide)

/-- The function clears the object, finds the bounds of the redeem script and
asks for a block. -/
private theorem askVector (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem ((8#64, 8, R.sp + 152#64) ::
      nestCells R dst code.length version new program.length) out cap rows out' cap' rows'
      ((new, program.length) :: heldBlocks dst code.length))
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1654) u)
    (value : u.regs 10 = 1) (held : HeldScript u.mem R dst code) (some : code.length ≠ 0)
    (small : program.length ≤ 520)
    (bytes : ShaReply.argument u.mem new (word program.length) = program) :
    ∃ c, CheckedTrace p u c ∧ c.regs 1 = verifyEntry + 1718 ∧ c.regs 25 = dst ∧
      c.regs 10 = word code.length ∧
      Copying p H S base start R mine k code program new out cap rows out' cap' rows'
        ((new, program.length) :: heldBlocks dst code.length) dst (askedCells dst code.length ++
          nestCells R dst code.length version new program.length) (HeapService.new).base c := by
  have short := held.small
  have place := heldTemp (temp := (new, program.length) :: heldBlocks dst code.length) held.short
    fun b mem => List.mem_cons_of_mem _ mem
  have redeem := held.bytes
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1654 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, link, regs, from_, count, keep, cells⟩ := nestedStart
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold value short (by omega)
    (h.cells (180#64, 4, heldSize code.length) (by simp [nestCells]))
    (h.cells (8#64, 8, R.sp + 152#64) List.mem_cons_self) held.short
    (fun long => h.cells (152#64, 8, dst) (by simp [nestCells, long]))
  exact ⟨t, path, link, from_, count, ⟨pc, regs⟩,
    (h.bytesStored fixed place (by omega) keep (by decide) (by decide)).trans redeem,
    (h.bytesStored fixed (.inr List.mem_cons_self) (by omega) keep (by decide)
      (by decide)).trans bytes,
    h.turn (extra := []) fixed keep [] rfl (fun v mem => List.mem_cons_of_mem _ mem) (by decide)
      (by decide) cells⟩

/-- The variables during the copy. -/
private abbrev loopCells (cp : Word) (l : Nat) : List (Word × Nat × Word) :=
  [(128#64, 8, cp), (144#64, 8, cp + word l), (208#64, 8, 0)]

/-- They lie above the scratch space. -/
private theorem loopAbove {l : Nat} :
    Above (loopCells cp l ++ nestCells R dst l version new pl) :=
  nestAbove [(128#64, 8), (144#64, 8), (208#64, 8)] rfl (by decide)

/-- The vector gets its block, and the bytes are copied. -/
private theorem fillVector (fixed : VerifyFixed p H lib S base start R)
    (h : Copying p H S base start R mine k code program new out cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) dst
      (askedCells dst code.length ++ nestCells R dst code.length version new program.length)
      (verifyEntry + 1718) u) (at_ : u.regs 10 = cp) (from_ : u.regs 25 = dst)
    (some : code.length ≠ 0) (short : code.length ≤ 520) (small : program.length ≤ 520)
    (place : code.length ≤ 28 → dst = R.sp + 152#64) :
    ∃ t, CheckedTrace p u t ∧ t.regs 15 = cp + word code.length ∧
      Copying p H S base start R mine k code program new out cap rows out' cap' rows'
        ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) cp
        (loopCells cp code.length ++ nestCells R dst code.length version new program.length)
        (verifyEntry + 1754) t := by
  have place1 := heldTemp (temp := (cp, code.length) :: (new, program.length) ::
    heldBlocks dst code.length) place fun b mem => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ mem)
  have place2 : Part (new, program.length) (R.sp + 152#64, 28) ∨ (new, program.length) ∈
      (cp, code.length) :: (new, program.length) :: heldBlocks dst code.length :=
    .inr (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨site, redeem, bytes, h⟩ := h
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1718 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, t25, t15, t14, keep, cells⟩ := nestedGranted
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold at_ from_ short
    (by omega) (fun v mem => h.cells v (by simp [mem]))
  have h1 := h.turn (extra := [(208#64, 8, 0)]) fixed keep [(208#64, 8)] rfl
    (fun v mem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto) (by decide) (by decide) cells
  have redeem1 := (h.bytesStored fixed place1 (by omega) keep (by decide) (by decide)).trans redeem
  have bytes1 := (h.bytesStored fixed place2 (by omega) keep (by decide) (by decide)).trans bytes
  obtain ⟨pcU, g, m1⟩ := t
  dsimp only at *
  subst pc
  have own : (cp, code.length) ∈ verifyBlocks out cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) :=
    List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have away : Apart (cp, code.length) (dst, code.length) := by
    rcases heldPlace place with part | mem
    · exact ((h1.away (fixed.slot 152#64 28 (by decide)) _ own).mono part).symm
    · exact h1.firstApart (List.mem_cons_of_mem _ mem)
  obtain ⟨w, path2, pc, regsW, w15, copied⟩ := nestedCopy (fixed.linked.work fixed.ses h1.work)
    regs t25 t15 t14 (by omega) short
    (fixed.ses.readable h1.work (r := (dst, code.length)) (by
      obtain ⟨q, mem, part⟩ := heldInside (out := out) (cap := cap) (rows := rows) (out' := out')
        (cap' := cap') (rows' := rows') (mine := mine) fixed place
      refine ⟨q, ?_, part⟩
      simp only [verifyBlocks, List.mem_cons, List.mem_append] at mem ⊢
      tauto))
    (fixed.ses.writable h1.work (r := (cp, code.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ own), .refl⟩) away.reads
  refine ⟨w, path.trans path2, w15, ⟨pc, regsW⟩, (copied.argument (by omega)).trans redeem1, ?_,
    h1.filled fixed loopAbove List.mem_cons_self copied.changes⟩
  exact (h1.bytes (rs := [(cp, code.length)]) (os := []) fixed place2 (by omega)
    (.changes (by simpa [spots] using copied.changes) (by simpa [spots] using h1.state.owned own))
    (List.forall_mem_singleton.mpr (h1.firstApart List.mem_cons_self)) (by simp)
    (by simp)).trans bytes1

/-- The variables at the push. -/
abbrev pushedCells (cp : Word) (l : Nat) : List (Word × Nat × Word) :=
  [(136#64, 8, cp + word l), (128#64, 8, cp), (144#64, 8, cp + word l), (208#64, 8, 0)]

/-- The state at the call of the push. The vector is in the frame and its block
`cp` holds the redeem script. -/
structure Pushing (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (dst new : Word) (version : Nat) (out : Word) (cap : Nat)
    (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow) (cp : Word)
    (c : State) : Prop where
  /-- The registers. -/
  site : VerifySite (R.nesting out' rows'.length cap') push c
  /-- The return address. -/
  link : c.regs 1 = verifyEntry + 1772
  /-- The register that keeps the vector. -/
  keep : c.regs 25 = R.sp + 128#64
  /-- The object. -/
  object : c.regs 10 = R.sp + 184#64
  /-- The vector. -/
  vector : c.regs 11 = R.sp + 128#64
  /-- The block is not null. -/
  some : cp ≠ 0
  /-- It holds the redeem script. -/
  redeem : ShaReply.argument c.mem cp (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument c.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k c.mem (pushedCells cp code.length ++
    nestCells R dst code.length version new program.length) out cap rows out' cap' rows'
    ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length)

/-- The push is called. -/
private theorem pushVectorCall (fixed : VerifyFixed p H lib S base start R)
    (h : Copying p H S base start R mine k code program new out cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) cp
      (loopCells cp code.length ++ nestCells R dst code.length version new program.length)
      (verifyEntry + 1754) u) (stop : u.regs 15 = cp + word code.length) (some : cp ≠ 0)
    (short : code.length ≤ 520) (small : program.length ≤ 520) :
    ∃ c, CheckedTrace p u c ∧ Pushing p H S base start R mine k code program dst new
      version out cap rows out' cap' rows' cp c := by
  obtain ⟨site, redeem, bytes, h⟩ := h
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1754 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨c, path, pc, link, regs, c25, c10, c11, same⟩ := nestedPush
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold stop
  have keep : Changes (spots R.sp [(136#64, 8)]) m c.mem := same ▸ storeLE_changes
  have h1 := h.put fixed 136#64 8 (fun m a => X86.StackReads.eight ..) (w := cp + word code.length)
    (by decide) (by decide) fun z mem => (show ∀ z ∈ [((128#64 : Word), 8), (144#64, 8),
      (208#64, 8)] ++ nestSlots, SlotsApart (136#64, 8) z by decide) z
        (nestMore (extra := loopCells cp code.length) rfl z mem)
  rw [← same] at h1
  exact ⟨c, path, ⟨pc, regs⟩, link, c25, c10, c11, some,
    (h.bytesStored fixed (.inr List.mem_cons_self) (by omega) keep (by decide)
      (by decide)).trans redeem,
    (h.bytesStored fixed (.inr (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega) keep
      (by decide) (by decide)).trans bytes, h1⟩

/-- The vector is filled. The push is called next. -/
theorem nestedVector (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine (k + 1) u.mem ((8#64, 8, R.sp + 152#64) ::
      nestCells R dst code.length version new program.length) out cap rows out' cap' rows'
      ((new, program.length) :: heldBlocks dst code.length))
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1654) u)
    (value : u.regs 10 = 1) (held : HeldScript u.mem R dst code) (some : code.length ≠ 0)
    (small : program.length ≤ 520)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (next : ∀ c cp, Pushing p H S base start R mine k code program dst new version out cap rows
      out' cap' rows' cp c → Served p lib post c) : Served p lib post u := by
  have short := held.small
  obtain ⟨c, path, link, from_, count, asked⟩ := askVector fixed h site value held some small bytes
  have regs := asked.site.regs
  refine .code path (asked.stage.create fixed askedAbove
    ⟨asked.site.pc, rfl, link, (nestedRegs regs).1, fun _ _ => rfl⟩ (by decide) count (by omega)
    (by unfold heapLimit; omega) fun v back nonzero keep h1 => ?_)
  have place := heldTemp (temp := (new, program.length) :: heldBlocks dst code.length) held.short
    fun b mem => List.mem_cons_of_mem _ mem
  have redeem1 := (asked.stage.bytes (rs := []) (os := scratchSlots) fixed place (by omega) keep
    (by simp) (by decide) (by decide)).trans asked.redeem
  have bytes1 := (asked.stage.bytes (rs := []) (os := scratchSlots) fixed
    (.inr List.mem_cons_self) (by omega) keep (by simp) (by decide) (by decide)).trans asked.bytes
  obtain ⟨w, path2, stop, copying⟩ := fillVector fixed
    ⟨⟨back.pc, backRegs regs back nestedOwn⟩, redeem1, bytes1, h1⟩ rfl
    ((back.kept 25 (by simp [CoreSha.saved])).trans from_) some short small held.short
  obtain ⟨x, path3, pushing⟩ := pushVectorCall fixed copying stop nonzero short small
  exact .code (path2.trans path3) (next x _ pushing)

end BtcLean.Impl.ISA.RV64.CoreScriptHash

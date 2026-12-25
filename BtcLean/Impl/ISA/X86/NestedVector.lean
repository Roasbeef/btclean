import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.NestedFound

/-!
  # A copy of the redeem script on x86-64

  VerifyScript copies the redeem script into a vector, because the push takes
  a vector.

  Checked claims:
  * The block of the vector holds the bytes of the redeem script.
  * The object for the push is an empty script.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out stop out' dst new keep : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k pl version cap cap' : Nat} {rows rows' : List StackRow}
  {code program : List UInt8} {u : State} {post : State → Prop}

/-- The variables before the block of the vector is there. -/
private abbrev askedCells (R : VerifyCall) (dst keep : Word) (l : Nat) :
    List (Word × Nat × Word) :=
  [(8#64, 8, word l), (24#64, 8, dst + word l), (32#64, 8, dst), (0#64, 8, R.sp + 272#64),
    (300#64, 4, 0), (56#64, 8, keep)]

/-- They lie above the scratch space. -/
private theorem askedAbove {l pl : Nat} {a : Word} : Above (askedCells R dst keep l ++
    nestCells R dst l version new pl a cap') :=
  nestAbove [(8#64, 8), (24#64, 8), (32#64, 8), (0#64, 8), (300#64, 4), (56#64, 8)] rfl (by decide)

/-- The state at the call of operator new. -/
private structure Asked (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (dst new : Word) (version : Nat) (keep out stop : Word)
    (cap : Nat) (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow)
    (heap : Memory) (c : State) : Prop where
  /-- The call. -/
  call : Calling R.sp fs c.regs heap (HeapService.new).base (verifyEntry + 3107) c
  /-- The direction flag is clear. -/
  direction : c.directionFlag = false
  /-- The size. -/
  count : c.regs 7 = word code.length
  /-- The registers after it. -/
  after : ∀ v, CallSite R.sp fs c.regs (verifyEntry + 3107) v →
    NestedSite fs R out stop out' (verifyEntry + 3107) v
  /-- The redeem script. -/
  redeem : ShaReply.argument c.mem dst (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument c.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k c.mem (askedCells R dst keep code.length ++
    nestCells R dst code.length version new program.length out' cap') out cap rows out' cap' rows'
    ((new, program.length) :: heldBlocks dst code.length)

/-- The slots that these steps change do not hold a script. -/
private theorem askGap : ∀ o ∈ [((0#64 : Word), 8), (272#64, 32), (24#64, 16), (8#64, 8),
    (208#64, 24), (18446744073709551608#64, 8)], SlotsApart o (240#64, 28) := by decide

/-- The function clears the object, finds the bounds of the redeem script and
asks for a block. -/
private theorem askVector (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem ((24#64, 8, R.sp + 240#64) ::
      (56#64, 8, keep) :: nestCells R dst code.length version new program.length out' cap') out cap
      rows out' cap' rows' ((new, program.length) :: heldBlocks dst code.length))
    (site : NestedSite fs R out stop out' (verifyEntry + 2953) u) (value : u.regs 0 = 1)
    (held : HeldScript u.mem R dst code) (some : code.length ≠ 0) (small : program.length ≤ 520)
    (bytes : ShaReply.argument u.mem new (word program.length) = program) :
    ∃ c heap, CheckedTrace p u c ∧ Asked p H S base start fs R mine k code program dst new version
      keep out stop cap rows out' cap' rows' heap c := by
  have room := fixed.frame.room fixed.ses (by decide)
  have short := held.small
  have place := heldTemp (temp := (new, program.length) :: heldBlocks dst code.length) held.short
    fun b mem => List.mem_cons_of_mem _ mem
  have place' : Part (new, program.length) (R.sp + 240#64, 28) ∨
      (new, program.length) ∈ (new, program.length) :: heldBlocks dst code.length :=
    .inr List.mem_cons_self
  have redeem := held.bytes
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 2953 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h redeem bytes value
  subst at_ at'
  obtain ⟨-, t, path, pcT, tlsT, kept, t2, keep1, c0, script⟩ := nestedClear (f := f)
    (l := code.length) (fixed.linked.work fixed.ses h.work) room site.frame value site.direction
    short (h.cells (268#64, 4, heldSize code.length) (by simp [nestCells]))
  have site1 := site.step path pcT tlsT kept
  have h1 := h.turn (extra := [(24#64, 8, R.sp + 240#64), (56#64, 8, keep)])
    (news := [(0#64, 8, R.sp + 272#64), (300#64, 4, 0)]) fixed keep1 [(24#64, 8), (56#64, 8)] rfl
    (fun _ mem => mem) (by decide) (by decide) (by
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      have := script.field
      rw [BitVec.add_assoc] at this
      exact ⟨by simpa using c0, this⟩)
  have redeem1 := (h.bytesStored fixed place (by omega) keep1 (by decide) (by decide)).trans redeem
  have bytes1 := (h.bytesStored fixed place' (by omega) keep1 (by decide) (by decide)).trans bytes
  obtain ⟨pcU, g, f', m', fs'⟩ := t
  dsimp only at pcT tlsT h1 redeem1 bytes1 t2
  subst pcT tlsT
  obtain ⟨-, t, path2, pcT, tlsT, kept, keep2, cells⟩ := nestedBounds (f := f') (dst := dst)
    (l := code.length) (fixed.linked.work fixed.ses h1.work) room site1.frame t2 short held.short
    (h1.cells (24#64, 8, R.sp + 240#64) (by simp)) (fun long => h1.cells (240#64, 8, dst)
      (by simp [nestCells, long]))
  have site2 := site1.step path2 pcT tlsT kept
  have h2 := h1.turn (extra := [(0#64, 8, R.sp + 272#64), (300#64, 4, 0), (56#64, 8, keep)])
    fixed keep2 [(0#64, 8), (300#64, 4), (56#64, 8)] rfl
    (fun v mem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto) (by decide) (by decide) cells
  have redeem2 := (h1.bytesStored fixed place (by omega) keep2 (by decide)
    (by decide)).trans redeem1
  have bytes2 := (h1.bytesStored fixed place' (by omega) keep2 (by decide)
    (by decide)).trans bytes1
  obtain ⟨pcU, g2, f2, m2, fs2⟩ := t
  dsimp only at pcT tlsT h2 redeem2 bytes2
  subst pcT tlsT
  obtain ⟨-, c, path3, heap, keep3, cells, call, c7⟩ := nestedAsk (f := f2) (a := dst)
    (l := code.length) (fixed.linked.work fixed.ses h2.work) room site2.top site2.frame short some
    (fun v mem => h2.cells v (List.mem_append_left _ mem))
  have h3 := h2.turn (extra := [(24#64, 8, dst + word code.length), (32#64, 8, dst),
    (0#64, 8, R.sp + 272#64), (300#64, 4, 0), (56#64, 8, keep)]) fixed keep3
    [(24#64, 8), (32#64, 8), (0#64, 8), (300#64, 4), (56#64, 8)] rfl (fun v mem => mem)
    (by decide) (by decide) cells
  have redeem3 := (h2.bytesStored fixed place (by omega) keep3 (by decide)
    (by decide)).trans redeem2
  have bytes3 := (h2.bytesStored fixed place' (by omega) keep3 (by decide)
    (by decide)).trans bytes2
  have h4 := h3.link fixed askedAbove call
  refine ⟨c, heap, path.trans (path2.trans path3), { call with kept := fun _ _ => rfl },
    path3.direction.trans site2.direction, c7, fun v back => ?_,
    (h3.bytesStored fixed place (by omega) (linkChanges call) (by decide) (by decide)).trans
      redeem3,
    (h3.bytesStored fixed place' (by omega) (linkChanges call) (by decide) (by decide)).trans
      bytes3, h4⟩
  exact site2.returned { back with kept := fun j mem => (back.kept j mem).trans (call.kept j mem) }

/-- The variables at the push. -/
abbrev pushedCells (R : VerifyCall) (keep cp : Word) (l : Nat) : List (Word × Nat × Word) :=
  [(32#64, 8, R.sp + 208#64), (56#64, 8, keep), (216#64, 8, cp + word l), (208#64, 8, cp),
    (224#64, 8, cp + word l), (0#64, 8, R.sp + 272#64), (300#64, 4, 0)]

/-- The state at the call of the push. The vector is in the frame and its block
`cp` holds the redeem script. -/
structure Pushing (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (dst new : Word) (version : Nat) (keep out stop : Word)
    (cap : Nat) (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow)
    (cp : Word) (heap : Memory) (c : State) : Prop where
  /-- The call. -/
  call : Calling R.sp fs c.regs heap push (verifyEntry + 3225) c
  /-- The direction flag is clear. -/
  direction : c.directionFlag = false
  /-- The object. -/
  object : c.regs 7 = R.sp + 272#64
  /-- The vector. -/
  vector : c.regs 6 = R.sp + 208#64
  /-- The registers after it. -/
  after : ∀ v, CallSite R.sp fs c.regs (verifyEntry + 3225) v →
    NestedSite fs R out stop out' (verifyEntry + 3225) v
  /-- The block is not null. -/
  some : cp ≠ 0
  /-- It holds the redeem script. -/
  redeem : ShaReply.argument c.mem cp (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument c.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k c.mem (pushedCells R keep cp code.length ++
    nestCells R dst code.length version new program.length out' cap') out cap rows out' cap' rows'
    ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length)

/-- Between two steps of the copy. The redeem script is at `x`. -/
private structure Copying (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (new out stop : Word) (cap : Nat) (rows : List StackRow)
    (out' : Word) (cap' : Nat) (rows' : List StackRow) (temp : List (Word × Nat)) (x : Word)
    (vals : List (Word × Nat × Word)) (pc : Word) (v : State) : Prop where
  /-- The registers. -/
  site : NestedSite fs R out stop out' pc v
  /-- The redeem script. -/
  redeem : ShaReply.argument v.mem x (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument v.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp

variable {cp : Word}

/-- The variables during the copy. -/
private abbrev loopCells (R : VerifyCall) (dst keep cp : Word) (l : Nat) :
    List (Word × Nat × Word) :=
  [(208#64, 8, cp), (224#64, 8, cp + word l), (32#64, 8, dst), (0#64, 8, R.sp + 272#64),
    (300#64, 4, 0), (56#64, 8, keep)]

/-- They lie above the scratch space. -/
private theorem loopAbove {l pl : Nat} {a : Word} : Above (loopCells R dst keep cp l ++
    nestCells R dst l version new pl a cap') :=
  nestAbove [(208#64, 8), (224#64, 8), (32#64, 8), (0#64, 8), (300#64, 4), (56#64, 8)] rfl
    (by decide)

/-- The vector gets its block. -/
private theorem grantVector (fixed : VerifyFixed p H lib S base start fs R)
    (h : Copying p H S base start fs R mine k code program new out stop cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) dst
      (askedCells R dst keep code.length ++ nestCells R dst code.length version new
        program.length out' cap') (verifyEntry + 3107) u) (at_ : u.regs 0 = cp)
    (some : code.length ≠ 0) (short : code.length ≤ 520) (small : program.length ≤ 520)
    (place : code.length ≤ 28 → dst = R.sp + 240#64) :
    ∃ t, CheckedTrace p u t ∧ t.regs 0 = cp ∧ t.regs 1 = 0 ∧ t.regs 2 = word code.length ∧
      t.regs 7 = dst ∧ t.regs 10 = keep ∧
      Copying p H S base start fs R mine k code program new out stop cap rows out' cap' rows'
        ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) dst
        (loopCells R dst keep cp code.length ++ nestCells R dst code.length version new
          program.length out' cap') (verifyEntry + 3162) t := by
  have room := fixed.frame.room fixed.ses (by decide)
  have place1 := heldTemp (temp := (cp, code.length) :: (new, program.length) ::
    heldBlocks dst code.length) place fun b mem => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ mem)
  have place2 : Part (new, program.length) (R.sp + 240#64, 28) ∨ (new, program.length) ∈
      (cp, code.length) :: (new, program.length) :: heldBlocks dst code.length :=
    .inr (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨site, redeem, bytes, h⟩ := h
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have atPc : pc = verifyEntry + 3107 := site.pc
  have atFs : fsU = fs := site.tls
  dsimp only at h redeem bytes at_
  subst atPc atFs
  obtain ⟨-, t, path, pcT, tlsT, kept, t0, t1, t2, t7, t10, keep1, cells⟩ := nestedGranted
    (f := f) (a := dst) (keep := keep) (fixed.linked.work fixed.ses h.work) room site.frame at_
    short some (fun v mem => h.cells v (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto))
  refine ⟨t, path, t0, t1, t2, t7, t10, site.step path pcT tlsT kept,
    (h.bytesStored fixed place1 (by omega) keep1 (by decide) (by decide)).trans redeem,
    (h.bytesStored fixed place2 (by omega) keep1 (by decide) (by decide)).trans bytes, ?_⟩
  exact h.turn (extra := [(32#64, 8, dst), (0#64, 8, R.sp + 272#64), (300#64, 4, 0),
    (56#64, 8, keep)]) fixed keep1 [(32#64, 8), (0#64, 8), (300#64, 4), (56#64, 8)] rfl
    (fun v mem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto) (by decide) (by decide) cells

/-- The bytes are copied. -/
private theorem loopVector (fixed : VerifyFixed p H lib S base start fs R)
    (h : Copying p H S base start fs R mine k code program new out stop cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) dst
      (loopCells R dst keep cp code.length ++ nestCells R dst code.length version new
        program.length out' cap') (verifyEntry + 3162) u) (r0 : u.regs 0 = cp)
    (r1 : u.regs 1 = 0) (r2 : u.regs 2 = word code.length) (r7 : u.regs 7 = dst)
    (some : code.length ≠ 0) (short : code.length ≤ 520) (small : program.length ≤ 520)
    (place : code.length ≤ 28 → dst = R.sp + 240#64) :
    ∃ t, CheckedTrace p u t ∧ t.regs 0 = cp ∧ t.regs 2 = word code.length ∧
      t.regs 10 = u.regs 10 ∧
      Copying p H S base start fs R mine k code program new out stop cap rows out' cap' rows'
        ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) cp
        (loopCells R dst keep cp code.length ++ nestCells R dst code.length version new
          program.length out' cap') (verifyEntry + 3179) t := by
  obtain ⟨site, redeem, bytes, h⟩ := h
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have atPc : pc = verifyEntry + 3162 := site.pc
  have atFs : fsU = fs := site.tls
  dsimp only at h redeem bytes r0 r1 r2 r7
  subst atPc atFs
  have own : (cp, code.length) ∈ verifyBlocks out cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) :=
    List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have away : Apart (cp, code.length) (dst, code.length) := by
    rcases heldPlace place with part | mem
    · exact ((h.away (fixed.slot 240#64 28 (by decide)) _ own).mono part).symm
    · exact h.firstApart (List.mem_cons_of_mem _ mem)
  obtain ⟨-, t, path, pcT, tlsT, copied, kept⟩ := nestedCopy (f := f) (l := code.length) (q := cp)
    (a := dst) (fixed.linked.work fixed.ses h.work) r0 r1 r2 r7 short some
    (fixed.ses.readable h.work (r := (dst, code.length)) (by
      obtain ⟨q, mem, part⟩ := heldInside (out := out) (cap := cap) (rows := rows) (out' := out')
        (cap' := cap') (rows' := rows') (mine := mine) fixed place
      refine ⟨q, ?_, part⟩
      simp only [verifyBlocks, List.mem_cons, List.mem_append] at mem ⊢
      tauto) (lt_of_le_of_lt short (by decide)))
    (fixed.ses.writable h.work (r := (cp, code.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ own), .refl⟩ (lt_of_le_of_lt short (by decide))) away
  have h2 := h.filled fixed loopAbove List.mem_cons_self copied.changes
  refine ⟨t, path, (kept 0 (by decide) (by decide)).trans r0,
    (kept 2 (by decide) (by decide)).trans r2, kept 10 (by decide) (by decide),
    site.step path pcT tlsT ?_, (copied.argument (by omega)).trans redeem, ?_, h2⟩
  · intro j mem
    fin_cases mem <;> exact kept _ (by decide) (by decide)
  · refine (h.bytes (rs := [(cp, code.length)]) (os := []) fixed
      (.inr (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega)
      (.changes (by simpa [spots] using copied.changes) (by
        simpa [spots] using h.state.owned own))
      (List.forall_mem_singleton.mpr (h.firstApart List.mem_cons_self)) (by simp)
      (by simp)).trans bytes

/-- The push is called. -/
private theorem pushVectorCall (fixed : VerifyFixed p H lib S base start fs R)
    (h : Copying p H S base start fs R mine k code program new out stop cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) cp
      (loopCells R dst keep cp code.length ++ nestCells R dst code.length version new
        program.length out' cap') (verifyEntry + 3179) u) (r0 : u.regs 0 = cp)
    (r2 : u.regs 2 = word code.length) (r10 : u.regs 10 = keep) (some : cp ≠ 0)
    (short : code.length ≤ 520) (small : program.length ≤ 520) :
    ∃ c heap, CheckedTrace p u c ∧ Pushing p H S base start fs R mine k code program dst new
      version keep out stop cap rows out' cap' rows' cp heap c := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨site, redeem, bytes, h⟩ := h
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have atPc : pc = verifyEntry + 3179 := site.pc
  have atFs : fsU = fs := site.tls
  dsimp only at h redeem bytes r0 r2 r10
  subst atPc atFs
  obtain ⟨-, c, path, heap, keep1, cells, call, c7, c6⟩ := nestedPush (f := f)
    (l := code.length) (fixed.linked.work fixed.ses h.work) room site.top site.frame r0 r2 r10
    (h.cells (0#64, 8, R.sp + 272#64) (by simp))
  have h1 := h.turn (extra := [(208#64, 8, cp), (224#64, 8, cp + word code.length),
    (0#64, 8, R.sp + 272#64), (300#64, 4, 0)]) fixed keep1
    [(208#64, 8), (224#64, 8), (0#64, 8), (300#64, 4)] rfl
    (fun v mem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto) (by decide) (by decide) cells
  have h2 := h1.link fixed (nestAbove [(32#64, 8), (56#64, 8), (216#64, 8), (208#64, 8),
    (224#64, 8), (0#64, 8), (300#64, 4)] (extra := pushedCells R keep cp code.length) rfl
    (by decide)) call
  have place1 : Part (cp, code.length) (R.sp + 240#64, 28) ∨ (cp, code.length) ∈
      (cp, code.length) :: (new, program.length) :: heldBlocks dst code.length :=
    .inr List.mem_cons_self
  have place2 : Part (new, program.length) (R.sp + 240#64, 28) ∨ (new, program.length) ∈
      (cp, code.length) :: (new, program.length) :: heldBlocks dst code.length :=
    .inr (List.mem_cons_of_mem _ List.mem_cons_self)
  have later {x : Word} {n : Nat} (place : Part (x, n) (R.sp + 240#64, 28) ∨ (x, n) ∈
      (cp, code.length) :: (new, program.length) :: heldBlocks dst code.length)
      (le : n ≤ 520) : ShaReply.argument c.mem x (word n) = ShaReply.argument m x (word n) :=
    (h1.bytesStored fixed place (by omega) (linkChanges call) (by decide) (by decide)).trans
      (h.bytesStored fixed place (by omega) keep1 (by decide) (by decide))
  exact ⟨c, heap, path, { call with kept := fun _ _ => rfl },
    path.direction.trans site.direction, c7, c6, fun v back => site.returned { back with
      kept := fun j mem => (back.kept j mem).trans (call.kept j mem) }, some,
    (later place1 short).trans redeem, (later place2 small).trans bytes, h2⟩

/-- The vector is filled. The push is called next. -/
theorem nestedVector (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine (k + 1) u.mem ((24#64, 8, R.sp + 240#64) ::
      (56#64, 8, keep) :: nestCells R dst code.length version new program.length out' cap') out cap
      rows out' cap' rows' ((new, program.length) :: heldBlocks dst code.length))
    (site : NestedSite fs R out stop out' (verifyEntry + 2953) u) (value : u.regs 0 = 1)
    (held : HeldScript u.mem R dst code) (some : code.length ≠ 0) (small : program.length ≤ 520)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (next : ∀ c cp heap, Pushing p H S base start fs R mine k code program dst new version keep out
      stop cap rows out' cap' rows' cp heap c → Served p lib post c) : Served p lib post u := by
  have short := held.small
  obtain ⟨c, heap, path, asked⟩ := askVector fixed h site value held some small bytes
  refine .code path (asked.stage.create fixed askedAbove asked.call asked.direction (by decide)
    asked.count (by omega) (by unfold heapLimit; omega) fun v back nonzero keep1 h1 => ?_)
  have place := heldTemp (temp := (new, program.length) :: heldBlocks dst code.length) held.short
    fun b mem => List.mem_cons_of_mem _ mem
  have redeem1 := (asked.stage.bytes (rs := []) (os := scratchSlots) fixed place (by omega) keep1
    (by simp) (by decide) (by decide)).trans asked.redeem
  have bytes1 := (asked.stage.bytes (rs := []) (os := scratchSlots) fixed
    (.inr List.mem_cons_self) (by omega) keep1 (by simp) (by decide) (by decide)).trans asked.bytes
  obtain ⟨t, path1, t0, t1, t2, t7, t10, copying⟩ := grantVector fixed
    ⟨asked.after v back, redeem1, bytes1, h1⟩ rfl some short small held.short
  obtain ⟨w, path2, w0, w2, w10, copying⟩ := loopVector fixed copying t0 t1 t2 t7 some short small
    held.short
  obtain ⟨x, heap', path3, pushing⟩ := pushVectorCall fixed copying w0 w2 (w10.trans t10) nonzero
    short small
  exact .code (path1.trans (path2.trans path3)) (next x _ heap' pushing)

end BtcLean.Impl.ISA.X86.ScriptHash

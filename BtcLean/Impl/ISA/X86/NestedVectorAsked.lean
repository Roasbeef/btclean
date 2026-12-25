import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.NestedFound

/-!
  # The request for the copy of the redeem script on x86-64

  VerifyScript clears the object for the push and asks operator new for a block
  as long as the redeem script.

  Checked claims:
  * The function reaches the call with the length of the redeem script. The
    redeem script and the program keep their bytes.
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
abbrev askedCells (R : VerifyCall) (dst keep : Word) (l : Nat) :
    List (Word × Nat × Word) :=
  [(8#64, 8, word l), (24#64, 8, dst + word l), (32#64, 8, dst), (0#64, 8, R.sp + 272#64),
    (300#64, 4, 0), (56#64, 8, keep)]

/-- They lie above the scratch space. -/
theorem askedAbove {l pl : Nat} {a : Word} : Above (askedCells R dst keep l ++
    nestCells R dst l version new pl a cap') :=
  nestAbove [(8#64, 8), (24#64, 8), (32#64, 8), (0#64, 8), (300#64, 4), (56#64, 8)] rfl (by decide)

/-- The state at the call of operator new. -/
structure Asked (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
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
theorem askVector (fixed : VerifyFixed p H lib S base start fs R)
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

end BtcLean.Impl.ISA.X86.ScriptHash

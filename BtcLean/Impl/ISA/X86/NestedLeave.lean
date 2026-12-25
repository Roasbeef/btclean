import BtcLean.Impl.ISA.X86.NestedCompare
import BtcLean.Impl.ISA.X86.ScriptHashFree

/-!
  # VerifyScript leaves the nested witness branch on x86-64

  Checked claims:
  * The block of the expected script goes back in both results of the
    comparison.
  * A mismatch sets the status for a malleated P2SH witness spend.
  * After a failure the redeem script, the program and both stacks are
    released, and the caller gets the verdict false with the status.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out stop out' dst new keep d size ptr back first last code o a : Word}
  {R : VerifyCall} {mine temp : List (Word × Nat)} {k l n pl version cap cap' c : Nat}
  {rows rows' : List StackRow} {program : List UInt8} {u : State} {post : State → Prop}
  {vals : List (Word × Nat × Word)}

/-- A block goes back with free. The other blocks and the status do not
change. -/
theorem nestedFree (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows'
      ((d, n) :: temp)) (site : NestedSite fs R out stop out' first u) (user : back.toNat < 2 ^ 47)
    (cell : readLE u.mem (R.sp + o) 8 = d)
    (free : ∀ {r f m}, Linked p m → r 4 = R.sp → r 5 = R.sp + 752#64 →
      readLE m (R.sp + o) 8 = d → CheckedArrives p ⟨first, r, f, m, fs⟩ (fun t =>
        Calling R.sp fs r m (HeapService.free).base back t ∧ t.regs 7 = d))
    (next : ∀ v, NestedSite fs R out stop out' back v →
      readLE v.mem R.err 4 = readLE u.mem R.err 4 →
      (∀ {x j}, (x, j) ∈ temp → j < 2 ^ 64 →
        ShaReply.argument v.mem x (word j) = ShaReply.argument u.mem x (word j)) →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = first := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h cell
  subst at_ at'
  obtain ⟨-, t, path, call, t7⟩ := free (f := f) (fixed.linked.work fixed.ses h.work) site.top
    site.frame cell
  have h1 := h.link fixed above call
  refine .code path (h1.giveBack fixed above call (path.direction.trans site.direction) user t7
    fun v back keep h2 => next v (site.returned back) ?_ (fun mem small => ?_) h2)
  · exact (h1.state.status fixed keep (by decide) (List.forall_mem_singleton.mpr
      (by simp [verifyBlocks]))).trans (h.linkStatus fixed call)
  · exact (h1.bytes fixed (.inr (List.mem_cons_of_mem _ mem)) small keep
      (List.forall_mem_singleton.mpr (h1.firstApart mem)) (by decide) (by decide)).trans
        (h.bytesStored fixed (.inr (List.mem_cons_of_mem _ mem)) small (linkChanges call)
          (by decide) (by decide))

/-- The variables lie above the scratch space. -/
theorem matchedAbove : Above (matchedCells keep size ptr ++
    nestCells R dst l version new pl a cap') :=
  nestAbove [(300#64, 4), (272#64, 8), (56#64, 8)] rfl (by decide)

/-- The variables after the expected script is gone. -/
abbrev runCells (keep : Word) : List (Word × Nat × Word) := [(56#64, 8, keep)]

/-- They lie above the scratch space. -/
theorem runAbove : Above (runCells keep ++ nestCells R dst l version new pl a cap') :=
  nestAbove [(56#64, 8)] rfl (by decide)

/-- Two of the variables are not needed any more. -/
private theorem matchedLess : ∀ v ∈ runCells keep ++ nestCells R dst l version new pl a cap',
    v ∈ matchedCells keep size ptr ++ nestCells R dst l version new pl a cap' := by
  intro v mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- After a match the expected script goes back. -/
theorem dropMatched (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (matchedCells keep size ptr ++
      nestCells R dst l version new program.length a cap') out cap rows out' cap' rows'
      (scriptBlocks d c ++ (new, program.length) :: temp))
    (site : NestedSite fs R out stop out' (verifyEntry + 3339) u) (kind : FieldSize size n c)
    (small : n ≤ 100000) (short : program.length ≤ 520) (far : c ≠ 0 → ptr = d)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (next : ∀ v, NestedSite fs R out stop out' (verifyEntry + 3352) v →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (runCells keep ++
        nestCells R dst l version new program.length a cap') out cap rows out' cap' rows'
        ((new, program.length) :: temp) → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 3339 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h bytes
  subst at_ at'
  obtain ⟨-, t, path, pcT, tlsT, kept, same⟩ := matchedSize (f := f)
    (fixed.linked.work fixed.ses h.work) room site.frame (h.cells (300#64, 4, size) (by simp))
    kind small
  refine .code path ?_
  have site1 := site.step path pcT tlsT kept
  rw [← same] at h bytes
  by_cases none : c = 0
  · subst none
    rw [ite_eq_left rfl] at site1
    exact next t site1 bytes (h.forget matchedLess)
  · rw [ite_eq_right none] at site1
    rw [show scriptBlocks d c = [(d, c)] from ite_eq_right none] at h
    refine nestedFree (o := 272#64) (d := d) fixed matchedAbove h site1 (by decide)
      ((h.cells (272#64, 8, ptr) (by simp)).trans (far none))
      (fun linked top frame cell => matchedFree linked room top frame cell)
      fun v site2 _ others h2 => ?_
    have bytes2 := (others (x := new) (j := program.length) List.mem_cons_self
      (by omega)).trans bytes
    obtain ⟨pc, r, f, m, fsV⟩ := v
    have at_ : pc = verifyEntry + 3780 := site2.pc
    have at' : fsV = fsU := site2.tls
    dsimp only at h2 bytes2
    subst at_ at'
    obtain ⟨-, w, path2, pcW, tlsW, kept, same⟩ := matchedJoin (f := f) (r := r) (fs := fsV)
      (fixed.linked.work fixed.ses h2.work)
    rw [← same] at h2 bytes2
    exact .code path2 (next w (site2.step path2 pcW tlsW kept) bytes2 (h2.forget matchedLess))

/-- After a mismatch the expected script goes back and the status is set. -/
theorem dropOther (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (matchedCells keep size ptr ++
      nestCells R dst l version new pl a cap') out cap rows out' cap' rows'
      (scriptBlocks d c ++ temp))
    (site : NestedSite fs R out stop out' (verifyEntry + 3655) u) (kind : FieldSize size n c)
    (small : n ≤ 100000) (far : c ≠ 0 → ptr = d)
    (next : ∀ v, NestedSite fs R out stop out' (verifyEntry + 2855) v →
      readLE v.mem R.err 4 = 41 →
      VerifyStage H S base start R mine k v.mem (runCells keep ++
        nestCells R dst l version new pl a cap') out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have finish (v : State) (site : NestedSite fs R out stop out' (verifyEntry + 3676) v)
      (h : VerifyStage H S base start R mine k v.mem (matchedCells keep size ptr ++
        nestCells R dst l version new pl a cap') out cap rows out' cap' rows' temp) :
      Served p lib post v := by
    obtain ⟨pc, r, f, m, fsV⟩ := v
    have at_ : pc = verifyEntry + 3676 := site.pc
    have at' : fsV = fs := site.tls
    dsimp only at h
    subst at_ at'
    obtain ⟨-, w, path, pcW, tlsW, kept, same⟩ := otherStatus (f := f) (r := r) (fs := fsV)
      (fixed.linked.work fixed.ses h.work) site.err fixed.errSome fixed.errOwn
    have h2 := h.mark fixed 41#64 fun o mem => (matchedAbove o mem).2.2
    refine .code path (next w (site.step path pcW tlsW kept) ?_
      (same.symm ▸ h2.forget matchedLess))
    rw [same]
    exact (StackReads.four ..).trans (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 3655 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h
  subst at_ at'
  obtain ⟨-, t, path, pcT, tlsT, kept, same⟩ := otherSize (f := f)
    (fixed.linked.work fixed.ses h.work) room site.frame (h.cells (300#64, 4, size) (by simp))
    kind small
  refine .code path ?_
  have site1 := site.step path pcT tlsT kept
  rw [← same] at h
  by_cases none : c = 0
  · subst none
    rw [ite_eq_left rfl] at site1
    exact finish t site1 h
  · rw [ite_eq_right none] at site1
    rw [show scriptBlocks d c = [(d, c)] from ite_eq_right none] at h
    exact nestedFree (o := 272#64) (d := d) fixed matchedAbove h site1 (by decide)
      ((h.cells (272#64, 8, ptr) (by simp)).trans (far none))
      (fun linked top frame cell => otherFree linked room top frame cell)
      fun v site2 _ _ h2 => finish v site2 h2

/-- The common exit needs some of the variables. -/
private theorem runFinal {n : Nat} : ∀ v ∈ finalCells R new pl a n cap',
    v ∈ runCells (a + word (24 * n)) ++ nestCells R dst l version new pl a cap' := by
  intro v mem
  simp only [finalCells, programCells, List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | mem
  · simp [nestCells]
  · simp
  · simp [nestCells]
  · simp [nestCells]
  · refine List.mem_append_right _ (List.mem_append_right [_, _, _, _, _, _]
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))))

/-- The exit after a failure. The status is set. -/
theorem nestedFailure (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (runCells (out' + word (24 * rows'.length)) ++
      nestCells R dst l version new pl out' cap') out cap rows out' cap' rows'
      ((new, pl) :: heldBlocks dst l)) (small : l ≤ 520) (some : new ≠ 0) (few : pl < 2 ^ 64)
    (site : NestedSite fs R out (out + word (24 * rows.length)) out' (verifyEntry + 2855) u)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have finish (v : State)
      (site : NestedSite fs R out (out + word (24 * rows.length)) out' (verifyEntry + 1629) v)
      (h : VerifyStage H S base start R mine k v.mem (runCells (out' + word (24 * rows'.length)) ++
        nestCells R dst l version new pl out' cap') out cap rows out' cap' rows' [(new, pl)])
      (status : readLE v.mem R.err 4 = code) : Served p lib post v :=
    programFailure fixed (h.forget runFinal) some few site.site site.stack site.last site.copy
      status next
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 2855 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h status
  subst at_ at'
  obtain ⟨-, t, path, pcT, tlsT, regs, same⟩ := failedSize (f := f)
    (fixed.linked.work fixed.ses h.work) room site.frame small
    (h.cells (268#64, 4, heldSize l) (by simp [nestCells]))
  refine .code path ?_
  have site1 := site.step path pcT tlsT fun j _ => regs j
  rw [← same] at h status
  by_cases le : l ≤ 28
  · rw [ite_eq_left le] at site1
    rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact finish t site1 h status
  · rw [ite_eq_right le] at site1
    rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    refine nestedFree (o := 240#64) (d := dst) fixed runAbove (h.permTemp (.swap _ _ _)) site1
      (by decide) (h.cells (240#64, 8, dst) (by simp [nestCells, le]))
      (fun linked top frame cell => failedFree linked room top frame cell)
      fun v site2 keepS _ h2 => ?_
    have status2 := keepS.trans status
    obtain ⟨pc, r, f, m, fsV⟩ := v
    have at_ : pc = verifyEntry + 2880 := site2.pc
    have at' : fsV = fsU := site2.tls
    dsimp only at h2 status2
    subst at_ at'
    obtain ⟨-, w, path2, pcW, tlsW, regs, same⟩ := failedJoin (f := f) (r := r) (fs := fsV)
      (fixed.linked.work fixed.ses h2.work)
    rw [← same] at h2 status2
    exact .code path2 (finish w (site2.step path2 pcW tlsW fun j _ => regs j) h2 status2)

end BtcLean.Impl.ISA.X86.ScriptHash

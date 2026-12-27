import BtcLean.Impl.ISA.X86.InterpreterExitCode
import BtcLean.Impl.ISA.X86.InterpreterLoop

/-!
  # EvalScript returns to its caller

  The exit releases the alternative stack and the last payload. The caller
  then owns the script stack with all of its blocks, whatever the result
  was.

  Checked claims:
  * `evalExit`: the return value and the status are those of the reference
    result. After a success the vector holds the reference stack.
  * The callee-saved registers and the stack pointer are restored.
  * `ended`: what follows the loop is thus only the state of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState ScriptError)
open StackBlock (spots)

/-- The state of the caller after EvalScript. The result is the reference
stack or the reference error. -/
structure EvalDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (E : EvalCall) (mine : List (Word × Nat)) (k : Nat)
    (result : Except ScriptError (List (List UInt8))) (out : Word) (cap : Nat)
    (rows : List StackRow) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (E.sp + 1856#64) fs E.g E.back v
  /-- The return value, which is one byte. -/
  value : (v.regs 0).truncate 8 = (verdictWord result).truncate 8
  /-- The status word. -/
  status : readLE v.mem E.err 4 = statusOf result
  /-- The contents of the script stack after a success. -/
  items : ∀ stack, result = .ok stack → stackItems rows = stack
  /-- The script stack. -/
  stack : StackVector v.mem E.vec out cap rows
  /-- Its elements are short. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base v.mem (stackBlocks out cap rows ++ mine) k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H E.ranges start v.mem news ∧ ∀ b ∈ stackBlocks out cap rows, b ∈ news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8} {rows : List StackRow}
  {u : State} {post : State → Prop} {result : Except ScriptError (List (List UInt8))}
  {altOut cur verdict status : Word} {altCap : Nat} {rest : List StackRow}
  {temp rs : List (Word × Nat)}

/-- The epilogue in terms of the caller's state. -/
private theorem leave (fixed : EvalFixed p H lib S base start fs E)
    (cells : Cells u.mem E.sp E.cells) (stack : StackVector u.mem E.vec out cap rows)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) k)
    (trail : ∃ news, HeapTrail H E.ranges start u.mem news ∧
      ∀ b ∈ stackBlocks out cap rows, b ∈ news)
    (pc : u.pc = evalEntry + 1438) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (frame : u.regs 5 = E.sp + 1840#64)
    (value : (u.regs 14).truncate 8 = (verdictWord result).truncate 8)
    (status : readLE u.mem E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base start fs E mine k result out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses work
  have room' := fixed.frame.room fixed.ses (by decide)
  have canary := (fixed.ses.canary work).trans fixed.guard
  have at_ (o : Word) (w : Word) (mem : (o, 8, w) ∈ E.cells) : readLE u.mem (E.sp + o) 8 = w :=
    cells _ mem
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, topT, keptT, tlsT, memT, valueT⟩ := exitFrame (g := E.g) linked room'
    frame fixed.ses.tls canary (at_ 1784#64 _ (by simp [EvalCall.cells]))
    (at_ 1800#64 _ (by simp [EvalCall.cells])) (at_ 1808#64 _ (by simp [EvalCall.cells]))
    (at_ 1816#64 _ (by simp [EvalCall.cells])) (at_ 1824#64 _ (by simp [EvalCall.cells]))
    (at_ 1832#64 _ (by simp [EvalCall.cells])) (at_ 1840#64 _ (by simp [EvalCall.cells]))
    (at_ 1848#64 _ (by simp [EvalCall.cells])) fixed.user (f := f)
  have low (x : Word) : ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
    bv_decide
  exact .code path (next t ⟨⟨pcT, topT, keptT, tlsT, path.direction.trans df⟩,
    by rw [valueT, low, value], memT.symm ▸ status, items, memT.symm ▸ stack, short,
    memT.symm ▸ work, memT.symm ▸ trail⟩)

/-- After the alternative stack the payload is released. -/
private theorem lastFreed (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + 1411) u)
    (value : (u.regs 14).truncate 8 = (verdictWord result).truncate 8)
    (status : readLE u.mem E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base start fs E mine k result out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨news, trail, own⟩ := h.trail
  have listed : ∀ b ∈ stackBlocks out cap rows, b ∈ news := fun b mem =>
    own b (by simp [stageBlocks, mem])
  have stop := h.payload.stop
  rw [BitVec.add_assoc] at stop
  have work := h.work
  simp only [stageBlocks, List.append_nil, List.append_assoc] at work
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, reached⟩ := exitFree linked room' top frame h.payload.first stop
    (f := f) (fs := fsV)
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases null : old = 0
  · rw [ite_eq_left null] at reached
    obtain ⟨pcT, tlsT, topT, frameT, valueT, memT⟩ := reached
    have none : room = 0 := h.payload.null.mpr null
    rw [none, scriptBlocks, ite_eq_left rfl, List.nil_append] at work
    exact leave fixed (memT.symm ▸ h.cells) (memT.symm ▸ h.stack) h.short (memT.symm ▸ work)
      ⟨news, memT.symm ▸ trail, listed⟩ pcT tlsT dfT frameT (valueT ▸ value)
      (memT.symm ▸ status) items next
  · rw [ite_eq_right null] at reached
    obtain ⟨call, block, count⟩ := reached
    have some : room ≠ 0 := fun none => null (h.payload.null.mp none)
    rw [blocks_some some, List.singleton_append] at work
    have keep := link_changes call
    have fit : ∀ o ∈ [((18446744073709551608#64 : Word), 8)],
      (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
    have h1 := h.changes fixed keep (by decide) fit
    have work1 := fixed.frame.changes work keep fit
    have trail1 := trail.changes keep (fixed.frame.owned work fit) fun q mem =>
      ⟨E.range, by simp [EvalCall.ranges], E.slots fit q mem⟩
    have named : (old, room) ∈ news := own _ (by simp [stageBlocks, blocks_some some])
    have small := h.payload.small
    refine destroyBlock fixed.ses fixed.frame (by decide) (by decide) call dfT (by decide) work1
      (by omega) trail1 ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
      ⟨_, List.mem_append_right _ named, .refl⟩ block count fun v back keep2 work2 trail2 => ?_
    have outer : Apart (old, room) S := work1.away _ List.mem_cons_self
    have apart := (List.pairwise_cons.mp work1.apart).1
    have below : Part (callRange E.sp) E.range := E.slot 18446744073709547512#64 4096 (by decide)
    have away := h1.away (below.trans fixed.frame.inside)
    have fitCells : ∀ o ∈ cellSlots E.cells, (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by
      simp only [cellSlots, EvalCall.cells, List.map_cons, List.map_nil]
      decide
    have far : ∀ o ∈ [((18446744073709547512#64 : Word), 4096)], ∀ z ∈ cellSlots E.cells,
        SlotsApart o z := by
      simp only [cellSlots, EvalCall.cells, List.map_cons, List.map_nil]
      decide
    have cells := h1.cells.keeps keep2 (fun q mem => work1.owned
        ⟨S, List.mem_cons_self, (E.slots fitCells q mem).trans fixed.frame.inside⟩)
      (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
        ((E.slots fitCells z mem).trans fixed.frame.inside), spots_apart far⟩)
    have stack := h1.stack.after keep2 (h1.work.owned (r := (E.vec, 24))
        ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => Heap.block_owned (work1.live b (by simp [mem])))
      (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
        List.forall_mem_singleton.mpr (fixed.apart.mono below)⟩)
      (List.forall_mem_cons.mpr ⟨h1.stack.apartFront fun b mem => apart b (by simp [mem]),
        List.forall_mem_singleton.mpr away.1⟩)
      (List.forall_mem_cons.mpr ⟨fun b mem => apart b (by simp [stackBlocks, mem]),
        List.forall_mem_singleton.mpr fun b mem => away.2 b (by
          simp [stageBlocks, stackBlocks, mem])⟩)
    have errKept : readLE v.mem E.err 4 = readLE m E.err 4 := by
      refine (keep2.read (h1.work.owned (r := (E.err, 4))
        ⟨S, List.mem_cons_self, fixed.errInside⟩) (Clear.apart (r := (E.err, 4))
          (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.errInside,
            List.forall_mem_singleton.mpr (fixed.errApart.mono below)⟩))).trans
        (keep.read (Clear.apart (r := (E.err, 4)) fun q mem =>
          fixed.errApart.mono (E.slots fit q mem)))
    have kept := back.kept
    rw [calleeSaved_all] at kept
    exact leave fixed cells stack h.short work2 ⟨_, trail2, listed⟩ back.pc back.tls back.direction
      (kept.2.1.trans frame) (kept.2.2.2.2.1 ▸ value) (errKept.trans status) items next

/-- The elements `rest` survive steps that miss their blocks and the block of
their headers. -/
private theorem rowsKept (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (sub : ∀ b ∈ rowBlocks rest ++ scriptBlocks altOut (24 * altCap), b ∈ temp)
    (part : Part (cur, 24 * rest.length) (altOut, 24 * altCap)) (fit : rest.length ≤ altCap)
    (small : altCap ≤ 8000512) (here : RowsAt m cur rest) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, ∀ b ∈ rowBlocks rest ++ scriptBlocks altOut (24 * altCap), Apart r b) :
    RowsAt heap cur rest := by
  by_cases none : rest = []
  · subst none
    exact fun i lt => absurd lt (Nat.not_lt_zero _)
  have some := List.length_pos_iff.mpr none
  have outer : (altOut, 24 * altCap) ∈ rowBlocks rest ++ scriptBlocks altOut (24 * altCap) := by
    refine List.mem_append_right _ ?_
    rw [blocks_some (by omega)]
    exact List.mem_singleton_self _
  have member (b : Word × Nat) (mem : b ∈ temp) :
      b ∈ stageBlocks old room out cap rows temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem))
  exact here.keeps keep (size := 24 * rest.length) le_rfl (by omega)
    (h.work.owned (r := (cur, 24 * rest.length)) ⟨_, List.mem_cons_of_mem _
      (member _ (sub _ outer)), part⟩) (fun r mem => (gap r mem _ outer).mono_right part)
    (fun b mem => Heap.block_owned (h.work.live b
      (member _ (sub b (List.mem_append_left _ mem)))))
    fun r mem b mem' => gap r mem b (List.mem_append_left _ mem')

/-- The return address of a call from the exit and the call itself keep the
status word. -/
private theorem errKept (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    {a : Word × Nat} (outer : Apart a S) (keep : H.Keeps [a, callRange E.sp] m heap) :
    readLE heap E.err 4 = readLE m E.err 4 :=
  keep.read (h.work.owned (r := (E.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩)
    (Clear.apart (r := (E.err, 4)) (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.errInside,
      List.forall_mem_singleton.mpr (fixed.errApart.mono
        (E.slot 18446744073709547512#64 4096 (by decide)))⟩))

/-- One temporary block is released by a call from the exit. -/
private theorem blockFreed (fixed : EvalFixed p H lib S base start fs E) {a : Word} {j : Nat}
    {g : Nat → Word} {back : Word}
    (h : Stage H S base start E mine k m n old room last out cap rows ((a, j) :: temp))
    (call : Calling E.sp fs g m (HeapService.delete).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (block : u.regs 7 = a) (count : u.regs 6 = word j)
    (short : j < 2 ^ 64)
    (next : ∀ v, CallSite E.sp fs g back v → readLE v.mem E.err 4 = readLE m E.err 4 →
      (∃ rs, H.Keeps rs m v.mem ∧ ∀ r ∈ rs, ∀ b ∈ temp, Apart r b) →
      Stage H S base start E mine k v.mem n old room last out cap rows temp →
      Served p lib post v) : Served p lib post u := by
  have keep := link_changes call
  have fit : ∀ o ∈ [((18446744073709551608#64 : Word), 8)],
    (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
  have h1 := h.changes fixed keep (by decide) fit
  refine h1.destroy fixed call df user block count short fun v site keep2 h2 => ?_
  have pairs := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp h1.work.apart).1).2.1).2.1
  have apart := (List.pairwise_cons.mp pairs).1
  have outer : Apart (a, j) S := h1.work.away _ (by simp [stageBlocks])
  have inTemp (b : Word × Nat) (mem : b ∈ temp) :
      b ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks, mem]
  have low := h1.away ((E.slot 18446744073709547512#64 4096 (by decide)).trans fixed.frame.inside)
  have link := h1.away ((E.slot 18446744073709551608#64 8 (by decide)).trans fixed.frame.inside)
  refine next v site ((errKept fixed h1 outer keep2).trans (keep.read
    (Clear.apart (r := (E.err, 4)) fun q mem => fixed.errApart.mono (E.slots fit q mem))))
    ⟨[(E.sp + 18446744073709551608#64, 8), (a, j), callRange E.sp], ?_, ?_⟩ h2
  · exact ((Heap.Keeps.changes keep (fixed.frame.owned h.work fit)).mono fun q mem =>
      List.mem_cons.mpr (.inl (List.mem_singleton.mp mem))).trans
      (keep2.mono fun q mem => List.mem_cons_of_mem _ mem)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun b mem => link.2 b (inTemp b mem), apart, fun b mem => low.2 b (inTemp b mem)⟩

/-- The loop over the elements of the alternative stack. -/
private theorem rowsFreed (fixed : EvalFixed p H lib S base start fs E) (small : altCap ≤ 8000512)
    (next : ∀ v, Stage H S base start E mine k v.mem n old room last out cap rows
        (scriptBlocks altOut (24 * altCap)) → EvalSite fs E (evalEntry + 1388) v →
      v.regs 15 = altOut → v.regs 14 = verdict → readLE v.mem E.err 4 = status →
      Served p lib post v) (first : E.altFirst = altOut) :
    ∀ (rest : List StackRow) (u : State) (cur : Word),
      Stage H S base start E mine k u.mem n old room last out cap rows
        (rowBlocks rest ++ scriptBlocks altOut (24 * altCap)) →
      RowsAt u.mem cur rest → Part (cur, 24 * rest.length) (altOut, 24 * altCap) →
      rest.length ≤ altCap → rest ≠ [] → EvalSite fs E (evalEntry + 1352) u →
      u.regs 13 = cur + word (24 * rest.length) → u.regs 15 = cur → u.regs 14 = verdict →
      readLE u.mem E.err 4 = status → Served p lib post u := by
  intro rest
  induction rest with
  | nil => exact fun _ _ _ _ _ _ some => absurd rfl some
  | cons row rest ih =>
    intro u cur h here part fit _ site r13 r15 r14 err
    have length : (row :: rest).length = rest.length + 1 := rfl
    -- from the end of the release of this element on
    have after : ∀ v, Stage H S base start E mine k v.mem n old room last out cap rows
          (rowBlocks rest ++ scriptBlocks altOut (24 * altCap)) →
        RowsAt v.mem (cur + 24#64) rest → EvalSite fs E (evalEntry + 1372) v →
        v.regs 13 = cur + word (24 * (row :: rest).length) → v.regs 15 = cur →
        v.regs 14 = verdict → readLE v.mem E.err 4 = status → Served p lib post v := by
      intro v h here site r13 r15 r14 err
      have linked := fixed.linked.work fixed.ses h.work
      have room' := fixed.frame.room fixed.ses (by decide)
      have outer := h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
      have end_ : cur + word (24 * (row :: rest).length) =
          cur + 24#64 + word (24 * rest.length) := by
        rw [length, Nat.mul_add_one, Nat.add_comm, ← Counts.add, BitVec.add_assoc]
      obtain ⟨pc, r, f, m, fsV⟩ := v
      obtain ⟨pcE, top, frame, script, tls, df⟩ := site
      dsimp only at *
      subst pcE tls
      obtain ⟨-, t, path, pcT, tlsT, t15, kept, memT⟩ := exitNext (f := f) (fs := fsV) linked room'
        frame r15 (r13.trans end_) (outer.trans first)
      have siteT {pc : Word} (at_ : t.pc = pc) : EvalSite fsV E pc t :=
        ⟨at_, (kept 4 (by decide)).trans top, (kept 5 (by decide)).trans frame,
          (kept 12 (by decide)).trans script, tlsT, path.direction.trans df⟩
      have s14 := (kept 14 (by decide)).trans r14
      refine .code path ?_
      by_cases done : rest = []
      · subst done
        rw [ite_eq_left (by simp)] at pcT t15
        exact next t (memT.symm ▸ by simpa [rowBlocks] using h) (siteT pcT) t15 s14
          (memT.symm ▸ err)
      · have some := List.length_pos_iff.mpr done
        have more : cur + 24#64 ≠ cur + 24#64 + word (24 * rest.length) := by
          intro same
          have zero : word (24 * rest.length) = 0#64 := by
            have := congrArg (fun x => x - (cur + 24#64)) same
            simpa [BitVec.add_comm (cur + 24#64)] using this.symm
          have := congrArg BitVec.toNat zero
          rw [Counts.value (by omega)] at this
          change 24 * rest.length = 0 at this
          omega
        rw [ite_eq_right more] at pcT t15
        have inside : Part (cur + 24#64, 24 * rest.length) (altOut, 24 * altCap) := by
          refine Part.trans (Part.at_ (s := (cur, 24 * (row :: rest).length)) 24#64 _ ?_) part
          rw [length]
          change 24 + _ ≤ _
          omega
        exact ih t (cur + 24#64) (memT.symm ▸ h) (memT.symm ▸ here) inside (by omega) done
          (siteT pcT) (by rw [kept 13 (by decide), r13, end_]) t15 s14 (memT.symm ▸ err)
    have linked := fixed.linked.work fixed.ses h.work
    have room' := fixed.frame.room fixed.ses (by decide)
    have head := here 0 (Nat.zero_lt_succ _)
    have tail : RowsAt u.mem (cur + 24#64) rest := by
      intro i lt
      have := here (i + 1) (by simpa using lt)
      rwa [show cur + word (24 * (i + 1)) = cur + 24#64 + word (24 * i) by
        rw [Nat.mul_add_one, Nat.add_comm, ← Counts.add, BitVec.add_assoc]] at this
    have inside : Part (cur + 24#64, 24 * rest.length) (altOut, 24 * altCap) := by
      refine Part.trans (Part.at_ (s := (cur, 24 * (row :: rest).length)) 24#64 _ ?_) part
      rw [length]
      change 24 + _ ≤ _
      omega
    have block : (altOut, 24 * altCap) ∈ stageBlocks old room out cap rows
        (rowBlocks (row :: rest) ++ scriptBlocks altOut (24 * altCap)) ++ mine := by
      rw [blocks_some (by omega)]
      simp [stageBlocks]
    have read : UserSpan p.readable cur 24 :=
      fixed.ses.readable h.work (r := (cur, 24)) ⟨_, List.mem_cons_of_mem _ block,
        (Part.head (by rw [length]; omega)).trans part⟩ (show 24 < 2 ^ 47 by decide)
    have stop := head.stop
    have first' := head.first
    simp only [Nat.mul_zero, List.getElem_cons_zero, show word 0 = 0#64 from rfl,
      BitVec.add_zero] at head stop first'
    have rowSmall := head.small
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, reached⟩ := exitRow (f := f) (fs := fsV) linked room' top r15 read first'
      stop
    have dfT := path.direction.trans df
    refine .code path ?_
    by_cases zero : row.ptr = 0
    · rw [ite_eq_left zero] at reached
      obtain ⟨pcT, tlsT, kept, memT⟩ := reached
      have none : row.cap = 0 := head.null.mpr zero
      have same : rowBlocks (row :: rest) = rowBlocks rest := by
        simp [rowBlocks, StackRow.blocks, scriptBlocks, none]
      rw [same] at h
      exact after t (memT.symm ▸ h) (memT.symm ▸ tail)
        ⟨pcT, (kept 4 (by decide)).trans top, (kept 5 (by decide)).trans frame,
          (kept 12 (by decide)).trans script, tlsT, dfT⟩ ((kept 13 (by decide)).trans r13)
        ((kept 15 (by decide)).trans r15) ((kept 14 (by decide)).trans r14) (memT.symm ▸ err)
    · rw [ite_eq_right zero] at reached
      obtain ⟨call, s7, s6⟩ := reached
      have some : row.cap ≠ 0 := fun none => zero (head.null.mp none)
      have split : rowBlocks (row :: rest) ++ scriptBlocks altOut (24 * altCap) =
          (row.ptr, row.cap) :: (rowBlocks rest ++ scriptBlocks altOut (24 * altCap)) := by
        simp [rowBlocks, StackRow.blocks, blocks_some some]
      rw [split] at h
      refine blockFreed fixed h call dfT (by decide) s7 s6 (by omega)
        fun v back errV keeps h2 => ?_
      obtain ⟨rs, keep, gap⟩ := keeps
      have kept := back.kept
      rw [calleeSaved_all] at kept
      obtain ⟨-, k5, k12, k13, k14, k15⟩ := kept
      exact after v h2 (rowsKept h (fun b mem => List.mem_cons_of_mem _ mem) inside (by omega) small
        tail keep gap) ⟨back.pc, back.top, k5.trans frame, k12.trans script, back.tls,
          back.direction⟩ (k13.trans r13) (k15.trans r15) (k14.trans r14) (errV.trans err)

/-- From the common exit back to the caller. -/
theorem evalExit {s : ExecState} {L : Layout} {z : Word} {result : Except ScriptError ExecState}
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start (E.at_ z) mine k u.mem s L)
    (exit : AtExit fs E L u) (r15 : u.regs 15 = L.altOut)
    (value : (u.regs 14).truncate 8 = (verdictWord result).truncate 8)
    (status : readLE u.mem E.err 4 = statusOf result) (same : ∀ s', result = .ok s' → s = s')
    (next : ∀ v out cap rows, EvalDone p H S base start fs E mine k (result.map (·.stack)) out cap
      rows v → Served p lib post v) : Served p lib post u := by
  have fixed' : EvalFixed p H lib S base start fs ((E.at_ z).during s L) := (fixed.at_ z).during
  have small := h.alt.small
  have fits := h.alt.fits
  -- the payload and the epilogue
  have last (v : State) (stage : Stage H S base start ((E.at_ z).during s L) mine k v.mem s.opCount
      L.old L.room L.last L.out L.cap L.rows []) (site : EvalSite fs E (evalEntry + 1411) v)
      (r14 : v.regs 14 = u.regs 14) (err : readLE v.mem E.err 4 = readLE u.mem E.err 4) :
      Served p lib post v := by
    refine lastFreed (result := result.map fun s : ExecState => s.stack) fixed' stage
      ⟨site.1, site.2, site.3, site.4, site.5, site.6⟩ ?_ ((err.trans status).trans ?_)
      (fun stack eq => ?_) fun v done => next v _ _ _
        ⟨done.site, done.value, done.status, done.items, done.stack, done.short, done.work,
          done.trail⟩
    · rw [r14, value]
      cases result <;> rfl
    · cases result <;> rfl
    · cases result with
      | error e => cases eq
      | ok s' =>
        cases eq
        exact h.items.trans (congrArg _ (same s' rfl))
  -- the outer block of the alternative stack
  have outer (v : State) (stage : Stage H S base start ((E.at_ z).during s L) mine k v.mem
      s.opCount L.old L.room L.last L.out L.cap L.rows (scriptBlocks L.altOut (24 * L.altCap)))
      (site : EvalSite fs ((E.at_ z).during s L) (evalEntry + 1388) v)
      (s15 : v.regs 15 = L.altOut) (r14 : v.regs 14 = u.regs 14)
      (err : readLE v.mem E.err 4 = readLE u.mem E.err 4) : Served p lib post v := by
    have linked := fixed'.linked.work fixed'.ses stage.work
    have room' := fixed'.frame.room fixed'.ses (by decide)
    have stop := stage.cells (336#64, 8, L.altOut + word (24 * L.altCap))
      (by simp [EvalCall.cells, EvalCall.during])
    obtain ⟨pc, r, f, m, fsV⟩ := v
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, reached⟩ := exitOuter (f := f) (fs := fsV) linked room' top frame s15 stop
    have dfT := path.direction.trans df
    refine .code path ?_
    by_cases zero : L.altOut = 0
    · rw [ite_eq_left zero] at reached
      obtain ⟨pcT, tlsT, regs, memT⟩ := reached
      have none : L.altCap = 0 := h.alt.null.mpr zero
      rw [none, scriptBlocks, ite_eq_left rfl] at stage
      exact last t (memT.symm ▸ stage) ⟨pcT, regs ▸ top, regs ▸ frame, regs ▸ script, tlsT, dfT⟩
        (regs ▸ r14) (memT.symm ▸ err)
    · rw [ite_eq_right zero] at reached
      obtain ⟨call, s7, s6⟩ := reached
      have some : L.altCap ≠ 0 := fun none => zero (h.alt.null.mp none)
      rw [blocks_some (by omega)] at stage
      refine blockFreed fixed' stage call dfT (by decide) s7 s6 (by omega)
        fun v back errV _ stage => ?_
      have kept := back.kept
      rw [calleeSaved_all] at kept
      exact last v stage ⟨back.pc, back.top, kept.2.1.trans frame, kept.2.2.1.trans script,
        back.tls, back.direction⟩ (kept.2.2.2.2.1.trans r14) (errV.trans err)
  -- all blocks of the alternative stack are now temporary blocks
  obtain ⟨news, trail, own⟩ := h.trail
  have order : (stageBlocks L.old L.room L.out L.cap L.rows [] ++ (L.altBlocks ++ mine)).Perm
      (stageBlocks L.old L.room L.out L.cap L.rows
        (rowBlocks L.altRows ++ scriptBlocks L.altOut (24 * L.altCap)) ++ mine) := by
    simp only [stageBlocks, Layout.altBlocks, stackBlocks, List.append_nil, List.append_assoc]
    refine .append_left _ (.append_left _ (.append_left _ ?_))
    rw [← List.append_assoc, ← List.append_assoc]
    exact .append_right _ List.perm_append_comm
  have start_ : Stage H S base start ((E.at_ z).during s L) mine k u.mem s.opCount L.old L.room
      L.last L.out L.cap L.rows (rowBlocks L.altRows ++ scriptBlocks L.altOut (24 * L.altCap)) :=
    { h.stage with
      work := h.stage.work.perm order
      trail := ⟨news, trail, fun b mem => own b (by
        simp only [stageBlocks, Layout.blocks, Layout.altBlocks, stackBlocks, List.append_nil,
          List.mem_append] at mem ⊢
        tauto)⟩ }
  have linked := fixed'.linked.work fixed'.ses start_.work
  have rowsFreed := rowsFreed (verdict := u.regs 14) (status := readLE u.mem E.err 4) fixed' small
    outer rfl
  rcases exit with ⟨site, r13⟩ | ⟨site, none⟩
  swap
  · rw [none] at start_
    exact outer u (by simpa [rowBlocks] using start_)
      ⟨site.1, site.2, site.3, site.4, site.5, site.6⟩ r15 rfl rfl
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, memT⟩ := exitStart (f := f) (fs := fsV) linked r13 r15
  have siteT {pc : Word} (at_ : t.pc = pc) : EvalSite fsV ((E.at_ z).during s L) pc t :=
    ⟨at_, regs ▸ top, regs ▸ frame, regs ▸ script, tlsT, path.direction.trans df⟩
  refine .code path ?_
  by_cases none : L.altRows = []
  · rw [ite_eq_left (by simp [none])] at pcT
    rw [none] at start_
    exact outer t (memT.symm ▸ by simpa [rowBlocks] using start_) (siteT pcT) (regs ▸ r15)
      (by rw [regs]) (by rw [memT])
  · have some := List.length_pos_iff.mpr none
    have more : L.altOut + word (24 * L.altRows.length) ≠ L.altOut := by
      intro same
      have zero : word (24 * L.altRows.length) = 0#64 := by
        have := congrArg (fun x => x - L.altOut) same
        simpa [BitVec.add_comm L.altOut] using this
      have := congrArg BitVec.toNat zero
      rw [Counts.value (by omega)] at this
      change 24 * L.altRows.length = 0 at this
      omega
    rw [ite_eq_right more] at pcT
    exact rowsFreed L.altRows t L.altOut (memT.symm ▸ start_) (memT.symm ▸ h.alt.rows)
      (.head (by omega)) fits none (siteT pcT) (regs ▸ r13) (regs ▸ r15) (by rw [regs])
      (by rw [memT]; rfl)

/-- What follows the loop is only the state of the caller. -/
theorem ended {result : Except ScriptError ExecState}
    (fixed : EvalFixed p H lib S base start fs E)
    (next : ∀ v out cap rows, EvalDone p H S base start fs E mine k (result.map (·.stack)) out cap
      rows v → Served p lib post v) : Ended p H lib post S base start fs E mine k result :=
  fun _ _ _ _ exit r15 value status same h => evalExit fixed h exit r15 value status same next

end BtcLean.Impl.ISA.X86.Interpreter

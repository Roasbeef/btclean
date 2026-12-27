import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.RV64.CoreEvalExitCode
import BtcLean.Impl.ISA.RV64.CoreEvalLoop

/-!
  # EvalScript returns to its caller on RV64

  The exit releases the alternative stack and the last payload. The caller
  then owns the script stack with all of its blocks, whatever the result
  was.

  Checked claims:
  * `evalExit`: the return value and the status are those of the reference
    result. After a success the vector holds the reference stack.
  * The callee-saved registers and the stack pointer are restored.
  * `ended`: what follows the loop is thus only the state of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- The registers that the exit still needs. X8 holds the return value. -/
def Leaving (E : EvalCall) (value : Word) (r : Nat → Word) : Prop :=
  r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧ r 8 = value

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out value status back : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8} {rows : List StackRow}
  {u : State} {post : State → Prop} {result : Except ScriptError (List (List UInt8))}
  {altOut cur : Word} {altCap : Nat} {rest : List StackRow} {g r t : Nat → Word}
  {temp rs : List (Word × Nat)}

/-- They stay if a step keeps them. -/
theorem Leaving.keep (h : Leaving E value r) (same : ∀ j ∈ [2, 3, 4, 8], t j = r j) :
    Leaving E value t :=
  ⟨(same 2 (by simp)).trans h.1, (same 3 (by simp)).trans h.2.1,
    (same 4 (by simp)).trans h.2.2.1, (same 8 (by simp)).trans h.2.2.2⟩

/-- A step of the exit keeps all saved registers. -/
theorem Leaving.saved (h : Leaving E value r) (same : ∀ j ∈ 2 :: saved, t j = r j) :
    Leaving E value t :=
  h.keep fun j mem => same j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [CoreSha.saved])

/-- So does a call. -/
theorem Leaving.returned {pc : Word} {v : State} (h : Leaving E value g)
    (site : CallSite E.sp g pc v) : Leaving E value v.regs :=
  h.saved (List.forall_mem_cons.mpr ⟨site.top.trans h.1.symm, site.kept⟩)

/-- The epilogue in terms of the caller's state. -/
private theorem leave (fixed : EvalFixed p H lib S base start cell E)
    (cells : Cells u.mem E.sp E.cells) (stack : StackVector u.mem E.vec out cap rows)
    (even : out.toNat % 8 = 0) (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) k)
    (trail : ∃ news, HeapTrail H E.ranges start u.mem news ∧
      ∀ b ∈ stackBlocks out cap rows, b ∈ news)
    (pc : u.pc = evalEntry + 606) (regs : Leaving E (verdictWord result) u.regs)
    (status : readLE u.mem E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base start E mine k result out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have seen := fixed.frame.seen fixed.ses work
  rw [fixed.guard] at seen
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, site, memT, valueT⟩ := exitFrame (fixed.linked.work fixed.ses work)
    (fixed.frame.room fixed.ses) regs.1 regs.2.1 regs.2.2.1 seen
    (fun v mem => cells v (savedCells_sub v mem)) fixed.even
  exact .code path (next t ⟨site, valueT.trans regs.2.2.2, memT.symm ▸ status, items,
    memT.symm ▸ stack, even, short, memT.symm ▸ work, memT.symm ▸ trail⟩)

/-- After the alternative stack the payload is released. -/
private theorem lastFreed (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (pc : u.pc = evalEntry + 590) (regs : Leaving E (verdictWord result) u.regs)
    (status : readLE u.mem E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base start E mine k result out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  obtain ⟨news, trail, own⟩ := h.trail
  have listed : ∀ b ∈ stackBlocks out cap rows, b ∈ news := fun b mem =>
    own b (by simp [stageBlocks, mem])
  have stop := h.payload.stop
  rw [BitVec.add_assoc] at stop
  have work := h.work
  simp only [stageBlocks, List.append_nil, List.append_assoc] at work
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, memT, kept, reached⟩ := exitFree linked room' regs.1 h.payload.first stop
  replace regs := regs.saved kept
  refine .code path ?_
  by_cases null : old = 0
  · rw [ite_eq_left null] at reached
    have none : room = 0 := h.payload.null.mpr null
    rw [none, scriptBlocks, ite_eq_left rfl, List.nil_append] at work
    exact leave fixed (memT.symm ▸ h.cells) (memT.symm ▸ h.stack) h.even h.short
      (memT.symm ▸ work) ⟨news, memT.symm ▸ trail, listed⟩ reached regs (memT.symm ▸ status)
      items next
  · rw [ite_eq_right null] at reached
    obtain ⟨pcT, link, block, count⟩ := reached
    have some : room ≠ 0 := fun none => null (h.payload.null.mp none)
    rw [blocks_some some, List.singleton_append] at work
    rw [← memT] at work trail h
    have named : (old, room) ∈ news := own _ (by simp [stageBlocks, blocks_some some])
    have small := h.payload.small
    refine destroyBlock fixed.ses fixed.frame (by decide) ⟨pcT, rfl, link, regs.1, fun _ _ => rfl⟩
      (by decide) work (by omega) trail ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
      ⟨_, List.mem_append_right _ named, .refl⟩ block count fun v back keep2 work2 trail2 => ?_
    have outer : Apart (old, room) S := work.away _ List.mem_cons_self
    have apart := (List.pairwise_cons.mp work.apart).1
    have below : Part (callRange E.sp) E.range := E.slot 18446744073709547520#64 4096 (by decide)
    have away := h.away (below.trans fixed.frame.inside)
    have fitCells : ∀ o ∈ cellSlots E.cells, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by
      simp only [cellSlots, EvalCall.cells, List.map_cons, List.map_nil]
      decide
    have far : ∀ o ∈ [((18446744073709547520#64 : Word), 4096)], ∀ z ∈ cellSlots E.cells,
        SlotsApart o z := by
      simp only [cellSlots, EvalCall.cells, List.map_cons, List.map_nil]
      decide
    have cells := h.cells.keeps keep2 (fun q mem => work.owned
        ⟨S, List.mem_cons_self, (E.slots fitCells q mem).trans fixed.frame.inside⟩)
      (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
        ((E.slots fitCells z mem).trans fixed.frame.inside), spots_apart far⟩)
    have stack := h.stack.after keep2 (h.work.owned (r := (E.vec, 24))
        ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => Heap.block_owned (work.live b (by simp [mem])))
      (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
        List.forall_mem_singleton.mpr (fixed.apart.mono below)⟩)
      (List.forall_mem_cons.mpr ⟨h.stack.apartFront fun b mem => apart b (by simp [mem]),
        List.forall_mem_singleton.mpr away.1⟩)
      (List.forall_mem_cons.mpr ⟨fun b mem => apart b (by simp [stackBlocks, mem]),
        List.forall_mem_singleton.mpr fun b mem => away.2 b (by
          simp [stageBlocks, stackBlocks, mem])⟩)
    have errKept : readLE v.mem E.err 4 = readLE t.mem E.err 4 :=
      keep2.read (h.work.owned (r := (E.err, 4))
        ⟨S, List.mem_cons_self, fixed.errInside⟩) (Clear.apart (r := (E.err, 4))
          (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.errInside,
            List.forall_mem_singleton.mpr (fixed.errApart.mono below)⟩))
    exact leave fixed cells stack h.even h.short work2 ⟨_, trail2, listed⟩ back.pc
      (regs.returned back) (errKept.trans (memT.symm ▸ status)) items next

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

/-- One temporary block is released by a call from the exit. -/
private theorem blockFreed (fixed : EvalFixed p H lib S base start cell E) {a : Word} {j : Nat}
    (h : Stage H S base start E mine k u.mem n old room last out cap rows ((a, j) :: temp))
    (pc : u.pc = (HeapService.delete).base) (link : u.regs 1 = back)
    (regs : Leaving E value u.regs) (even : back.toNat % 2 = 0) (block : u.regs 10 = a)
    (count : u.regs 11 = word j) (short : j < 2 ^ 64)
    (next : ∀ v, CallSite E.sp u.regs back v → Leaving E value v.regs →
      readLE v.mem E.err 4 = readLE u.mem E.err 4 →
      (∃ rs, H.Keeps rs u.mem v.mem ∧ ∀ r ∈ rs, ∀ b ∈ temp, Apart r b) →
      Stage H S base start E mine k v.mem n old room last out cap rows temp →
      Served p lib post v) : Served p lib post u := by
  refine h.destroy fixed ⟨pc, rfl, link, regs.1, fun _ _ => rfl⟩ even block count short
    fun v site keep h2 => ?_
  have pairs := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp h.work.apart).1).2.1).2.1
  have apart := (List.pairwise_cons.mp pairs).1
  have outer : Apart (a, j) S := h.work.away _ (by simp [stageBlocks])
  have below : Part (callRange E.sp) E.range := E.slot 18446744073709547520#64 4096 (by decide)
  have low := h.away (below.trans fixed.frame.inside)
  have err := keep.read (h.work.owned (r := (E.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩)
    (Clear.apart (r := (E.err, 4)) (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.errInside,
      List.forall_mem_singleton.mpr (fixed.errApart.mono below)⟩))
  refine next v site (regs.returned site) err ⟨_, keep, List.forall_mem_cons.mpr ⟨apart,
    List.forall_mem_singleton.mpr fun b mem => low.2 b (by simp [stageBlocks, mem])⟩⟩ h2

/-- The headers behind the first one are aligned too. -/
private theorem next_even (even : cur.toNat % 8 = 0) : (cur + 24#64).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  change (cur.toNat + 24) % 2 ^ 64 % 8 = 0
  omega

/-- The loop over the elements of the alternative stack. -/
private theorem rowsFreed (fixed : EvalFixed p H lib S base start cell E) (small : altCap ≤ 8000512)
    (next : ∀ v, Stage H S base start E mine k v.mem n old room last out cap rows
        (scriptBlocks altOut (24 * altCap)) → v.pc = evalEntry + 570 → Leaving E value v.regs →
      v.regs 25 = altOut → readLE v.mem E.err 4 = status → Served p lib post v)
    (first : E.altFirst = altOut) :
    ∀ (rest : List StackRow) (u : State) (cur : Word),
      Stage H S base start E mine k u.mem n old room last out cap rows
        (rowBlocks rest ++ scriptBlocks altOut (24 * altCap)) →
      RowsAt u.mem cur rest → Part (cur, 24 * rest.length) (altOut, 24 * altCap) →
      cur.toNat % 8 = 0 → rest.length ≤ altCap → rest ≠ [] → u.pc = evalEntry + 542 →
      Leaving E value u.regs → u.regs 25 = cur + word (24 * rest.length) → u.regs 26 = cur →
      readLE u.mem E.err 4 = status → Served p lib post u := by
  intro rest
  induction rest with
  | nil => exact fun _ _ _ _ _ _ _ some => absurd rfl some
  | cons row rest ih =>
    intro u cur h here part even fit _ pc regs r25 r26 err
    have length : (row :: rest).length = rest.length + 1 := rfl
    -- from the end of the release of this element on
    have after : ∀ v, Stage H S base start E mine k v.mem n old room last out cap rows
          (rowBlocks rest ++ scriptBlocks altOut (24 * altCap)) →
        RowsAt v.mem (cur + 24#64) rest → v.pc = evalEntry + 562 → Leaving E value v.regs →
        v.regs 25 = cur + word (24 * (row :: rest).length) → v.regs 26 = cur →
        readLE v.mem E.err 4 = status → Served p lib post v := by
      intro v h here pc regs r25 r26 err
      have linked := fixed.linked.work fixed.ses h.work
      have room' := fixed.frame.room fixed.ses
      have outer := h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
      have end_ : cur + word (24 * (row :: rest).length) =
          cur + 24#64 + word (24 * rest.length) := by
        rw [length, Nat.mul_add_one, Nat.add_comm, ← X86.Counts.add, BitVec.add_assoc]
      obtain ⟨pcE, r, m⟩ := v
      dsimp only at *
      subst pc
      obtain ⟨t, path, memT, kept, t26, reached⟩ := exitNext linked room' regs.1
        (r25.trans end_) r26 (outer.trans first)
      replace regs := regs.keep kept
      refine .code path ?_
      by_cases done : rest = []
      · subst done
        rw [ite_eq_left (by simp)] at reached
        exact next t (memT.symm ▸ by simpa [rowBlocks] using h) reached.1 regs reached.2
          (memT.symm ▸ err)
      · have some := List.length_pos_iff.mpr done
        have more : cur + 24#64 ≠ cur + 24#64 + word (24 * rest.length) := by
          intro same
          have zero : word (24 * rest.length) = 0#64 := by
            have := congrArg (fun x => x - (cur + 24#64)) same
            simpa [BitVec.add_comm (cur + 24#64)] using this.symm
          have := congrArg BitVec.toNat zero
          rw [X86.Counts.value (by omega)] at this
          change 24 * rest.length = 0 at this
          omega
        rw [ite_eq_right more] at reached
        have inside : Part (cur + 24#64, 24 * rest.length) (altOut, 24 * altCap) := by
          refine Part.trans (Part.at_ (s := (cur, 24 * (row :: rest).length)) 24#64 _ ?_) part
          rw [length]
          change 24 + _ ≤ _
          omega
        exact ih t (cur + 24#64) (memT.symm ▸ h) (memT.symm ▸ here) inside (next_even even)
          (by omega) done reached.1 regs reached.2 t26 (memT.symm ▸ err)
    have linked := fixed.linked.work fixed.ses h.work
    have head := here 0 (Nat.zero_lt_succ _)
    have tail : RowsAt u.mem (cur + 24#64) rest := by
      intro i lt
      have := here (i + 1) (by simpa using lt)
      rwa [show cur + word (24 * (i + 1)) = cur + 24#64 + word (24 * i) by
        rw [Nat.mul_add_one, Nat.add_comm, ← X86.Counts.add, BitVec.add_assoc]] at this
    have inside : Part (cur + 24#64, 24 * rest.length) (altOut, 24 * altCap) := by
      refine Part.trans (Part.at_ (s := (cur, 24 * (row :: rest).length)) 24#64 _ ?_) part
      rw [length]
      change 24 + _ ≤ _
      omega
    have block : (altOut, 24 * altCap) ∈ stageBlocks old room out cap rows
        (rowBlocks (row :: rest) ++ scriptBlocks altOut (24 * altCap)) ++ mine := by
      rw [blocks_some (by omega)]
      simp [stageBlocks]
    have read : Span p.readable cur 24 :=
      fixed.ses.readable h.work (r := (cur, 24)) ⟨_, List.mem_cons_of_mem _ block,
        (Part.head (by rw [length]; omega)).trans part⟩
    have stop := head.stop
    have first' := head.first
    simp only [Nat.mul_zero, List.getElem_cons_zero, show word 0 = 0#64 from rfl,
      BitVec.add_zero] at head stop first'
    have rowSmall := head.small
    obtain ⟨pcE, r, m⟩ := u
    dsimp only at *
    subst pc
    obtain ⟨t, path, memT, kept, reached⟩ := exitRow linked r26 read even first' stop
    replace regs := regs.saved kept
    replace r25 := (kept 25 (by simp [CoreSha.saved])).trans r25
    replace r26 := (kept 26 (by simp [CoreSha.saved])).trans r26
    refine .code path ?_
    by_cases zero : row.ptr = 0
    · rw [ite_eq_left zero] at reached
      have none : row.cap = 0 := head.null.mpr zero
      have same : rowBlocks (row :: rest) = rowBlocks rest := by
        simp [rowBlocks, StackRow.blocks, scriptBlocks, none]
      rw [same] at h
      exact after t (memT.symm ▸ h) (memT.symm ▸ tail) reached regs r25 r26 (memT.symm ▸ err)
    · rw [ite_eq_right zero] at reached
      obtain ⟨pcT, link, s10, s11⟩ := reached
      have some : row.cap ≠ 0 := fun none => zero (head.null.mp none)
      have split : rowBlocks (row :: rest) ++ scriptBlocks altOut (24 * altCap) =
          (row.ptr, row.cap) :: (rowBlocks rest ++ scriptBlocks altOut (24 * altCap)) := by
        simp [rowBlocks, StackRow.blocks, blocks_some some]
      rw [split, ← memT] at h
      rw [← memT] at tail err
      refine blockFreed fixed h pcT link regs (by decide) s10 s11 (by omega)
        fun v back regsV errV keeps h2 => ?_
      obtain ⟨rs, keep, gap⟩ := keeps
      exact after v h2 (rowsKept h (fun b mem => List.mem_cons_of_mem _ mem) inside (by omega) small
        tail keep gap) back.pc regsV ((back.kept 25 (by simp [CoreSha.saved])).trans r25)
          ((back.kept 26 (by simp [CoreSha.saved])).trans r26) (errV.trans err)

/-- From the common exit back to the caller. -/
theorem evalExit {s : ExecState} {L : Layout} {z : Word} {result : Except ScriptError ExecState}
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Between H S base start (E.at_ z) mine k u.mem s L)
    (exit : AtExit E L u) (value : u.regs 8 = verdictWord result)
    (status : readLE u.mem E.err 4 = statusOf result) (same : ∀ s', result = .ok s' → s = s')
    (next : ∀ v out cap rows, EvalDone p H S base start E mine k (result.map (·.stack)) out cap
      rows v → Served p lib post v) : Served p lib post u := by
  have fixed' : EvalFixed p H lib S base start cell ((E.at_ z).during s L) := (fixed.at_ z).during
  have small := h.alt.small
  have fits := h.alt.fits
  -- the payload and the epilogue
  have last (v : State) (stage : Stage H S base start ((E.at_ z).during s L) mine k v.mem s.opCount
      L.old L.room L.last L.out L.cap L.rows []) (pc : v.pc = evalEntry + 590)
      (regs : Leaving E (verdictWord result) v.regs)
      (err : readLE v.mem E.err 4 = statusOf result) : Served p lib post v := by
    refine lastFreed (result := result.map fun s : ExecState => s.stack) fixed' stage pc
      ⟨regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.trans ?_⟩ (err.trans ?_)
      (fun stack eq => ?_) fun v done => next v _ _ _
        ⟨done.site, done.value, done.status, done.items, done.stack, done.even, done.short,
          done.work, done.trail⟩
    · cases result <;> rfl
    · cases result <;> rfl
    · cases result with
      | error e => cases eq
      | ok s' =>
        cases eq
        exact h.items.trans (congrArg _ (same s' rfl))
  -- the outer block of the alternative stack
  have outer (v : State) (stage : Stage H S base start ((E.at_ z).during s L) mine k v.mem
      s.opCount L.old L.room L.last L.out L.cap L.rows (scriptBlocks L.altOut (24 * L.altCap)))
      (pc : v.pc = evalEntry + 570)
      (regs : Leaving ((E.at_ z).during s L) (verdictWord result) v.regs)
      (s25 : v.regs 25 = L.altOut) (err : readLE v.mem E.err 4 = statusOf result) :
      Served p lib post v := by
    have linked := fixed'.linked.work fixed'.ses stage.work
    have stop := stage.cells (352#64, 8, L.altOut + word (24 * L.altCap))
      (by simp [EvalCall.cells, EvalCall.during])
    obtain ⟨pcE, r, m⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨t, path, memT, kept, reached⟩ := exitOuter linked (fixed'.frame.room fixed'.ses) regs.1
      s25 stop
    replace regs := regs.saved kept
    refine .code path ?_
    by_cases zero : L.altOut = 0
    · rw [ite_eq_left zero] at reached
      have none : L.altCap = 0 := h.alt.null.mpr zero
      rw [none, scriptBlocks, ite_eq_left rfl] at stage
      exact last t (memT.symm ▸ stage) reached regs (memT.symm ▸ err)
    · rw [ite_eq_right zero] at reached
      obtain ⟨pcT, link, s10, s11⟩ := reached
      have some : L.altCap ≠ 0 := fun none => zero (h.alt.null.mp none)
      rw [blocks_some (by omega), ← memT] at stage
      exact blockFreed fixed' stage pcT link regs (by decide) s10 s11 (by omega)
        fun v back regsV errV _ stage => last v stage back.pc regsV
          (errV.trans (memT.symm ▸ err))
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
  have rowsFreed := rowsFreed (value := verdictWord result) (status := statusOf result) fixed'
    small outer rfl
  obtain ⟨pc, top, global, thread, r25, r26⟩ := exit
  rcases pc with pc | ⟨pc, none⟩
  swap
  · rw [none] at start_ r25
    exact outer u (by simpa [rowBlocks] using start_) pc ⟨top, global, thread, value⟩
      (by rw [r25]; simp) status
  obtain ⟨pcE, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, memT⟩ := exitStart linked r25 r26
  have leaving : Leaving ((E.at_ z).during s L) (verdictWord result) t.regs :=
    ⟨regs ▸ top, regs ▸ global, regs ▸ thread, regs ▸ value⟩
  refine .code path ?_
  by_cases none : L.altRows = []
  · rw [ite_eq_left (by simp [none])] at pcT
    rw [none] at start_ r25
    exact outer t (memT.symm ▸ by simpa [rowBlocks] using start_) pcT leaving
      (by rw [regs, r25]; simp) (memT.symm ▸ status)
  · have some := List.length_pos_iff.mpr none
    have more : L.altOut ≠ L.altOut + word (24 * L.altRows.length) := by
      intro same
      have zero : word (24 * L.altRows.length) = 0#64 := by
        have := congrArg (fun x => x - L.altOut) same
        simpa [BitVec.add_comm L.altOut] using this.symm
      have := congrArg BitVec.toNat zero
      rw [X86.Counts.value (by omega)] at this
      change 24 * L.altRows.length = 0 at this
      omega
    rw [ite_eq_right more] at pcT
    exact rowsFreed L.altRows t L.altOut (memT.symm ▸ start_) (memT.symm ▸ h.alt.rows)
      (.head (by omega)) h.altEven fits none pcT leaving (regs ▸ r25) (regs ▸ r26)
      (memT.symm ▸ status)

/-- What follows the loop is only the state of the caller. -/
theorem ended {result : Except ScriptError ExecState}
    (fixed : EvalFixed p H lib S base start cell E)
    (next : ∀ v out cap rows, EvalDone p H S base start E mine k (result.map (·.stack)) out cap
      rows v → Served p lib post v) : Ended p H lib post S base start E mine k result :=
  fun _ _ _ _ exit value status same h => evalExit fixed h exit value status same next

end BtcLean.Impl.ISA.RV64.CoreEval

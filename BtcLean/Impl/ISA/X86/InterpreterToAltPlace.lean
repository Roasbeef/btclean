import BtcLean.Impl.ISA.X86.InterpreterDupCopy
import BtcLean.Impl.ISA.X86.InterpreterToAltCopyCode
import BtcLean.Impl.ISA.X86.InterpreterToAltGrow

/-!
  # A copy to an alternative stack with room on x86-64

  OP_TOALTSTACK builds the new element in place. The header of the
  alternative stack changes only at the end.

  Checked claims:
  * `altPlace`: the handler reaches the removal of the top element of the
    main stack with a copy of it on the alternative stack. It uses at most
    one request.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start before m heap : Memory} {fs b : Word} {E : EvalCall}
  {mine rs : List (Word × Nat)} {k j n : Nat} {front : List StackRow} {row : StackRow}
  {s : ExecState} {L : Layout} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The slots that the copy may change. -/
def altSlots : List (Word × Nat) := [(18446744073709547512#64, 4104), (328#64, 8)]

/-- Everything that the copy may change. -/
def altRanges (E : EvalCall) (L : Layout) : List (Word × Nat) :=
  (nextPlace L.altOut L.altRows, 24) :: spots E.sp altSlots

/-- The storage during the copy. The block at `b` is for the contents. -/
structure AltCopy {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base before : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (L : Layout) (b : Word) (n : Nat)
    (m : Memory) : Prop where
  /-- The blocks. -/
  work : HeapWork H S base m (scriptBlocks b n ++ (L.blocks ++ (L.altBlocks ++ mine))) k
  /-- The changes since the start of the copy. -/
  trail : HeapTrail H (altRanges E L) before m (scriptBlocks b n)

/-- The next header lies in the outer block of the alternative stack. -/
theorem Between.altHeader (h : Between H S base start E mine k m s L)
    (some : L.altRows.length < L.altCap) :
    ∃ q ∈ L.altBlocks, Part (nextPlace L.altOut L.altRows, 24) q := by
  obtain ⟨b, mem, part⟩ := h.alt.header some
  exact ⟨b, List.mem_append_left _ mem, part⟩

/-- Every range of the copy is on the shared stack or in the alternative
stack. -/
private theorem altRanges_inside (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k m s L) (some : L.altRows.length < L.altCap) :
    ∀ r ∈ altRanges E L, Part r S ∨ ∃ q ∈ L.altBlocks, Part r q :=
  List.forall_mem_cons.mpr ⟨.inr (h.altHeader some), fun r mem => .inl
    ((E.slots (os := altSlots) (by decide) r mem).trans fixed.frame.inside)⟩

/-- Stores to these ranges and to the new block. -/
private theorem AltCopy.step (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k before s L) (some : L.altRows.length < L.altCap)
    (c : AltCopy H S base before E mine j L b n m) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, ∃ q ∈ altRanges E L ++ scriptBlocks b n, Part r q) :
    AltCopy H S base before E mine j L b n heap := by
  have covered : ∀ r ∈ rs, ∃ q ∈ S :: (scriptBlocks b n ++ (L.blocks ++ (L.altBlocks ++ mine))),
      Part r q := by
    intro r mem
    obtain ⟨q, own, part⟩ := inside r mem
    rcases List.mem_append.mp own with own | own
    · rcases altRanges_inside fixed h some q own with part' | ⟨z, own', part'⟩
      · exact ⟨S, List.mem_cons_self, part.trans part'⟩
      · exact ⟨z, by simp [own'], part.trans part'⟩
    · exact ⟨q, by simp [own], part⟩
  exact ⟨c.work.changes keep covered,
    c.trail.changes keep (fun q mem => c.work.owned (covered q mem)) inside⟩

/-- The top element of the main stack is still in place. -/
private theorem AltCopy.source (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k before s L) (some : L.altRows.length < L.altCap)
    (rows : L.rows = front ++ [row]) (c : AltCopy H S base before E mine j L b n m) :
    readLE m (nextPlace L.out front) 8 = row.ptr ∧
      readLE m (nextPlace L.out front + 8#64) 8 = row.ptr + word row.bytes.length ∧
      ShaReply.argument m row.ptr (word row.bytes.length) = row.bytes := by
  have clear := h.altItem rows (altRanges_inside fixed h some)
  obtain ⟨ownHead, ownBytes⟩ := h.topOwned rows
  have at_ := h.stage.stack.rows front.length (by simp [rows])
  have same : L.rows[front.length]'(by simp [rows]) = row := by simp [rows]
  rw [same] at at_
  have small := h.stage.short row (by simp [rows])
  have header : Clear (altRanges E L) (nextPlace L.out front) 24 :=
    Clear.apart (r := (nextPlace L.out front, 24)) fun r mem => (clear r mem).1
  have value : (word row.bytes.length).toNat = row.bytes.length := Counts.value (by omega)
  have keep := c.trail.keeps
  refine ⟨(keep.read (ownHead.head 8 (by decide)) (by simpa using header.field 0 8 (by decide))
    ).trans at_.first, (keep.read (ownHead.field 8 8 (by decide)) (header.field 8 8 (by decide))
    ).trans at_.last, (keep.argument (value.symm ▸ ownBytes) ?_).trans at_.data⟩
  rw [value]
  exact Clear.apart (r := (row.ptr, row.bytes.length)) fun r mem => (clear r mem).2

/-- What follows the copy: the alternative stack has the new element, and the
handler goes on with the main stack. -/
def AltPushed (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) (s : ExecState) (L : Layout) (bytes : List UInt8) :
    Prop :=
  ∀ v out cap rows, EvalSite fs E (evalEntry + 4452) v →
    Between H S base start E mine k v.mem { s with altStack := bytes :: s.altStack }
      { L with altOut := out, altCap := cap, altRows := rows } → Served p lib post v

/-- The end of the element and the end of the alternative stack are
stored. -/
private theorem altFinish (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k before s L) (some : L.altRows.length < L.altCap)
    {bytes : List UInt8} (c : AltCopy H S base before E mine j L b bytes.length u.mem)
    (site : EvalSite fs E (evalEntry + 4434) u) (at_ : u.regs 3 = nextPlace L.altOut L.altRows)
    (ended : u.regs 15 = nextPlace L.altOut L.altRows) (block : u.regs 1 = b)
    (size : u.regs 13 = word bytes.length) (short : bytes.length ≤ 520)
    (null : bytes.length = 0 ↔ b = 0)
    (first : readLE u.mem (nextPlace L.altOut L.altRows) 8 = b)
    (stop : readLE u.mem (nextPlace L.altOut L.altRows + 16#64) 8 = b + word bytes.length)
    (data : ShaReply.argument u.mem b (word bytes.length) = bytes)
    (next : AltPushed p H lib post S base start fs E mine j s L bytes) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses c.work
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨q, listed, part⟩ := h.altHeader some
  have own : q ∈ scriptBlocks b bytes.length ++ (L.blocks ++ (L.altBlocks ++ mine)) := by
    simp [listed]
  have write : UserSpan p.writable (nextPlace L.altOut L.altRows) 24 :=
    fixed.ses.writable c.work (r := (nextPlace L.altOut L.altRows, 24))
      ⟨q, List.mem_cons_of_mem _ own, part⟩ (by decide : 24 < 2 ^ 47)
  have outer : Apart (nextPlace L.altOut L.altRows, 24) S := (c.work.away q own).mono part
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, keep, first', last', stop', end'⟩ :=
    toAltPublish (f := f) (fs := fsV) linked room top frame at_ ended block size write
      (outer.mono_right fixed.frame.inside)
  have done : AltCopy H S base before E mine j L b bytes.length t.mem :=
    c.step fixed h some keep (List.forall_mem_cons.mpr ⟨⟨_, by simp [altRanges], .refl⟩,
      List.forall_mem_singleton.mpr ⟨(E.sp + 328#64, 8), by simp [altRanges, altSlots, spots],
        .refl⟩⟩)
  have data' : ShaReply.argument t.mem b (word bytes.length) = bytes := by
    refine (keep.argument ?_).trans data
    rw [Counts.value (n := bytes.length) (by omega)]
    by_cases none : bytes.length = 0
    · rw [none]
      exact fun _ _ i lt => absurd lt (Nat.not_lt_zero i)
    have mem : (b, bytes.length) ∈ scriptBlocks b bytes.length := by simp [blocks_some none]
    refine Clear.apart (r := (b, bytes.length)) (List.forall_mem_cons.mpr
      ⟨((List.pairwise_append.mp c.work.apart).2.2 _ mem q (by simp [listed])).symm.mono part,
        List.forall_mem_singleton.mpr ?_⟩)
    exact ((c.work.away _ (List.mem_append_left _ mem)).mono_right
      (fixed.frame.slot 328#64 8 (by decide))).symm
  have total := done.trail.keeps
  have inner := E.slots (os := altSlots) (by decide)
  have slot (o : Word) (fit : (o + 65760#64).toNat + 8 ≤ 67616)
      (gap : ∀ z ∈ altSlots, SlotsApart z (o, 8)) :
      readLE t.mem (E.sp + o) 8 = readLE before (E.sp + o) 8 :=
    total.read (h.stage.work.owned (r := (E.sp + o, 8)) ⟨S, List.mem_cons_self,
        fixed.frame.slot o 8 fit⟩) (Clear.apart (r := (E.sp + o, 8)) (List.forall_mem_cons.mpr
      ⟨outer.mono_right (fixed.frame.slot o 8 fit), fun r mem => spots_apart (zs := [(o, 8)])
        (by simpa using gap) r mem _ (by simp [spots])⟩))
  have side (z : Word × Nat) (mem : z ∈ L.altBlocks) : z ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have low (r : Word × Nat) (mem : r ∈ spots E.sp altSlots) (z : Word × Nat)
      (mem' : z ∈ L.altBlocks) : Apart r z :=
    ((h.stage.work.away z (side z mem')).mono_right
      ((inner r mem).trans fixed.frame.inside)).symm
  have behind : Apart (nextPlace L.altOut L.altRows, 24) (headerRange L.altOut L.altRows) := by
    have := h.alt.small
    have value : (word (24 * L.altRows.length)).toNat = 24 * L.altRows.length :=
      Counts.value (by omega)
    exact Apart.behind (word (24 * L.altRows.length)) (by rw [value]) (by rw [value]; omega)
  have new : StackVector t.mem (E.sp + 320#64) L.altOut L.altCap
      (L.altRows ++ [⟨b, bytes.length, bytes⟩]) := by
    refine .snoc ((slot 320#64 (by decide) (by decide)).trans h.alt.first) ?_ ?_ some h.alt.small
      (fun eq => ?_) (h.alt.kept total (fun z mem => Heap.block_owned (h.stage.work.live z
        (side z mem))) (List.forall_mem_cons.mpr ⟨behind, fun r mem => h.alt.apartFront fun z
          mem' => low r mem z mem'⟩) (List.forall_mem_cons.mpr ⟨?_, fun r mem z mem' =>
            low r mem z (List.mem_append_right _ mem')⟩))
      ⟨first'.trans first, last', stop'.trans stop, le_refl _, by dsimp only; omega, null, data'⟩
    · rw [BitVec.add_assoc]
      refine end'.trans ?_
      rw [nextPlace, BitVec.add_assoc]
      exact congrArg (L.altOut + ·) (Counts.add (24 * L.altRows.length) 24)
    · have := h.alt.stop
      rw [BitVec.add_assoc] at this ⊢
      exact (slot 336#64 (by decide) (by decide)).trans this
    · have := h.alt.null.mpr eq
      omega
    · obtain ⟨z, mem, part'⟩ := h.alt.header some
      have pairs := (List.pairwise_append.mp (List.pairwise_append.mp h.stage.work.apart).2.1).1
      exact fun y mem' => ((List.pairwise_append.mp pairs).2.2 z mem y mem').mono part'
  obtain ⟨news, local_, own'⟩ := h.trail
  refine .code path (next t L.altOut L.altCap _ ⟨pcT, topT, frameT, scriptT.trans script, tlsT,
    path.direction.trans df⟩ (h.withAlt (os := altSlots) fixed exec total ?_ (by decide) (by decide)
      new ?_ ?_ (done.work.perm ?_) ⟨_, local_.trans done.trail ?_, ?_⟩))
  · exact List.forall_mem_cons.mpr ⟨.inr ⟨q, List.mem_append_left _ listed, part⟩,
      fun r mem => .inl mem⟩
  · intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.altShort r mem
    · exact List.mem_singleton.mp mem ▸ short
  · rw [stackItems_snoc, h.altItems]
  · have := List.perm_append_comm_assoc (scriptBlocks b bytes.length)
      (L.blocks ++ L.altBlocks) mine
    simpa only [Layout.altBlocks, stackBlocks, rowBlocks_snoc, StackRow.blocks,
      List.append_assoc] using this
  · exact List.forall_mem_cons.mpr ⟨⟨q, List.mem_append_right _ (own' q
      (List.mem_append_right _ listed)), part⟩, fun r mem => ⟨E.range, by simp [EvalCall.ranges],
        inner r mem⟩⟩
  · intro z mem
    simp only [stackBlocks, rowBlocks_snoc, List.mem_append] at mem ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inr (own' z (List.mem_append_left _ mem))
    · exact .inr (own' z (List.mem_append_right _ (List.mem_append_left _ mem)))
    · exact .inr (own' z (List.mem_append_right _ (List.mem_append_right _ mem)))
    · exact .inl mem

/-- The new block gets its place in the header and the contents. -/
private theorem altFill (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k before s L) (some : L.altRows.length < L.altCap)
    (rows : L.rows = front ++ [row])
    (c : AltCopy H S base before E mine j L b row.bytes.length u.mem)
    (site : EvalSite fs E (evalEntry + 4380) u) (at_ : u.regs 3 = nextPlace L.altOut L.altRows)
    (ended : u.regs 15 = nextPlace L.altOut L.altRows) (block : u.regs 1 = b)
    (from_ : u.regs 13 = nextPlace L.out front) (size : u.regs 14 = word row.bytes.length)
    (null : row.bytes.length = 0 ↔ b = 0)
    (next : AltPushed p H lib post S base start fs E mine j s L row.bytes) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses c.work
  have short := h.stage.short row (by simp [rows])
  have stage := h.stage
  rw [rows] at stage
  have fixed' := fixed.during (s := s) (L := L)
  obtain ⟨-, -, -, header, -, -⟩ := stage.top fixed'
  obtain ⟨contents, contentsAway⟩ := stage.topSpan fixed'
  obtain ⟨q, listed, part⟩ := h.altHeader some
  have own : q ∈ scriptBlocks b row.bytes.length ++ (L.blocks ++ (L.altBlocks ++ mine)) := by
    simp [listed]
  have write : UserSpan p.writable (nextPlace L.altOut L.altRows) 24 :=
    fixed.ses.writable c.work (r := (nextPlace L.altOut L.altRows, 24))
      ⟨q, List.mem_cons_of_mem _ own, part⟩ (by decide : 24 < 2 ^ 47)
  have outer : Apart (nextPlace L.altOut L.altRows, 24) S := (c.work.away q own).mono part
  have apart := (h.altItem rows (altRanges_inside fixed h some) _ List.mem_cons_self).1
  have named (pos : row.bytes.length ≠ 0) :
      (b, row.bytes.length) ∈ scriptBlocks b row.bytes.length := by simp [blocks_some pos]
  have into (pos : row.bytes.length ≠ 0) : UserSpan p.writable b row.bytes.length :=
    fixed.ses.writable c.work (r := (b, row.bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (named pos)), .refl⟩ (by dsimp only; omega)
  obtain ⟨begin_, end_, -⟩ := c.source fixed h some rows
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, first, stop, rest⟩ := toAltFill (f := f) (fs := fsV) linked room
    top at_ from_ block size write header apart begin_ end_ short
    (fun pos => by simpa using contents.field 0 1 (by omega))
    (fun pos => by simpa using (into (by omega)).field 0 1 (by omega))
  have dfT := path.direction.trans df
  refine .code path ?_
  have placed : AltCopy H S base before E mine j L b row.bytes.length heap :=
    c.step fixed h some keep (List.forall_mem_singleton.mpr ⟨_, by simp [altRanges], .refl⟩)
  have data := (placed.source fixed h some rows).2.2
  -- Changes of the block and of the stack below the body miss the header.
  have quiet {m' : Memory} (keep' : Changes ((b, row.bytes.length) ::
      spots E.sp [(18446744073709547512#64, 4104)]) heap m') (pos : row.bytes.length ≠ 0)
      (o : Word) (fit : o.toNat + 8 ≤ 24) : readLE m' (nextPlace L.altOut L.altRows + o) 8 =
        readLE heap (nextPlace L.altOut L.altRows + o) 8 := by
    have sub := Part.at_ (s := (nextPlace L.altOut L.altRows, 24)) o 8 fit
    refine keep'.read (Clear.apart (r := (nextPlace L.altOut L.altRows + o, 8))
      (List.forall_mem_cons.mpr ⟨((List.pairwise_append.mp c.work.apart).2.2 _ (named pos) q
        (by simp [listed])).mono_right (sub.trans part), List.forall_mem_singleton.mpr ?_⟩))
    exact ((outer.mono sub).mono_right (fixed.frame.slot _ 4104 (by decide))).symm
  by_cases few : row.bytes.length ≤ 1
  · simp only [few, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, topT, keptT, r1, same⟩ := rest
    rw [calleeSaved_all] at keptT
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptT
    by_cases none : row.bytes.length = 0
    · simp only [none, ↓reduceIte] at same
      exact altFinish fixed exec h some (same.symm ▸ placed) ⟨pcT, topT, keptT.2.1.trans frame,
        keptT.2.2.1.trans script, tlsT, dfT⟩ (keptT.1.trans at_) (keptT.2.2.2.2.2.trans ended) r1
        keptT.2.2.2.1 short null (same.symm ▸ first) (same.symm ▸ stop)
        (by
          have nil := List.length_eq_zero_iff.mp none
          rw [nil]
          simp [ShaReply.argument, word]) next
    · simp only [none, ↓reduceIte] at same
      have one : row.bytes.length = 1 := by omega
      have byte : Changes ((b, row.bytes.length) :: spots E.sp [(18446744073709547512#64, 4104)])
          heap t.mem := by
        rw [same]
        exact .store (off := 0) List.mem_cons_self (by omega) (by simp) _ _
      have keep0 := quiet byte none 0#64 (by decide)
      rw [BitVec.add_zero] at keep0
      exact altFinish fixed exec h some (placed.step fixed h some byte (List.forall_mem_cons.mpr
          ⟨⟨_, List.mem_append_right _ (named none), .refl⟩, List.forall_mem_singleton.mpr
            ⟨(E.sp + 18446744073709547512#64, 4104), by simp [altRanges, altSlots, spots], .refl⟩⟩))
        ⟨pcT, topT, keptT.2.1.trans frame,
        keptT.2.2.1.trans script, tlsT, dfT⟩ (keptT.1.trans at_) (keptT.2.2.2.2.2.trans ended) r1
        keptT.2.2.2.1 short null (keep0.trans first)
        ((quiet byte none 16#64 (by decide)).trans stop) (by rw [same]; exact copied_byte one data)
        next
  simp only [few, ↓reduceIte] at rest
  obtain ⟨call, dst, src, count⟩ := rest
  have pos : row.bytes.length ≠ 0 := by omega
  have cover : ∀ q ∈ (b, row.bytes.length) :: spots E.sp [(18446744073709547512#64, 4104)],
      ∃ z ∈ altRanges E L ++ scriptBlocks b row.bytes.length, Part q z := List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_append_right _ (named pos), .refl⟩, List.forall_mem_singleton.mpr
      ⟨(E.sp + 18446744073709547512#64, 4104), by simp [altRanges, altSlots, spots], .refl⟩⟩
  have link : Changes ((b, row.bytes.length) :: spots E.sp [(18446744073709547512#64, 4104)])
      heap t.mem := (link_changes call).parts (List.forall_mem_singleton.mpr
    ⟨(E.sp + 18446744073709547512#64, 4104), by simp [spots], Part.offsets (by decide)⟩)
  have linkedT := placed.step fixed h some link cover
  refine copyBlock fixed.ses fixed.frame (by decide) (by decide) call dfT (by decide) linkedT.work
    (by omega) dst src count ⟨_, List.mem_append_left _ (named pos), .refl⟩ contents contentsAway
    fun v siteV result keepV dataV workV => ?_
  have moved : Changes ((b, row.bytes.length) :: spots E.sp [(18446744073709547512#64, 4104)])
      heap v.mem := link.trans (keepV.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self,
        .refl⟩, List.forall_mem_singleton.mpr ⟨(E.sp + 18446744073709547512#64, 4104),
          by simp [spots], Part.offsets (by decide)⟩⟩))
  have copied := placed.step fixed h some moved cover
  have keep0 := quiet moved pos 0#64 (by decide)
  rw [BitVec.add_zero] at keep0
  have keep16 := quiet moved pos 16#64 (by decide)
  have whole := dataV.trans (linkedT.source fixed h some rows).2.2
  have linkedV := fixed.linked.work fixed.ses workV
  have keptV := calleeSaved_all.mp siteV.kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨pcV, x, e, mV, fsV'⟩ := v
  obtain ⟨pcE, topV, -, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, same⟩ := toAltCopied (f := e) (fs := fsV') (r := x)
    linkedV
  refine .code pathZ (altFinish fixed exec h some (same.symm ▸ copied) ⟨pcZ, ?_, ?_, ?_, tlsZ,
    pathZ.direction.trans dfV⟩ ?_ ?_ ?_ ?_ short null (same.symm ▸ keep0.trans first)
    (same.symm ▸ keep16.trans stop) (same.symm ▸ whole) next) <;> rw [regs]
  · exact topV
  · exact keptV.2.1.trans frame
  · exact keptV.2.2.1.trans script
  · exact keptV.1.trans at_
  · exact keptV.2.2.2.2.2.trans ended
  · exact result
  · exact keptV.2.2.2.1

/-- The copy in place. -/
theorem altPlace (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine (k + 1) u.mem s L) (some : L.altRows.length < L.altCap)
    (rows : L.rows = front ++ [row]) (site : EvalSite fs E (evalEntry + 4311) u)
    (at_ : u.regs 3 = nextPlace L.altOut L.altRows) (from_ : u.regs 13 = nextPlace L.out front)
    (next : AltPushed p H lib post S base start fs E mine k s L row.bytes) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.stage.work
  have short := h.stage.short row (by simp [rows])
  have stage := h.stage
  rw [rows] at stage
  have fixed' := fixed.during (s := s) (L := L)
  obtain ⟨top_, -, -, header, -, -⟩ := stage.top fixed'
  obtain ⟨q, listed, part⟩ := h.altHeader some
  have own : q ∈ L.blocks ++ (L.altBlocks ++ mine) := by simp [listed]
  have write : UserSpan p.writable (nextPlace L.altOut L.altRows) 24 :=
    fixed.ses.writable h.stage.work (r := (nextPlace L.altOut L.altRows, 24))
      ⟨q, List.mem_cons_of_mem _ own, part⟩ (by decide : 24 < 2 ^ 47)
  have cap := h.alt.stop
  rw [BitVec.add_assoc] at cap
  have altEnd := h.alt.last
  rw [BitVec.add_assoc] at altEnd
  have small := h.alt.small
  have differ : nextPlace L.altOut L.altRows ≠ L.altOut + word (24 * L.altCap) := by
    intro eq
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
    rw [Counts.value (by omega), Counts.value (by omega)] at this
    omega
  have begun : AltCopy H S base u.mem E mine (k + 1) L 0 0 u.mem := by
    refine ⟨?_, ?_⟩ <;> rw [scriptBlocks_none]
    · exact h.stage.work
    · exact .start
  have h' := h.fewer
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, rest⟩ := toAltBlank (f := f) (fs := fsV) linked room top frame
    at_ from_ cap differ write header top_.first top_.last short
  have dfT := path.direction.trans df
  refine .code path ?_
  have placed := begun.step fixed h some keep (List.forall_mem_singleton.mpr
    ⟨_, by simp [altRanges], .refl⟩)
  by_cases none : row.bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, topT, keptT, r1, same⟩ := rest
    rw [calleeSaved_all] at keptT
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptT
    refine altFill fixed exec h some rows (b := 0) (j := k) ?_ ⟨pcT, topT, keptT.2.1.trans frame,
      keptT.2.2.1.trans script, tlsT, dfT⟩ (keptT.1.trans at_) keptT.2.2.2.2.2 r1
      (keptT.2.2.2.1.trans from_) (keptT.2.2.2.2.1.trans (by rw [none]; rfl))
      (by simp [none]) next
    rw [none, same]
    exact ⟨placed.work.fewer, placed.trail⟩
  simp only [none, ↓reduceIte] at rest
  obtain ⟨call, count⟩ := rest
  have links : ∀ q ∈ spots E.sp [(18446744073709551608#64, 8)],
      ∃ z ∈ altRanges E L ++ scriptBlocks 0 0, Part q z := List.forall_mem_singleton.mpr
    ⟨(E.sp + 18446744073709547512#64, 4104), by simp [altRanges, altSlots, spots],
      Part.offsets (by decide)⟩
  have linkedT := placed.step fixed h some (link_changes call) links
  have scratch : ∃ z ∈ altRanges E L, Part (callRange E.sp) z :=
    ⟨(E.sp + 18446744073709547512#64, 4104), by simp [altRanges, altSlots, spots],
      Part.head (by decide)⟩
  refine createBlock fixed.ses fixed.frame (by decide) (by decide) call dfT (by decide)
    linkedT.work linkedT.trail scratch count (by omega) (by unfold heapLimit; omega)
    fun v siteV nonnull keepV workV trailV => ?_
  have made : AltCopy H S base m E mine k L (v.regs 0) row.bytes.length v.mem := by
    refine ⟨?_, ?_⟩ <;> rw [blocks_some none]
    · exact workV
    · exact trailV
  have linkedV := fixed.linked.work fixed.ses workV
  have keptV := calleeSaved_all.mp siteV.kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  have altEndV : readLE v.mem (E.sp + 328#64) 8 = nextPlace L.altOut L.altRows := by
    have inS := fixed.frame.slot 328#64 8 (by decide)
    have below : ∀ o ∈ [((18446744073709547512#64 : Word), 4104)], SlotsApart o (328#64, 8) := by
      decide
    have low := below _ List.mem_cons_self
    refine (keepV.read (linkedT.work.owned (r := (E.sp + 328#64, 8)) ⟨S, List.mem_cons_self, inS⟩)
      (Clear.apart (r := (E.sp + 328#64, 8)) (List.forall_mem_singleton.mpr
        (low.spots.mono (Part.head (by decide)))))).trans ?_
    refine ((link_changes call).read (Clear.apart (r := (E.sp + 328#64, 8))
      (List.forall_mem_singleton.mpr (low.spots.mono (Part.offsets (by decide)))))).trans ?_
    exact (keep.read (Clear.apart (r := (E.sp + 328#64, 8)) (List.forall_mem_singleton.mpr
      (((h.stage.work.away q own).mono part).mono_right inS)))).trans altEnd
  obtain ⟨pcV, x, e, mV, fsV'⟩ := v
  obtain ⟨pcE, topV, -, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, same⟩ := toAltBlock (f := e) (fs := fsV') (r := x)
    linkedV room (keptV.2.1.trans frame) altEndV
  refine .code pathZ (altFill fixed exec h some rows (b := x 0) (j := k) (same.symm ▸ made) ⟨pcZ,
    ?_, ?_, ?_, tlsZ, pathZ.direction.trans dfV⟩ ?_ ?_ ?_ ?_ ?_
    ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ next) <;> rw [regs]
  · exact topV
  · exact keptV.2.1.trans frame
  · exact keptV.2.2.1.trans script
  · exact keptV.1.trans at_
  · rfl
  · rfl
  · exact keptV.2.2.2.1.trans from_
  · exact keptV.2.2.2.2.1

end BtcLean.Impl.ISA.X86.Interpreter

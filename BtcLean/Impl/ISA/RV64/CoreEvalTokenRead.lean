import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Impl.ISA.RV64.CoreEvalFetch
import BtcLean.Impl.ISA.RV64.CoreEvalRows
import BtcLean.Impl.ISA.RV64.CoreEvalToken

/-!
  # The loop reads one token on RV64

  This is the top of the loop of EvalScript. It calls the script reader on
  the rest of the script and returns to the checks of the token.

  Checked claims:
  * The reader returns the reference token for the bytes at the cursor.
  * The payload local holds the payload, and its old block is not lost.
  * At most one request is used, and the script stack does not change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out new back : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n j room cap cap' pos : Nat} {g : Nat → Word}
  {last data : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop}

/-- The script object is still in place. -/
theorem Stage.object (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    Core.Storage m E.script E.data E.code.length := by
  obtain ⟨news, trail, -⟩ := h.trail
  have clear : Clear E.ranges E.script 32 := Clear.apart (r := (E.script, 32)) fixed.objectClear
  have first := trail.keeps.read (fixed.objectOwned.head 8 (by decide)) (by
    simpa using clear.field 0 8 (by decide))
  have size := trail.keeps.read (fixed.objectOwned.field 28 4 (by decide))
    (clear.field 28 4 (by decide))
  have obj := fixed.object
  unfold Core.Storage at obj ⊢
  rw [show E.script + 28 = E.script + BitVec.ofNat 64 28 from rfl, size, first]
  exact obj

/-- The blocks of the state are apart from the script. -/
theorem Stage.scriptApart (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    ∀ b ∈ stageBlocks old room out cap rows temp, Apart b (E.data, E.code.length) := by
  obtain ⟨news, trail, own⟩ := h.trail
  intro b mem x hit both
  have taken := Heap.Owned.hit (r := (E.data, E.code.length)) fixed.owned both
  obtain ⟨r, mem', hits⟩ := trail.fresh b (own b mem) x hit taken
  exact fixed.clear r mem' x hits both

/-- The script bytes are still in place. -/
theorem Stage.scriptData (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    H.Owned m E.data E.code.length ∧
      ShaReply.argument m E.data (word E.code.length) = E.code := by
  obtain ⟨news, trail, -⟩ := h.trail
  have size : (word E.code.length).toNat = E.code.length :=
    X86.Counts.value (by have := fixed.fits; omega)
  have clear : Clear E.ranges E.data E.code.length :=
    Clear.apart (r := (E.data, E.code.length)) fixed.clear
  exact ⟨trail.keeps.owned fixed.owned clear,
    (trail.keeps.argument (size.symm ▸ fixed.owned) (size.symm ▸ clear)).trans fixed.bytes⟩

/-- The same call with another position of the script reader. -/
def EvalCall.at_ (E : EvalCall) (c : Word) : EvalCall := { E with cursor := c }

/-- The same call at another position of the script reader and with another
index of the current opcode. -/
def EvalCall.moved (E : EvalCall) (c : Word) (i : Nat) : EvalCall :=
  { E with cursor := c, position := i }

/-- The position is no part of the fixed facts. -/
theorem EvalFixed.moved (h : EvalFixed p H lib S base start cell E) (c : Word) (i : Nat) :
    EvalFixed p H lib S base start cell (E.moved c i) :=
  { h with
    ses := h.ses, frame := h.frame, guard := h.guard, even := h.even, inside := h.inside
    apart := h.apart, errInside := h.errInside, errApart := h.errApart, errVec := h.errVec
    errSome := h.errSome, vecEven := h.vecEven, errEven := h.errEven, objectEven := h.objectEven
    object := h.object, objectRead := h.objectRead, objectOwned := h.objectOwned
    objectClear := h.objectClear, read := h.read, owned := h.owned, clear := h.clear
    bytes := h.bytes, small := h.small }

/-- The same for the position of the script reader alone. -/
theorem EvalFixed.at_ (h : EvalFixed p H lib S base start cell E) (c : Word) :
    EvalFixed p H lib S base start cell (E.at_ c) := h.moved c E.position

/-- The variables that the script reader leaves alone. -/
def stillCells (E : EvalCall) : List (Word × Nat × Word) := E.cells.take 12 ++ E.cells.drop 13

/-- The payload local gets a new vector. -/
theorem Stage.payloadRead (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows [])
    (trail : HeapTrail H (tokenRanges E.sp old room) m heap (scriptBlocks new cap'))
    (work : HeapWork H S base heap
      (scriptBlocks new cap' ++ (stackBlocks out cap rows ++ [] ++ mine)) j)
    (payload : ByteVector heap (E.sp + 312#64) new cap' data) :
    Stage H S base start (E.at_ (readLE heap (E.sp + 208#64) 8)) mine j heap n new cap' data out
      cap rows [] := by
  have slots : ∀ r ∈ spots E.sp tokenSlots, Part r E.range := E.slots (by decide)
  have gap (os : List (Word × Nat)) (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520)
      (far : ∀ o ∈ tokenSlots, ∀ z ∈ os, SlotsApart o z) :
      ∀ r ∈ tokenRanges E.sp old room, ∀ q ∈ spots E.sp os, Apart r q := by
    intro r mem q mem'
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart far r mem q mem'
    · exact ((h.away ((E.slots fit q mem').trans fixed.frame.inside)).2 r
        (List.mem_append_left _ mem)).symm
  have own (os : List (Word × Nat)) (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) :
      ∀ q ∈ spots E.sp os, H.Owned m q.1 q.2 := fun q mem =>
    h.work.owned ⟨S, List.mem_cons_self, (E.slots fit q mem).trans fixed.frame.inside⟩
  have pairs := (List.pairwise_append.mp h.work.apart).1
  rw [stageBlocks] at pairs
  have first := (List.pairwise_append.mp pairs).2.2
  have vec : ∀ r ∈ tokenRanges E.sp old room, Apart r (E.vec, 24) := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact fixed.apart.mono (slots r mem)
    · exact ((h.away fixed.inside).2 r (List.mem_append_left _ mem)).symm
  have rowsApart : ∀ r ∈ tokenRanges E.sp old room, ∀ b ∈ stackBlocks out cap rows,
      Apart r b := by
    intro r mem b mem'
    have mem2 : b ∈ stackBlocks out cap rows ++ [] := by simpa using mem'
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.away ((slots r mem).trans fixed.frame.inside)).2 b (List.mem_append_right _ mem2)
    · exact first r mem b mem2
  obtain ⟨news, before, listed⟩ := h.trail
  have fit : ∀ o ∈ cellSlots (stillCells E), (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by
    simp only [cellSlots, stillCells, EvalCall.cells, List.take, List.drop, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]
    decide
  have far : ∀ o ∈ tokenSlots, ∀ z ∈ cellSlots (stillCells E), SlotsApart o z := by
    simp only [cellSlots, stillCells, EvalCall.cells, List.take, List.drop, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]
    decide
  have still : Cells heap E.sp (stillCells E) :=
    Cells.keeps (fun v mem => h.cells v ((List.mem_append.mp mem).elim List.mem_of_mem_take
      List.mem_of_mem_drop)) trail.keeps (own _ fit)
      (gap _ fit far)
  have cells : Cells heap E.sp (E.at_ (readLE heap (E.sp + 208#64) 8)).cells := by
    intro v mem
    change v ∈ E.cells.take 12 ++ (208#64, 8, readLE heap (E.sp + 208#64) 8) ::
      E.cells.drop 13 at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact still v (List.mem_append_left _ mem)
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · exact still v (List.mem_append_right _ mem)
  refine ⟨cells,
    (trail.keeps.read (own [(72#64, 8)] (by decide) (E.sp + 72#64, 8) (by simp [spots]))
      (Clear.apart (r := (E.sp + 72#64, 8)) fun r mem =>
        gap [(72#64, 8)] (by decide) (by decide) r mem _ (by simp [spots]))).trans h.count,
    payload,
    h.stack.after trail.keeps (h.work.owned (r := (E.vec, 24))
      ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => Heap.block_owned (h.work.live b (by simp [stageBlocks, mem]))) vec
      (fun r mem => h.stack.apartFront (rowsApart r mem))
      (fun r mem b mem' => rowsApart r mem b (List.mem_append_right _ mem')),
    h.even, h.short, by rwa [stageBlocks, List.append_assoc],
    _, before.trans trail ?_, ?_⟩
  · intro q mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨E.range, by simp [EvalCall.ranges], slots q mem⟩
    · exact ⟨q, List.mem_append_right _ (listed q (List.mem_append_left _ mem)), .refl⟩
  · intro b mem
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (listed b (List.mem_append_right _ mem))

/-- The rest of a slice. -/
theorem argument_drop {a : Word} {bytes : List UInt8} (inside : pos ≤ bytes.length)
    (small : bytes.length < 2 ^ 64)
    (data : ShaReply.argument m a (word bytes.length) = bytes) :
    ShaReply.argument m (a + word pos) (word (bytes.length - pos)) = bytes.drop pos := by
  have split := Core.Bip143.argument_add m a pos (bytes.length - pos) (by omega)
  rw [Nat.add_sub_cancel' inside, data] at split
  conv_rhs => rw [split]
  refine (List.drop_left' ?_).symm
  simp only [ShaReply.argument, List.length_ofFn]
  exact X86.Counts.value (by omega)

/-- The call of the reader has all of its arguments. -/
theorem Stage.tokenCall (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (call : Calling E.sp g heap coreRV64GetOpBase back u) (even : back.toNat % 2 = 0)
    (r10 : u.regs 10 = E.sp + 208#64) (r11 : u.regs 11 = E.data + word E.code.length)
    (r12 : u.regs 12 = E.sp + 204#64) (r13 : u.regs 13 = E.sp + 312#64)
    (cursor : readLE u.mem (E.sp + 208#64) 8 = E.data + word pos)
    (inside : pos ≤ E.code.length) :
    TokenCall p H E.sp g heap back (E.data + word pos) old room last (E.code.drop pos) u := by
  obtain ⟨ownData, data⟩ := h.scriptData fixed
  have small := fixed.fits
  have len : (E.code.drop pos).length = E.code.length - pos := List.length_drop
  have value : (word pos).toNat = pos := X86.Counts.value (by omega)
  have fit : (word pos).toNat + (E.code.drop pos).length ≤ E.code.length := by omega
  have part : Part (E.data + word pos, (E.code.drop pos).length) (E.data, E.code.length) :=
    Part.at_ (s := (E.data, E.code.length)) (word pos) _ fit
  have split : word pos + word (E.code.length - pos) = word E.code.length := by
    rw [X86.Counts.add, Nat.add_sub_cancel' inside]
  have whole : Apart E.range (E.data + word pos, (E.code.drop pos).length) :=
    (fixed.clear _ (by simp [EvalCall.ranges])).mono_right part
  exact {
    call := call
    even := even
    iter := r10
    stop := by rw [r11, len, BitVec.add_assoc, split]
    opcode := r12
    vector := r13
    cursor := cursor
    payload := h.payload
    read := span_part fixed.read part ⟨_, fixed.ses.last⟩
    small := by omega
    gap := whole.reads
    apart := fun b mem => (h.scriptApart fixed b (List.mem_append_left _ mem)).mono_right part
    owned := by
      rw [len]
      exact ownData.field pos (E.code.length - pos) (by omega)
    data := by
      rw [len]
      exact argument_drop inside (by omega) data }

/-- The loop reads the token at the cursor. -/
theorem Stage.token (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine
      (k + units (Output.payload (E.code.drop pos)).length) u.mem n old room last out cap rows [])
    (site : EvalSite E (evalEntry + 372) u)
    (cursor : E.cursor = E.data + word pos) (inside : pos ≤ E.code.length)
    (next : ∀ v new cap' c, EvalSite (E.at_ c) (evalEntry + 400) v →
      ReadResult (E.code.drop pos) (E.data + word pos) c (readLE v.mem (E.sp + 204#64) 4)
        (v.regs 10) →
      Stage H S base start (E.at_ c) mine k v.mem n new cap' (Output.payload (E.code.drop pos))
        out cap rows [] → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have object := h.object fixed
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  obtain ⟨t, path, call, r10, r11, r12, r13⟩ := fetchToken linked room' regs.1
    regs.2.2.2.2.1 fixed.objectRead fixed.objectEven object fixed.fits
    (h.cells (40#64, 8, E.sp + 208#64) (by simp [EvalCall.cells]))
    (h.cells (32#64, 8, E.sp + 204#64) (by simp [EvalCall.cells]))
    (h.cells (24#64, 8, E.sp + 312#64) (by simp [EvalCall.cells]))
  have mem := call.mem
  rw [← mem] at h
  have cursor1 := (h.cells (208#64, 8, E.cursor) (by simp [EvalCall.cells])).trans cursor
  have token := h.tokenCall fixed call (by decide) r10 r11 r12 r13 cursor1 inside
  have work := h.work
  rw [stageBlocks, List.append_assoc] at work
  refine .code path (readToken fixed.ses fixed.frame token work
    fun v new cap' back trail work2 read => ?_)
  exact next v new cap' (readLE v.mem (E.sp + 208#64) 8) ⟨back.pc, hold.back back⟩ read.result
    (h.payloadRead fixed trail work2 read.payload)

end BtcLean.Impl.ISA.RV64.CoreEval

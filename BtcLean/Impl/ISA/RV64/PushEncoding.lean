import BtcLean.Impl.ISA.RV64.PushEncodingReply

/-!
  # The whole RV64 call of pushEncoding

  btcd builds the push of a signature before it removes it from the script.
  The routine allocates a buffer, writes the header and copies the signature.
  This module runs one call at arbitrary addresses, for a signature within
  the element limit.

  Checked claims:
  * Every run from the entry returns a new buffer that holds the push of the
    signature as Script defines it.
  * Every byte in use outside the frame and the two argument slots keeps its
    value.
-/

namespace BtcLean.Impl.ISA.RV64.Push

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {sig : List UInt8}
  {m heap out : Memory} {x ptr total : Word} {r : Nat → Word} {s t : State}

/-- The state after the allocation. -/
structure Allocated (p : Permissions) (H : GoHeap) (c : Call) (sig : List UInt8) (m : Memory)
    (t : State) : Prop where
  /-- Execution is at the header stores. -/
  pc : t.pc = btcdRV64PushEncodingBase + patternLink sig.length
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The saved link. -/
  link : readLE t.mem c.sp 8 = c.back
  /-- The saved capacity. -/
  cap : readLE t.mem (c.sp + 56) 8 = word (pushEncoding sig).length
  /-- The saved signature pointer. -/
  src : readLE t.mem (c.sp + 96) 8 = c.src
  /-- The saved signature length. -/
  len : readLE t.mem (c.sp + 104) 8 = word sig.length
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) (pushEncoding sig).length
  /-- The buffer can be written. -/
  write : Span p.writable (t.regs 10) (pushEncoding sig).length
  /-- The buffer was free. -/
  fresh : ∀ i < (pushEncoding sig).length, ¬H.live m (t.regs 10 + word i)
  /-- The buffer is in use. -/
  live : ∀ i < (pushEncoding sig).length, H.live t.mem (t.regs 10 + word i)
  /-- Only the buffer was taken from the heap. -/
  grown : H.Grown (H.charge (pushEncoding sig).length) m t.mem
  /-- Safe bytes that belong to the caller are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → c.Spared x → t.mem x = m x

/-- A byte outside the frame and the argument slots belongs to the caller. -/
theorem Call.outer (off : 112 ≤ (x - c.sp).toNat) : c.Spared x := by
  have bound := c.sp.isLt
  have place := x.isLt
  unfold Call.Spared
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at off ⊢
  omega

private theorem saved_writes : Changes [(c.sp, 88), (c.sp + 96, 16)] m
    (storeLE 8 (patternSaved m c.sp r) (c.sp + 56) total) := by
  have low (off : Nat) (fits : off + 8 ≤ 88) (m : Memory) (v : Word) :
      Changes [(c.sp, 88), (c.sp + 96, 16)] m (storeLE 8 m (c.sp + BitVec.ofNat 64 off) v) :=
    .store (.head _) fits rfl _ _
  have high (off : Nat) (fits : off + 8 ≤ 16) (m : Memory) (v : Word) :
      Changes [(c.sp, 88), (c.sp + 96, 16)] m
        (storeLE 8 m (c.sp + 96 + BitVec.ofNat 64 off) v) :=
    .store (.tail _ (.head _)) fits rfl _ _
  have all := (((low 0 (by decide) m (r 1)).trans (high 8 (by decide) _ (r 11))).trans
    (high 0 (by decide) _ (r 10))).trans (low 56 (by decide) _ total)
  simpa only [patternSaved, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using all

/-- Writes to the frame and the argument slots spare the caller's bytes. -/
theorem Call.spare (writes : Changes [(c.sp, 88), (c.sp + 96, 16)] m heap) (off : c.Spared x) :
    heap x = m x := writes x fun r mem => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact off.1
  exact off.2

/-- From the entry to the return of the allocation. -/
theorem Entry.allocate (entry : Entry p H c sig s) (alloc : Allocates p lib H) :
    Served p lib (Allocated p H c sig s.mem) s := by
  have main : (btcdRV64PushEncodingBase, btcdRV64PushEncoding) ∈ texts := .head _
  obtain ⟨text, _, image⟩ := entry.code _ main
  have safe := Deletion.codeApart entry.write text.2
  have base := c.sp.isLt
  obtain ⟨u, path, upc, usp, ug, u11, umem⟩ :=
    patternStart (r := s.regs) (n := sig.length) image text safe entry.write
    entry.aligned entry.stack (by rw [entry.thread]; exact entry.guard)
    (by rw [entry.thread, entry.stack]; exact entry.bound) entry.slice.2 entry.limit
  rw [← entry.pc] at path
  refine .code path ?_
  have first : Scan.Framed s.mem u.mem c.sp 112 := umem ▸ patternSaved_frame
  have ask := patternReserve (r := u.regs) (first.mapped safe image) text safe entry.write
    entry.aligned usp u11 entry.limit
  rw [← upc] at ask
  refine Served.block ask fun v ⟨vpc, link, vsp, vg, kind, empty, size, vmem⟩ => ?_
  rw [umem] at vmem
  have writes : Changes [(c.sp, 88), (c.sp + 96, 16)] s.mem v.mem := vmem ▸ saved_writes
  have outer {a : Word} {n : Nat} (gap : DisjointRead c.sp 112 a n) :
      ∀ i < n, v.mem (a + word i) = s.mem (a + word i) :=
    fun i hi => c.spare writes (Call.outer (gap i hi))
  have loaded {t : Word × Array (BitVec 8)} (mem : t ∈ texts) : Mapped t.1 t.2 v.mem :=
    fun i hi => (outer (Deletion.codeApart entry.write (entry.code t mem).1.2) i hi).trans
      ((entry.code t mem).2.2 i hi)
  have before : H.Grown 0 s.mem v.mem :=
    .plain fun x mine => c.spare writes (Call.outer (entry.records x mine))
  have jump : (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline) ∈ texts :=
    .tail _ (.head _)
  have body : (btcdRV64MakeSliceBase, btcdRV64MakeSlice) ∈ texts := .tail _ (.tail _ (.head _))
  have few : (pushEncoding sig).length < 2 ^ 63 := by
    rw [signaturePush_length entry.limit]
    have := entry.limit
    split_ifs <;> omega
  refine alloc.enter (loaded jump) (entry.code _ jump).1 (loaded body)
    (fun i hi => (outer entry.type.2.2 i hi).trans (entry.type.1 i hi)) entry.type.2.1 vpc link
    (by unfold patternLink; split_ifs <;> decide) kind empty size few
    (by have := before.room; have := entry.room; omega) fun w reply => .done ?_
  have kept {x : Word} (safe : H.Safe c.sp s.mem x) : w.mem x = v.mem x :=
    reply.kept x (by rw [vsp]; exact safe.grown before)
  have slot (off : Nat) (fits : off + 8 ≤ 112) : readLE w.mem (c.sp + BitVec.ofNat 64 off) 8 =
      readLE v.mem (c.sp + BitVec.ofNat 64 off) 8 :=
    read_kept (fun _ => kept) (entry.area.field off 8 fits)
  exact {
    pc := reply.pc.trans link
    stack := reply.stack.trans vsp
    thread := reply.thread.trans (vg.trans (ug.trans entry.thread))
    link := by
      have same := slot 0 (by decide)
      rw [show c.sp + BitVec.ofNat 64 0 = c.sp from BitVec.add_zero _] at same
      rw [same, vmem, ← entry.back]
      have eq : readLE (storeLE 8 (patternSaved s.mem c.sp s.regs) (c.sp + 56)
          (word (pushEncoding sig).length)) (c.sp + 0) 8 = s.regs 1 := by
        unfold patternSaved
        repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
        exact Scan.read_eight _ _ _
      rwa [show c.sp + (0 : Word) = c.sp from BitVec.add_zero _] at eq
    cap := (slot 56 (by decide)).trans (by rw [vmem]; exact Scan.read_eight _ _ _)
    src := (slot 96 (by decide)).trans (by
      rw [vmem, ← entry.slice.1]
      unfold patternSaved
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _)
    len := (slot 104 (by decide)).trans (by
      rw [vmem, ← entry.slice.2]
      unfold patternSaved
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _)
    read := reply.read
    write := reply.write
    fresh := fun i hi old => reply.fresh i hi (before.live _ old)
    live := reply.live
    grown := by simpa using before.trans reply.grown
    kept := fun x safe off => (kept safe).trans (c.spare writes off) }

/-- From the return of the allocation to the return of the call. -/
theorem Entry.finish (entry : Entry p H c sig s) (moves : Moves p lib)
    (at_ : Allocated p H c sig s.mem t) : Served p lib (Reply p H c sig s.mem) t := by
  have main : (btcdRV64PushEncodingBase, btcdRV64PushEncoding) ∈ texts := .head _
  have hop : (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.head _)))
  have body : (btcdRV64MemmoveBase, btcdRV64Memmove) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have text := (entry.code _ main).1
  have safe := Deletion.codeApart entry.write text.2
  have total := signaturePush entry.limit
  have parts : (pushEncoding sig).length = (signatureHeader sig).length + sig.length := by
    rw [total, List.length_append]
  have gap : DisjointRead (t.regs 10) (pushEncoding sig).length c.sp 112 :=
    GoHeap.free_apart at_.fresh (entry.area.mono fun _ h => h.live)
  have sourceGap : DisjointRead (t.regs 10) (pushEncoding sig).length c.src sig.length :=
    GoHeap.free_apart at_.fresh (entry.owned.mono fun _ h => h.live)
  have headed : ∀ m, Changes [(t.regs 10, (pushEncoding sig).length)] m
      (header m (t.regs 10) sig.length) := fun m => by
    refine fun x off => header_writes entry.limit x fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    have := off _ (List.mem_singleton_self _)
    dsimp only at this ⊢
    omega
  have loaded {b : Word × Array (BitVec 8)} (mem : b ∈ texts) : Mapped b.1 b.2 t.mem := by
    obtain ⟨ex, owned, image⟩ := entry.code b mem
    exact fun i hi => (at_.kept _ (owned.2 i hi)
      (Call.outer (Deletion.codeApart entry.write ex.2 i hi))).trans (image i hi)
  have codeGap {b : Word × Array (BitVec 8)} (mem : b ∈ texts) :
      DisjointRead (t.regs 10) (pushEncoding sig).length b.1 b.2.size :=
    Deletion.codeApart at_.write (entry.code b mem).1.2
  have frameGap {b : Word × Array (BitVec 8)} (mem : b ∈ texts) :
      DisjointRead c.sp 88 b.1 b.2.size := by
    simpa using (Deletion.codeApart entry.write (entry.code b mem).1.2).storeField 0 88 (by decide)
  have run := fill (q := t.regs) (bytes := sig) (loaded main) text at_.stack rfl entry.read
    entry.aligned at_.write gap at_.cap at_.len entry.limit
  rw [← at_.pc] at run
  refine Served.block run fun u ⟨upc, usp, ug, u5, u6, u10, u11, u13, umem⟩ => ?_
  have one : Changes [(t.regs 10, (pushEncoding sig).length)] t.mem u.mem := umem ▸ headed _
  have slot (off : Nat) (fits : off + 8 ≤ 112) : readLE u.mem (c.sp + BitVec.ofNat 64 off) 8 =
      readLE t.mem (c.sp + BitVec.ofNat 64 off) 8 :=
    one.read (.single (gap.field off 8 fits))
  have move := patternMove (r := u.regs) (bytes := sig) (sp := c.sp) (ptr := t.regs 10)
    (src := c.src) (one.mapped (.single (codeGap main)) (loaded main)) text (frameGap main)
    (by simpa using entry.write.field 0 88 (by decide)) entry.aligned
    (Spend.rvSlot entry.read entry.aligned (by decide) (by decide) (by decide))
    ((slot 96 (by decide)).trans at_.src) usp u5 u6 u10 u11 u13
  rw [← upc] at move
  refine Served.block move fun v ⟨vpc, link, vsp, vg, v10, v11, v12, vmem⟩ => ?_
  have two : Scan.Framed u.mem v.mem c.sp 88 := vmem ▸ patternResult_frame
  have small : (word sig.length).toNat = sig.length := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := entry.limit; omega)
  have here {b : Word × Array (BitVec 8)} (mem : b ∈ texts) : Mapped b.1 b.2 v.mem :=
    two.mapped (frameGap mem) (one.mapped (.single (codeGap mem)) (loaded mem))
  have jump := patternMoveJump (r := v.regs) (here hop) (entry.code _ hop).1
  rw [← vpc] at jump
  refine Served.block jump fun w ⟨wpc, wlink, wsp, wg, w10, w11, w12, wmem⟩ => ?_
  have target : Span p.writable (t.regs 10 + word (signatureHeader sig).length) sig.length :=
    at_.write.field _ _ (by omega)
  refine moves.run ⟨wpc, by rw [wmem]; exact here body, by rw [wlink, link]; decide,
    by rw [w11, w12, v11, v12, small]; exact entry.source,
    by rw [w10, w12, v10, v12, small]; exact target⟩ fun z reply => ?_
  have zmem : z.mem = LegacyBuffer.move v.mem (t.regs 10 + word (signatureHeader sig).length)
      c.src (word sig.length) := by rw [reply.mem, w10, w11, w12, v10, v11, v12, wmem]
  have three : Changes [(t.regs 10, (pushEncoding sig).length)] v.mem z.mem := by
    refine Changes.framed (fun a k far => ?_) (List.mem_singleton_self _)
    rw [zmem]
    exact LegacyBuffer.move_frame _ _ _ _ a k
      (by rw [small]; exact far.storeField _ _ (by omega))
  have last (off : Nat) (fits : off + 8 ≤ 112) : readLE z.mem (c.sp + BitVec.ofNat 64 off) 8 =
      readLE v.mem (c.sp + BitVec.ofNat 64 off) 8 :=
    three.read (.single (gap.field off 8 fits))
  have linked : readLE z.mem c.sp 8 = c.back := by
    have a := last 0 (by decide)
    have b := slot 0 (by decide)
    have mid : readLE v.mem (c.sp + 0) 8 = readLE u.mem (c.sp + 0) 8 := by
      rw [vmem]
      unfold patternResult
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    rw [show c.sp + BitVec.ofNat 64 0 = c.sp from BitVec.add_zero _] at a b
    rw [show c.sp + (0 : Word) = c.sp from BitVec.add_zero _] at mid
    exact a.trans (mid.trans (b.trans at_.link))
  have ret := leave (r := z.regs) (sp := c.sp) (ptr := t.regs 10)
    (total := word (pushEncoding sig).length) (three.mapped (.single (codeGap main)) (here main))
    text entry.read entry.aligned (reply.stack.trans (wsp.trans vsp)) linked entry.even
    ((last 80 (by decide)).trans (by
      rw [vmem]
      unfold patternResult
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _))
    ((last 64 (by decide)).trans (by rw [vmem]; exact Scan.read_eight _ _ _))
    ((last 72 (by decide)).trans (by
      rw [vmem]
      unfold patternResult
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _))
  rw [← link, ← wlink, ← reply.pc] at ret
  obtain ⟨_, y, path, _, jump, ypc, ymem, ysp, yg, y10, y11, y12⟩ := ret
  have far : DisjointRead c.sp 88 (t.regs 10) (pushEncoding sig).length := by
    simpa using gap.flip.storeField 0 88 (by decide)
  have sourceKept (i : Nat) (hi : i < sig.length) : v.mem (c.src + word i) = sig[i].toBitVec := by
    have away : DisjointRead c.sp 88 c.src sig.length := by
      simpa using entry.apart.storeField 0 88 (by decide)
    refine (two.byte away hi).trans ((one.byte (.single sourceGap) hi).trans ?_)
    exact (at_.kept _ (entry.owned.2 i hi) (Call.outer (entry.apart i hi))).trans
      (entry.bytes i hi)
  have bytes : Stored (t.regs 10) (pushEncoding sig) z.mem := by
    rw [zmem, total]
    refine LegacyBuffer.move_append (fun k hk => ?_) sourceKept small
      (by
        have := entry.limit
        rw [signatureHeader_length entry.limit]
        split_ifs <;> omega)
    refine (two.byte far (by omega)).trans ?_
    rw [umem]
    exact header_bytes entry.limit k hk
  have spared (x : Word) (used : H.live s.mem x) (off : 88 ≤ (x - c.sp).toNat) :
      z.mem x = t.mem x := by
    have outside : Outside [(t.regs 10, (pushEncoding sig).length)] x := by
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      dsimp only
      by_contra! inside
      have bad := at_.fresh _ inside
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel] at bad
      exact bad used
    refine (three x outside).trans (Eq.trans ?_ (one x outside))
    exact Changes.framed two (List.mem_singleton_self (c.sp, 88)) x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact off
  have quiet : H.Grown 0 t.mem z.mem := .plain fun x mine =>
    spared x (H.self _ x mine) (by have := entry.records x mine; omega)
  refine .code (path.tail jump) (.done ?_)
  exact {
    pc := ypc
    stack := ysp
    thread := yg.trans (reply.thread.trans (wg.trans (vg.trans (ug.trans at_.thread))))
    size := ⟨y11, y12⟩
    bytes := by rw [y10, ymem]; exact bytes
    read := by rw [y10]; exact at_.read
    fresh := by rw [y10]; exact at_.fresh
    live := by rw [y10, ymem]; exact fun i hi => quiet.live _ (at_.live i hi)
    grown := by rw [ymem]; simpa using at_.grown.trans quiet
    kept := fun x safe off => by
      rw [ymem]
      exact (spared x safe.live off.1).trans (at_.kept x safe off) }

/-- Every run from the entry returns the push of the signature. -/
theorem pushEncoding_run (entry : Entry p H c sig s) (moves : Moves p lib)
    (alloc : Allocates p lib H) : Served p lib (Reply p H c sig s.mem) s :=
  (entry.allocate alloc).bind fun _ => entry.finish moves

end BtcLean.Impl.ISA.RV64.Push

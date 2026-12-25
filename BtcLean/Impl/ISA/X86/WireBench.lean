import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.GoStores
import BtcLean.Impl.ISA.X86.ShaWrites
import BtcLean.Impl.ISA.X86.WireDesk

/-!
  # Inside a wire writer on x86-64

  A wire writer runs a few instructions, calls the digest or another writer
  and goes on. This module follows one frame from the prologue to the return.

  Checked claims:
  * Stores to the frame, stores to the buffer and calls keep the facts of the
    frame.
  * After the return the caller sees a change only in the digest, the buffer
    and the spill slots.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine with the frame at `sp` between two calls. The memory `first` is
the one at its entry, and the digest holds the bytes `msg`. -/
structure Bench (p : Permissions) (H : GoHeap) (L : Layout) (w : Port) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat) (msg : List UInt8)
    (m : Memory) : Prop where
  /-- The frame and its known words. A block states its changes from here. -/
  kept : Kept p H L sp g depth I start m l 0 m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (w.area L sp) cost first m
  /-- The writer and the buffer. -/
  desk : Desk p H ⟨sp, depth, L.top⟩ I w msg m

/-- The memory after a routine that uses the port. The digest holds `out`, and
the caller sees a change only in the objects and in `n` bytes of its frame. -/
def Wired (p : Permissions) (H : GoHeap) (w : Port) (n cost : Nat) (out : List UInt8)
    (s t : State) : Prop :=
  ShaStream.At t.mem w.digest out ∧
    GoEffect p writerAssert H (s.regs 4) (w.seen (s.regs 4 + 8) n) cost s.mem t.mem

/-- What a wire writer has done at its return. It has appended bytes, so that
the digest holds `out`, and the error in the result registers is nil. -/
def Wrote (p : Permissions) (H : GoHeap) (w : Port) (n cost : Nat) (out : List UInt8)
    (s t : State) : Prop := Back s t ∧ t.regs 0 = 0 ∧ Wired p H w n cost out s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {w : Port}
  {sp g base ret a v pc fs o src : Word} {depth d cost more n slots k size : Nat}
  {I J : Word → Prop} {start first m m0 heap : Memory} {l l' : Fields}
  {msg out chunk input : List UInt8} {s t u : State} {code : Array (BitVec 8)}
  {r : Nat → Word} {f : Flags} {post : State → Prop}

/-- The bytes that a routine writes in its own frame miss its objects. -/
theorem area_clear (f : GoFrame p H ⟨sp, depth, L.top⟩ g J start m)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m) : Clear (L.area sp) o n :=
  fun r mem i hi => by
    have off := own.off.2 i hi
    simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact f.held.off_base off (show L.frame ≤ L.top by unfold Layout.top; omega)
    exact f.held.off_high off (show L.frame + 8 + L.args ≤ L.top from le_rfl)

namespace Bench

/-- The entry of a wire writer. -/
theorem opening (e : GoEnter p H depth (8 + L.args) base code I start s)
    (desk : Desk p H ⟨s.regs 4, depth, 8 + L.args⟩ I w msg s.mem) (deep : L.frame + d ≤ depth)
    (even : L.frame % 8 = 0) :
    Bench p H L w (s.regs 4 - word L.frame) (s.regs 14) d I start s.mem
      [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 msg s.mem where
  kept := .opening e deep even
  effect := .refl
  desk := desk.lower e.frame deep (by unfold Layout.top; omega)

/-- Steps that change only the frame. -/
theorem turn (b : Bench p H L w sp g depth I start first l cost msg m)
    (h : Kept p H L sp g depth I start m l' more heap) :
    Bench p H L w sp g depth I start first l' (cost + more) msg heap where
  kept := h.rebase
  effect := b.effect.trans (h.effect.mono fun r mem =>
    ⟨r, .tail _ (List.mem_append_right _ mem), .refl r⟩)
  desk := {
    table := h.effect.tables _ b.desk.table
    sink := b.desk.sink.after h.effect (area_clear b.kept.frame b.desk.sink.toGoOwned)
    objects := fun o one => (b.desk.objects o one).after h.effect.grown
    clear := b.desk.clear }

/-- Some known words are no longer needed. -/
theorem forget (b : Bench p H L w sp g depth I start first l cost msg m)
    (sub : ∀ q ∈ l', q ∈ l) : Bench p H L w sp g depth I start first l' cost msg m :=
  { b with kept := b.kept.forget sub }

/-- A higher bound for the cost. -/
theorem weaken (b : Bench p H L w sp g depth I start first l cost msg m) (le : cost ≤ more) :
    Bench p H L w sp g depth I start first l more msg m :=
  { b with effect := b.effect.weaken le }

/-- Steps that write the digest, the objects and the first bytes of the
frame. -/
theorem step (b : Bench p H L w sp g depth I start first l cost msg m)
    (e : GoEffect p writerAssert H sp (w.seen sp n) more m heap) (avoid : Avoid l [(0, n)] L.top)
    (fits : n ≤ L.frame) (stream : ShaStream.At heap w.digest out) :
    Bench p H L w sp g depth I start first l (cost + more) out heap := by
  have low : 0 + n ≤ L.top := by unfold Layout.top; omega
  have zero : sp + word 0 = sp := BitVec.add_zero sp
  have place {q : Word × Nat} (mem : q ∈ w.seen sp n) :
      GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m ∨ q = (sp + word 0, n) := by
    rw [zero]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl b.desk.sink.toGoOwned
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (b.desk.objects _ mem)
    exact .inr (List.mem_singleton.mp mem)
  have frame := b.kept.frame.after e fun x mine q mem => by
    rcases place mem with own | rfl
    · exact own.apart x mine
    exact b.kept.frame.spare low x mine
  refine ⟨⟨frame, .refl, fun q mem => ?_, b.kept.inside⟩, b.effect.trans (e.mono fun q mem => ?_),
    e.tables _ b.desk.table, ⟨b.desk.sink.toGoOwned.after e.grown, b.desk.sink.aligned, stream⟩,
    fun o one => (b.desk.objects o one).after e.grown, b.desk.clear⟩
  · refine (e.read (b.kept.frame.slot (b.kept.inside q mem)) fun r one => ?_).trans
      (b.kept.holds q mem)
    rcases place one with own | rfl
    · exact (own.frame b.kept.frame (b.kept.inside q mem)).flip
    exact b.kept.frame.clear ((avoid q mem).2 _ (.head _)).2 (b.kept.inside q mem) low
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, .head _, .refl _⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨q, .tail _ (List.mem_append_left _ mem), .refl q⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨(sp, L.frame), .tail _ (List.mem_append_right _ (.head _)), 0, zero.symm, by
    dsimp only
    omega⟩

/-- The method table names the Write method of the digest. -/
theorem method (b : Bench p H L w sp g depth I start first l cost msg m) (user : Canonical p) :
    UserSpan p.readable (w.tab + 24) 8 ∧ readLE m (w.tab + 24) 8 = btcdAMD64ShaWriteBase :=
  ⟨user.read (b.desk.table.1.2.1.field 24 8 (by decide)), b.desk.table.2⟩

/-- The desk of a callee. -/
theorem lend (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top) :
    Desk p H ⟨u.regs 4, d, slots⟩ I w msg u.mem := b.desk.enter at_ b.kept.frame deep fits

/-- The return of a callee that used the same port. -/
theorem pass (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters base ret sp g m u) (some' : 8 ≤ depth) (wired : Wired p H w n more out u t)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Bench p H L w sp g depth I start first l (cost + more) out t.mem := by
  obtain ⟨stream, e⟩ := wired
  refine b.step (at_.effect (qs := w.seen sp n) b.kept.frame some' e fun q mem => .inr ?_) avoid
    fits stream
  rw [at_.up] at mem
  exact ⟨q, mem, .refl q⟩

/-- The return of a callee that wrote to the same port. -/
theorem nest (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters base ret sp g m u) (some' : 8 ≤ depth) (wrote : Wrote p H w n more out u t)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Bench p H L w sp g depth I start first l (cost + more) out t.mem :=
  b.pass at_ some' wrote.2.2 avoid fits

/-- The first bytes of an object are a slice that does not meet the digest. -/
theorem source (b : Bench p H L w sp g depth I start first l cost msg m)
    (one : (o, size) ∈ w.owns) (le : n ≤ size) :
    Source p H ⟨sp, depth, L.top⟩ m o n ∧ DisjointRead w.digest 120 o n := by
  have own := b.desk.objects _ one
  have part {P : Word → Prop} (span : Span P o size) : Span P o n :=
    ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩
  exact ⟨⟨part own.read, part own.safe, part own.off⟩,
    fun i hi => (b.desk.clear _ one).flip i (by dsimp only; omega)⟩

/-- The routine calls the Write method of the digest on a slice. -/
theorem write (calls : ShaWrites p lib H d k)
    (sha : Linked p I start (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite))
    (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters btcdAMD64ShaWriteBase ret sp g m u) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (digest : u.regs 0 = w.digest) (ptr : u.regs 3 = src)
    (len : u.regs 1 = word input.length) (room : input.length ≤ (u.regs 7).toNat)
    (source : Source p H ⟨sp, depth, L.top⟩ m src input.length)
    (apart : DisjointRead w.digest 120 src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : msg.length + input.length < 2 ^ 61) (avoid : Avoid l [(0, 32)] L.top)
    (fits : 32 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t → t.regs 3 = 0 → t.regs 1 = 0 →
      Bench p H L w sp g depth I start first l cost (msg ++ input) t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have frame := b.kept.frame
  have slots : 40 ≤ 8 + L.top := by unfold Layout.top; omega
  have size : (word input.length).toNat = input.length := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have answers := calls.write I start msg input u (at_.enter frame sha deep slots canonical)
    (by rw [digest]; exact at_.sink frame deep slots b.desk.sink) short len room
    (by rw [ptr]; exact at_.source frame deep slots source)
    (by rw [digest, ptr]; exact .single apart)
    (by
      rw [ptr, len, at_.argument frame some' (by rw [size]; exact source.2.1)]
      exact bytes)
  refine .call answers.1 answers.2.1 fun t reply => ?_
  obtain ⟨back, stream, e⟩ := answers.2.2 t reply
  obtain ⟨t3, t1⟩ := calls.silent u t at_.1.pc reply
  rw [digest] at stream e
  refine next t (at_.back back) t3 t1 (b.step (n := 32) (more := 0)
    (at_.effect (qs := w.seen sp 32) frame some' e fun q mem => .inr ?_) avoid fits stream)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_, .head _, .refl _⟩
  exact ⟨_, .tail _ (List.mem_append_right _ (.head _)), by rw [at_.up]; exact .refl _⟩

/-- A block stores some bytes behind the contents of an object. -/
theorem fill (user : Canonical p) (b : Bench p H L w sp g depth I start first l cost msg m0)
    (h : Kept p H L sp g depth I start m0 l' more m) (text : Linked p I start (base, code))
    (one : (o, size) ∈ w.owns) (stored : Stored o out m) (chunk : List UInt8)
    (width : chunk.length = k) (at_ : a = o + word out.length)
    (bytes : ∀ i (hi : i < chunk.length), (v >>> (8 * i)).truncate 8 = chunk[i].toBitVec)
    (room : out.length + k ≤ size) (narrow : size < 2 ^ 63)
    (run : ∀ q, Bench p H L w sp g depth I start first l' (cost + more) msg q →
      Kept p H L sp g depth I start q l' 0 q → Mapped base code q → Stored o (out ++ chunk) q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post := by
  subst at_
  have b := b.turn h
  have own := b.desk.objects _ one
  have writes : Changes [(o, size)] m (storeLE k m (o + word out.length) v) :=
    .store (List.mem_singleton_self _) room rfl _ _
  have e : GoEffect p writerAssert H sp [(o, size)] 0 m _ :=
    own.own (List.mem_singleton_self _) writes
  have wide : GoEffect p writerAssert H sp (w.seen sp 0) 0 m _ := e.mono fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .tail _ (List.mem_append_left _ one), .refl _⟩
  have next := b.step (n := 0) wide
    (fun q mem => ⟨b.kept.inside q mem, fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨Nat.zero_le _, .inl (Nat.zero_le _)⟩⟩) (Nat.zero_le _)
    (b.desk.sink.after e (.single (b.desk.clear _ one))).stream
  exact ⟨user.write (own.write.field _ _ room), run _ next next.kept (text.now next.kept.frame)
    (stored_append stored width bytes (by omega))⟩

/-- The changes of the routine as its caller sees them. -/
theorem finish (e : GoEnter p H depth (8 + L.args) base code J start s)
    (b : Bench p H L w (s.regs 4 - word L.frame) g d I first s.mem l cost out t.mem)
    (deep : L.frame ≤ depth) : Wired p H w L.args cost out s t := by
  refine ⟨b.desk.sink.stream, e.frame.lift (k := L.frame) deep b.effect fun q mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr ⟨_, .head _, .refl _⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨q, .tail _ (List.mem_append_left _ mem), .refl q⟩
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, .tail _ (List.mem_append_right _ (.head _)), ?_⟩
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact .refl _

/-- The frame of a routine that uses the port, from its entry to its return. -/
theorem place (e : GoEnter p H depth (8 + L.args) base code I start s)
    (desk : Desk p H ⟨s.regs 4, depth, 8 + L.args⟩ I w msg s.mem) (deep : L.frame + d ≤ depth)
    (even : L.frame % 8 = 0) :
    ∃ sp, s.regs 4 - word L.frame = sp ∧ Runs base (sp + word L.frame) (s.regs 14) s ∧
      Bench p H L w sp (s.regs 14) d I start s.mem
        [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 msg s.mem ∧
      ∀ {l : Fields} {cost : Nat} {out : List UInt8} {t : State},
        Bench p H L w sp (s.regs 14) d I start s.mem l cost out t.mem →
        Runs (readLE s.mem (s.regs 4) 8) (sp + word (L.frame + 8)) (s.regs 14) t →
        Back s t ∧ Wired p H w L.args cost out s t := by
  have top : s.regs 4 - word L.frame + word L.frame = s.regs 4 := BitVec.sub_add_cancel _ _
  refine ⟨s.regs 4 - word L.frame, rfl, by rw [top]; exact e.run, .opening e desk deep even,
    fun h run => ⟨?_, h.finish e (by omega)⟩⟩
  rwa [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, top] at run

/-- The frame of a wire writer, from its entry to its return. -/
theorem seat (e : GoEnter p H depth (8 + L.args) base code I start s)
    (desk : Desk p H ⟨s.regs 4, depth, 8 + L.args⟩ I w msg s.mem) (deep : L.frame + d ≤ depth)
    (even : L.frame % 8 = 0) :
    ∃ sp, Runs base (sp + word L.frame) (s.regs 14) s ∧
      Bench p H L w sp (s.regs 14) d I start s.mem
        [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 msg s.mem ∧
      ∀ {l : Fields} {cost : Nat} {out : List UInt8} {t : State},
        Bench p H L w sp (s.regs 14) d I start s.mem l cost out t.mem →
        Runs (readLE s.mem (s.regs 4) 8) (sp + word (L.frame + 8)) (s.regs 14) t → t.regs 0 = 0 →
        Wrote p H w L.args cost out s t :=
  have ⟨sp, _, run, bench, close⟩ := place e desk deep even
  ⟨sp, run, bench, fun h run ok => ⟨(close h run).1, ok, (close h run).2⟩⟩

end Bench

end BtcLean.Impl.ISA.X86.Wire

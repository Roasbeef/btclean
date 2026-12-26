import BtcLean.Impl.ISA.GoRenew
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.GoStores
import BtcLean.Impl.ISA.X86.WireDesk

/-!
  # Inside a wire writer on x86-64

  A wire writer runs a few instructions, calls the Write method or another writer
  and goes on. This module follows one frame from the prologue to the return.

  Checked claims:
  * Stores to the frame, stores to the buffer and calls keep the facts of the
    frame.
  * After the return the caller sees a change only in the digest, the buffer
    and the spill slots.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine with the frame at `sp` between two calls. The memory `first` is
the one at its entry, and the writer holds the bytes `msg`. -/
structure Bench (p : Permissions) (H : GoHeap) (L : Layout) (w : Port) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat) (msg : List UInt8)
    (m : Memory) : Prop where
  /-- The frame and its known words. A block states its changes from here. -/
  kept : Kept p H L sp g depth I start m l 0 m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (w.area first L sp) cost first m
  /-- The writer and the buffer. -/
  desk : Desk p H ⟨sp, depth, L.top⟩ I w msg m
  /-- What the writer took since the entry. -/
  took : w.Took p H msg first m

/-- The memory after a routine that uses the port. The writer holds `out`, and
the caller sees a change only in the objects and in `n` bytes of its frame. -/
def Wired (p : Permissions) (H : GoHeap) (w : Port) (n cost : Nat) (out : List UInt8)
    (s t : State) : Prop :=
  w.Took p H out s.mem t.mem ∧
    GoEffect p writerAssert H (s.regs 4) (w.seen s.mem (s.regs 4 + 8) n) cost s.mem t.mem

/-- What a wire writer has done at its return. It has appended bytes, so that
the writer holds `out`, and the error in the result registers is nil. -/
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
  took := desk.sink.took

/-- The bytes that the routine writes in its own frame miss the ranges behind
the writer. -/
theorem apart (b : Bench p H L w sp g depth I start first l cost msg m) :
    ∀ r ∈ w.parts m, Clear (L.area sp) r.1 r.2 :=
  fun r mem => area_clear b.kept.frame (b.desk.sink.owned r mem)

/-- Steps that change only the frame. -/
theorem turn (b : Bench p H L w sp g depth I start first l cost msg m)
    (h : Kept p H L sp g depth I start m l' more heap) :
    Bench p H L w sp g depth I start first l' (cost + more) msg heap :=
  have ⟨desk, _, took⟩ := b.desk.after h.effect b.apart
  { kept := h.rebase
    effect := b.effect.trans (h.effect.mono fun r mem =>
      ⟨r, List.mem_append_right _ (List.mem_append_right _ mem), .refl r⟩)
    desk := desk
    took := b.took.trans took b.effect.grown h.effect.grown }

/-- Steps that change only the frame leave the ranges behind the writer in
place. -/
theorem steady (b : Bench p H L w sp g depth I start first l cost msg m)
    (h : Kept p H L sp g depth I start m l' more heap) : w.parts heap = w.parts m :=
  (b.desk.after h.effect b.apart).2.1

/-- Some known words are no longer needed. -/
theorem forget (b : Bench p H L w sp g depth I start first l cost msg m)
    (sub : ∀ q ∈ l', q ∈ l) : Bench p H L w sp g depth I start first l' cost msg m :=
  { b with kept := b.kept.forget sub }

/-- A higher bound for the cost. -/
theorem weaken (b : Bench p H L w sp g depth I start first l cost msg m) (le : cost ≤ more) :
    Bench p H L w sp g depth I start first l more msg m :=
  { b with effect := b.effect.weaken le }

/-- The heap still has room. -/
theorem room (b : Bench p H L w sp g depth I start first l cost msg m)
    (enough : cost + more ≤ H.room first) : more ≤ H.room m := by
  have := b.effect.grown.room
  omega

/-- Steps that write the ranges behind the writer, the objects and the first
bytes of the frame. -/
theorem step (b : Bench p H L w sp g depth I start first l cost msg m)
    (e : GoEffect p writerAssert H sp (w.seen m sp n) more m heap)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) (took : w.Took p H out m heap) :
    Bench p H L w sp g depth I start first l (cost + more) out heap := by
  have low : 0 + n ≤ L.top := by unfold Layout.top; omega
  have zero : sp + word 0 = sp := BitVec.add_zero sp
  have place {q : Word × Nat} (mem : q ∈ w.seen m sp n) :
      GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m ∨ q = (sp + word 0, n) := by
    rw [zero]
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (b.desk.sink.owned _ mem)
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (b.desk.objects _ mem)
    exact .inr (List.mem_singleton.mp mem)
  have frame := b.kept.frame.after e fun x mine q mem => by
    rcases place mem with own | rfl
    · exact own.apart x mine
    exact b.kept.frame.spare low x mine
  refine ⟨⟨frame, .refl, fun q mem => ?_, b.kept.inside⟩, b.effect.renew e fun q mem => ?_,
    ⟨Desk.named b.desk.table e, b.desk.sink.grow b.kept.frame e took,
      fun o one => (b.desk.objects o one).after e.grown, fun o one r mem => ?_⟩,
    b.took.trans took b.effect.grown e.grown⟩
  · refine (e.read (b.kept.frame.slot (b.kept.inside q mem)) fun r one => ?_).trans
      (b.kept.holds q mem)
    rcases place one with own | rfl
    · exact (own.frame b.kept.frame (b.kept.inside q mem)).flip
    exact b.kept.frame.clear ((avoid q mem).2 _ (.head _)).2 (b.kept.inside q mem) low
  · rcases List.mem_append.mp mem with mem | mem
    · rcases b.took.fresh q mem with old | free
      · exact .inl ⟨q, List.mem_append_left _ old, .refl q⟩
      exact .inr free
    refine .inl ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨q, List.mem_append_right _ (List.mem_append_left _ mem), .refl q⟩
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨(sp, L.frame), List.mem_append_right _ (List.mem_append_right _ (.head _)), 0,
      zero.symm, by
        dsimp only
        omega⟩
  rcases took.fresh r mem with old | free
  · exact b.desk.clear o one r old
  exact ((b.desk.objects o one).miss free).flip

/-- The method table names the Write method. -/
theorem method (b : Bench p H L w sp g depth I start first l cost msg m) (user : Canonical p)
    (serves : w.Serves p lib H d I start) :
    UserSpan p.readable (w.tab + 24) 8 ∧ readLE m (w.tab + 24) 8 = w.kind.entry := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · exact ⟨user.read (b.desk.table.1.2.1.field 24 8 (by decide)), b.desk.table.2⟩
  obtain ⟨-, table, -⟩ := serves
  obtain rfl : tab = btcdAMD64WriterITabBase := b.desk.table
  exact ⟨user.read (table.1.field 24 8 (by decide +kernel)),
    (readText (by decide +kernel) (table.now b.kept.frame) 24 8 (by decide +kernel)).trans
      (show _ = btcdAMD64BufferWriteBase by decide +kernel)⟩

/-- The desk of a callee. -/
theorem lend (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top) :
    Desk p H ⟨u.regs 4, d, slots⟩ I w msg u.mem := b.desk.enter at_ b.kept.frame deep fits

/-- The return of a callee that used the same port. -/
theorem pass (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters base ret sp g m u) (some' : 8 ≤ depth) (wired : Wired p H w n more out u t)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Bench p H L w sp g depth I start first l (cost + more) out t.mem := by
  obtain ⟨took, e⟩ := wired
  have ⟨_, same, early⟩ := b.desk.pushed at_ b.kept.frame some'
  refine b.step (at_.effect (qs := w.seen m sp n) b.kept.frame some' e fun q mem => .inr ?_) avoid
    fits (early.trans took (at_.hidden b.kept.frame some').grown e.grown)
  rw [at_.up, Port.seen, same] at mem
  exact ⟨q, mem, .refl q⟩

/-- The return of a callee that wrote to the same port. -/
theorem nest (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters base ret sp g m u) (some' : 8 ≤ depth) (wrote : Wrote p H w n more out u t)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Bench p H L w sp g depth I start first l (cost + more) out t.mem :=
  b.pass at_ some' wrote.2.2 avoid fits

/-- The first bytes of an object are a slice that does not meet the ranges
behind the writer. -/
theorem source (b : Bench p H L w sp g depth I start first l cost msg m)
    (one : (o, size) ∈ w.owns) (le : n ≤ size) :
    Source p H ⟨sp, depth, L.top⟩ m o n ∧ Clear (w.parts m) o n := by
  have own := b.desk.objects _ one
  have part {P : Word → Prop} (span : Span P o size) : Span P o n :=
    ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩
  exact ⟨⟨part own.read, part own.safe, part own.off⟩,
    fun r mem i hi => (b.desk.clear _ one r mem).flip i (by dsimp only; omega)⟩

/-- The routine calls the Write method on a slice. -/
theorem write (serves : w.Serves p lib H d I start)
    (b : Bench p H L w sp g depth I start first l cost msg m)
    (at_ : Enters w.kind.entry ret sp g m u) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (sink : u.regs 0 = w.sink) (ptr : u.regs 3 = src)
    (len : u.regs 1 = word input.length) (enough : input.length ≤ (u.regs 7).toNat)
    (source : Source p H ⟨sp, depth, L.top⟩ m src input.length)
    (apart : Clear (w.parts m) src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : w.kind.Fits (msg.length + input.length)) (small : input.length < 2 ^ 64)
    (cash : cost + w.kind.fee ≤ H.room first) (avoid : Avoid l [(0, 32)] L.top)
    (fits : 32 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t → t.regs 3 = 0 →
      Bench p H L w sp g depth I start first l (cost + w.kind.fee) (msg ++ input) t.mem →
      Served p lib post t) : Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have frame := b.kept.frame
  have slots : 40 ≤ 8 + L.top := by unfold Layout.top; omega
  have size : (word input.length).toNat = input.length := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  have same := (b.desk.pushed at_ frame some').2.1
  have lent := b.desk.enter at_ frame deep slots
  have read := at_.source frame deep slots source
  have given : ShaReply.argument u.mem (u.regs 3) (u.regs 1) = input := by
    rw [ptr, len, at_.argument frame some' (by rw [size]; exact source.2.1)]
    exact bytes
  have paid := (b.room cash).trans (at_.room frame some')
  -- Both methods promise the same result.
  have answers : Answers lib u fun t => Back u t ∧ t.regs 3 = 0 ∧
      Wired p H { w with owns := [] } 32 w.kind.fee (msg ++ input) u t := by
    clear next
    obtain ⟨tab, o, owns, _ | ⟨fee, most, start'⟩⟩ := w
    · obtain ⟨sha, fee, calls⟩ := serves
      have answers := calls.write I start msg input u (at_.enter frame sha deep slots canonical)
        (by rw [sink]; exact lent.sink) short len enough (by rw [ptr]; exact read)
        (by rw [sink, ptr]; exact apart) given
      refine ⟨answers.1, answers.2.1, fun t reply => ?_⟩
      obtain ⟨back, stream, e⟩ := answers.2.2 t reply
      rw [sink] at stream e
      exact ⟨back, (calls.silent u t at_.1.pc reply).1, stream, e⟩
    obtain ⟨text, -, calls⟩ := serves
    obtain ⟨-, ptr', cap, holds⟩ := lent.sink
    have answers := calls.write I start start' ptr' cap msg input u
      (at_.enter frame text deep slots canonical) (by rw [sink]; exact holds) short paid len enough
      (by rw [ptr]; exact read) (by
        rw [sink, ptr]
        change Port.parts _ _ = _ at same
        dsimp only [Port.parts] at same apart
        rwa [← same, holds.holds.base, holds.holds.room] at apart) given
    refine ⟨answers.1, answers.2.1, fun t reply => ?_⟩
    obtain ⟨back, ok, took, e⟩ := answers.2.2 t reply
    rw [sink] at took e
    refine ⟨back, ok, ?_, ?_⟩
    · dsimp only [Port.Took]
      rwa [holds.holds.base, holds.holds.room]
    dsimp only [Port.seen, Port.parts]
    rwa [holds.holds.base, holds.holds.room]
  refine .call answers.1 answers.2.1 fun t reply => ?_
  obtain ⟨back, ok, took, e⟩ := answers.2.2 t reply
  refine next t (at_.back back) ok (b.pass at_ some' ⟨took, e.mono fun q mem => ?_⟩ avoid fits)
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨q, List.mem_append_left _ mem, .refl q⟩
  exact ⟨q, List.mem_append_right _ (List.mem_append_right _ mem), .refl q⟩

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
  have wide : GoEffect p writerAssert H sp (w.seen m sp 0) 0 m _ := e.mono fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, List.mem_append_right _ (List.mem_append_left _ one), .refl _⟩
  have next := b.step (n := 0) wide
    (fun q mem => ⟨b.kept.inside q mem, fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨Nat.zero_le _, .inl (Nat.zero_le _)⟩⟩) (Nat.zero_le _)
    (b.desk.sink.after e fun r mem => .single (b.desk.clear _ one r mem)).2.2
  exact ⟨user.write (own.write.field _ _ room), run _ next next.kept (text.now next.kept.frame)
    (stored_append stored width bytes (by omega))⟩

/-- The changes of the routine as its caller sees them. -/
theorem finish (e : GoEnter p H depth (8 + L.args) base code J start s)
    (b : Bench p H L w (s.regs 4 - word L.frame) g d I first s.mem l cost out t.mem)
    (deep : L.frame ≤ depth) : Wired p H w L.args cost out s t := by
  refine ⟨b.took, e.frame.lift (k := L.frame) deep b.effect fun q mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨q, List.mem_append_left _ mem, .refl q⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨q, List.mem_append_right _ (List.mem_append_left _ mem), .refl q⟩
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_append_right _ (List.mem_append_right _ (.head _)), ?_⟩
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

import BtcLean.Impl.ISA.RV64.ArrayMakes
import BtcLean.Impl.ISA.RV64.BufferStage
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.ScriptStackOwned
import BtcLean.Impl.ISA.X86.GoCopies

/-!
  # Arrays and new objects in the frame of a Go routine on RV64

  TaggedHash keeps a SHA-256 state and two hashes in its frame. It passes the
  address of the state to other functions and copies the hashes with byte
  loops. It also returns a new object.

  Checked claims:
  * A byte loop makes the four copied words known words of the frame.
  * A callee that writes a listed part of the frame keeps the other known
    words.
  * A write to an object that was free at the entry is no change for the
    caller.
-/

namespace BtcLean.Impl.ISA.RV64.Buffer.Stage

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (argument_words quad quad_words words)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g o ret src here : Word} {depth d cost more n k off : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {s u : State} {post : State → Prop}
  {parts : List (Nat × Nat)} {w r : Nat → Word} {sub : Array (BitVec 8)}

/-- The current value of a word of the frame is known. -/
theorem peek (b : Stage p H L rs sp g depth I start first l cost m) (off : Nat)
    (fits : off + 8 ≤ L.top) :
    Stage p H L rs sp g depth I start first ((off, 8, readLE m (sp + word off) 8) :: l) cost m where
  kept := { b.kept with
    holds := b.kept.holds.cons (q := (off, 8, _)) rfl
    inside := fun q mem => (List.mem_cons.mp mem).elim (fun e => by rw [e]; exact fits)
      (b.kept.inside q) }
  effect := b.effect

/-- Steps that change only the listed parts of the frame. -/
theorem visit (b : Stage p H L rs sp g depth I start first l cost m)
    (e : GoEffect p writerAssert H sp (parts.map fun r => (sp + word r.1, r.2)) more m heap)
    (avoid : Avoid l parts L.top) (fits : ∀ r ∈ parts, L.Fits r.1 r.2) :
    Stage p H L rs sp g depth I start first l (cost + more) heap where
  kept := (b.kept.step e.spent avoid fits).rebase
  effect := b.effect.trans (e.mono fun r one => by
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    obtain ⟨c, mem, inside⟩ := (fits q inner).cover (sp := sp)
    exact ⟨c, List.mem_append_right _ mem, inside⟩)

/-- Four stores to the frame. -/
theorem fill (b : Stage p H L rs sp g depth I start first l cost m)
    (avoid : Avoid l [(off, 32)] L.top) (fits : L.Fits off 32) :
    Stage p H L rs sp g depth I start first (quad off w ++ l) cost
      (ByteLoop.store4 m (sp + word off) w) := by
  have inner := fits.inside
  have one (l' : Fields) (k : Nat) (low : k ≤ 24) (h : ∀ q ∈ l', q.1 + q.2.1 ≤ L.top ∧
      (off + 32 ≤ q.1 ∨ q.1 + q.2.1 ≤ off + k)) : Avoid l' [(off + k, 8)] L.top := fun q mem => by
    refine ⟨(h q mem).1, fun r one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    have := (h q mem).2
    dsimp only
    omega
  have old (q) (mem : q ∈ l) (k : Nat) :
      q.1 + q.2.1 ≤ L.top ∧ (off + 32 ≤ q.1 ∨ q.1 + q.2.1 ≤ off + k) := by
    have := (avoid q mem).2 _ (List.mem_singleton_self _)
    dsimp only at this
    exact ⟨(avoid q mem).1, by omega⟩
  have fit (k : Nat) (low : k ≤ 24) : L.Fits (off + k) 8 := by
    unfold Layout.Fits at fits ⊢
    omega
  have at_ (k : Nat) : sp + word (off + k) = sp + word off + word k := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have h0 := b.stored (w := w 0) (x := w 0) off 8 (one l 0 (by omega) fun q mem => old q mem 0)
    (fit 0 (by omega)) (Method.read_word _ _ _)
  have h1 := h0.stored (w := w 1) (x := w 1) (off + 8) 8 (one _ 8 (by omega) (by
    refine List.forall_mem_cons.mpr ⟨⟨by dsimp only; omega, .inr le_rfl⟩,
      fun q mem => old q mem 8⟩))
    (fit 8 (by omega)) (Method.read_word _ _ _)
  have h2 := h1.stored (w := w 2) (x := w 2) (off + 16) 8 (one _ 16 (by omega) (by
    refine List.forall_mem_cons.mpr ⟨⟨by dsimp only; omega, .inr (by dsimp only; omega)⟩,
      List.forall_mem_cons.mpr ⟨⟨by dsimp only; omega, .inr (by dsimp only; omega)⟩,
        fun q mem => old q mem 16⟩⟩))
    (fit 16 (by omega)) (Method.read_word _ _ _)
  have h3 := h2.stored (w := w 3) (x := w 3) (off + 24) 8 (one _ 24 (by omega) (by
    refine List.forall_mem_cons.mpr ⟨⟨by dsimp only; omega, .inr (by dsimp only; omega)⟩,
      List.forall_mem_cons.mpr ⟨⟨by dsimp only; omega, .inr (by dsimp only; omega)⟩,
        List.forall_mem_cons.mpr ⟨⟨by dsimp only; omega, .inr (by dsimp only; omega)⟩,
          fun q mem => old q mem 24⟩⟩⟩))
    (fit 24 (by omega)) (Method.read_word _ _ _)
  rw [at_ 8, at_ 16, at_ 24] at h3
  exact h3.forget fun q mem => by
    simp only [quad, List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
    tauto

/-- A byte loop copies 32 bytes to the frame. -/
theorem loop {x y : Nat} (b : Stage p H L rs sp g depth I start first l cost m)
    (code : Linked p I start (here, sub)) (round : ByteLoop.Round p here sub x y)
    (source : r x = src) (dest : r y = sp + word off) (stop : r 6 = src + 32)
    (stack : r 2 = sp) (thread : r 27 = g) (read : Span p.readable src 32)
    (apart : DisjointRead (sp + word off) 32 src 32) (avoid : Avoid l [(off, 32)] L.top)
    (fits : L.Fits off 32)
    (other : x ≠ 6 ∧ y ≠ 6 ∧ x ≠ 2 ∧ y ≠ 2 ∧ x ≠ 27 ∧ y ≠ 27 := by decide) :
    CheckedArrives p ⟨here, r, m⟩ fun u => Runs (here + 72) sp g u ∧
      (∀ k, k ≠ 5 → k ≠ x → k ≠ y → u.regs k = r k) ∧
      Stage p H L rs sp g depth I start first (quad off (words m src) ++ l) cost u.mem := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := other
  obtain ⟨u, path, pc, keep, mem⟩ := round.loop (r := r) (m := m) code.1
    (code.now b.kept.frame) (by rw [stop, source]) (by rwa [source, dest]) (by rwa [source])
    (by rw [dest]; exact b.kept.frame.held.high b.kept.frame.held.write fits.inside) ⟨o1, o2⟩
  refine ⟨u, path, ⟨pc, (keep 2 (by decide) (Ne.symm o3) (Ne.symm o4)).trans stack,
    (keep 27 (by decide) (Ne.symm o5) (Ne.symm o6)).trans thread⟩, keep, ?_⟩
  rw [mem, dest, source]
  exact b.fill avoid fits

/-- A byte loop copies 32 bytes of the frame to a new object. -/
theorem send {x y : Nat} (b : Stage p H L rs sp g depth I start first l cost m)
    (code : Linked p I start (here, sub)) (round : ByteLoop.Round p here sub x y)
    (source : r x = sp + word off) (dest : r y = o) (stop : r 6 = sp + word off + 32)
    (stack : r 2 = sp) (thread : r 27 = g) (fits : off + 32 ≤ L.top)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o 32 m)
    (free : ∀ i, i < 32 → ¬H.live first (o + word i))
    (other : x ≠ 6 ∧ y ≠ 6 ∧ x ≠ 2 ∧ y ≠ 2 ∧ x ≠ 27 ∧ y ≠ 27 := by decide) :
    CheckedArrives p ⟨here, r, m⟩ fun u => Runs (here + 72) sp g u ∧
      (∀ k, k ≠ 5 → k ≠ x → k ≠ y → u.regs k = r k) ∧
      Stage p H L rs sp g depth I start first l cost u.mem ∧ H.Grown 0 m u.mem ∧
      ShaReply.argument u.mem o 32 = ShaReply.argument m (sp + word off) 32 := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := other
  have f := b.kept.frame
  obtain ⟨u, path, pc, keep, mem⟩ := round.loop (r := r) (m := m) code.1 (code.now f)
    (by rw [stop, source]) (by rw [source, dest]; exact (own.frame f fits).flip)
    (by rw [source]; exact f.held.high f.held.read fits) (by rw [dest]; exact own.write) ⟨o1, o2⟩
  rw [dest, source] at mem
  have fill : Filled o 32 m (quad 0 (words m (sp + word off))) u.mem := by
    rw [mem]
    exact RV64.Taproot.filled_four own.write.1
  refine ⟨u, path, ⟨pc, (keep 2 (by decide) (Ne.symm o3) (Ne.symm o4)).trans stack,
    (keep 27 (by decide) (Ne.symm o5) (Ne.symm o6)).trans thread⟩, keep,
    b.object own free fill.writes, (own.own (C := writerAssert) (List.mem_singleton_self _)
      fill.writes).grown, argument_words fun j hj => ?_⟩
  have same := quad_words (sp := o) fill.holds j hj
  rwa [show o + word 0 = o from BitVec.add_zero _] at same

/-- The return of a function that changes only its argument slots. -/
theorem called (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters here ret sp g m u)
    (e : GoEffect p writerAssert H (u.regs 2) [(u.regs 2 + 8, n)] more u.mem heap)
    (avoid : Avoid l [(8, n)] L.top) (fits : 8 + n ≤ L.frame) :
    Stage p H L rs sp g depth I start first l (cost + more) heap :=
  b.change (qs := []) (at_.seen (qs := []) e) nofun nofun avoid fits

/-- The routine asks for a new object. -/
theorem make {type : Word × Array (BitVec 8)} {wide : Nat} (makes : ArrayMakes p lib H type wide d)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64NewObjectBase ret sp g m u)
    (text : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject)) (deep : d ≤ depth)
    (even : ret &&& ~~~1 = ret) (desc : Constant p I start type) (x10 : u.regs 10 = type.1)
    (room : H.charge wide ≤ H.room m)
    (avoid : Avoid l [(8, 8)] L.top) (fits : 16 ≤ L.frame)
    (next : ∀ v, Runs ret sp g v →
      Stage p H L rs sp g depth I start first l (cost + H.charge wide) v.mem →
      X86.New p H (v.regs 10) wide m v.mem → Served p lib post v) : Served p lib post u := by
  refine (makes I start u
    (at_.enter b.kept.frame text deep (by unfold Layout.top; omega) even) x10
    (by rw [at_.mem]; exact ⟨desc.1, desc.2.1, desc.now b.kept.frame⟩) (by rwa [at_.mem])).run
    fun v ⟨back, lined, read, write, free, live, zero, effect⟩ => ?_
  rw [at_.mem] at free
  exact next v (at_.back back) (b.called at_ effect avoid fits) ⟨read, write, free, live⟩

/-- A callee writes to an object of the routine that was free at the entry, and
to its argument slots. -/
theorem fills (b : Stage p H L rs sp g depth I start first l cost m)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o k m) (free : ∀ i, i < k → ¬H.live first (o + word i))
    (e : GoEffect p writerAssert H sp [(o, k), (sp + word 8, n)] more m heap)
    (avoid : Avoid l [(8, n)] L.top) (fits : 8 + n ≤ L.frame) :
    Stage p H L rs sp g depth I start first l (cost + more) heap where
  kept := ((b.widen (qs := (o, k) :: rs) fun _ mem => .tail _ mem).change (qs := [(o, k)]) e
    (fun q one => by rw [List.mem_singleton.mp one]; exact .head _)
    (fun q one => by obtain rfl := List.mem_singleton.mp one; exact own) avoid fits).kept
  effect := b.effect.absorb free (e.mono fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, .head _, .refl _⟩
    exact ⟨(sp, L.frame), .tail _ (List.mem_append_right _ (.head _)), 8, rfl, fits⟩)

/-- A slice that the routine does not write keeps its fields. -/
theorem field (b : Stage p H L [] sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) (off k : Nat) (fits : off + k ≤ n) :
    readLE m (src + word off) k = readLE first (src + word off) k :=
  b.effect.read (source.2.1.field off k fits) (b.kept.clear (Source.part source off k fits))

end BtcLean.Impl.ISA.RV64.Buffer.Stage

import BtcLean.Impl.ISA.MultisigScript
import BtcLean.Impl.ISA.MultisigTables
import BtcLean.Impl.ISA.X86.GoFresh
import BtcLean.Impl.ISA.X86.MultisigPaused

/-!
  # The tables of btcd's opcodeCheckMultiSig on x86-64

  The opcode keeps the keys and the signatures in two tables. A short table
  lies in a buffer of the frame at an offset from 504 to 560. A long table is a
  heap object.

  Checked claims:
  * A fresh heap object is such a table, and so is each buffer of the frame.
  * A store to a table keeps the facts between two steps.
  * The tables keep their contents while the opcode writes the rest of its
    frame and the engine.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A table of `n` bytes at `o`. The buffers of the frame have the offsets from
504 to 560, and the known words end at 640. -/
abbrev Block (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp vm : Word) (depth : Nat)
    (o : Word) (n : Nat) (m : Memory) : Prop :=
  ISA.Multisig.Block 504 560 80 p H I sp vm depth o n m

/-- The key table at `keys`, the signature table at `sigs` and the records
`recs` of the signatures that the opcode has taken. -/
abbrev Tables (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (keys sigs : Word) (recs : List Word) (m : Memory) : Prop :=
  ISA.Multisig.Tables 504 560 80 640 p H I sp depth c flags keys sigs recs m

/-- The slice at `src` with capacity `cap` holds the script code. -/
abbrev Scripted (p : Permissions) (H : GoHeap) (sp : Word) (depth : Nat) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (m : Memory) : Prop :=
  ISA.Multisig.Scripted 640 p H sp depth recs src cap code m

/-- The opcode got the table after its entry, or the table is a part of the
buffers in the frame. -/
def Placed (H : GoHeap) (sp : Word) (first : Memory) (o : Word) (n : Nat) : Prop :=
  (∀ i, i < n → ¬H.live first (o + word i)) ∨ ∃ off, o = sp + word off ∧ off + n ≤ 560

/-- The words of the list lie outside the buffers. -/
def Above (l : Fields) : Prop :=
  ∀ q ∈ l, q.1 + q.2.1 ≤ 504 ∨ 560 ≤ q.1 ∧ q.1 + q.2.1 ≤ 640

instance instDecidableAbove (l : Fields) : Decidable (Above l) :=
  inferInstanceAs (Decidable (∀ q ∈ l, _ ∨ _ ∧ _))

/-- The ranges lie in the engine or in the frame outside the buffers. -/
def Far (sp vm : Word) (rs : List (Word × Nat)) : Prop :=
  ∀ r ∈ rs, (∃ off, r.1 = sp + word off ∧ (off + r.2 ≤ 504 ∨ 560 ≤ off ∧ off + r.2 ≤ 640)) ∨
    ∃ off, r.1 = vm + BitVec.ofNat 64 off ∧ off + r.2 ≤ 440

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp o a v vm pc fs new : Word}
  {depth : Nat} {c : Call} {cur : Cursor} {index d ops cost more n k off j : Nat}
  {flags : Script.Flags} {script : List UInt8} {start first m heap : Memory} {l : Fields}
  {r : Nat → Word} {f : Flags} {post : State → Prop} {keys sigs src : Word} {recs : List Word}
  {rs : List (Word × Nat)} {cap : Nat} {code : List UInt8}

/-- A block of the opcode writes far from the tables. -/
theorem far_frame : Far sp vm [(sp + word 0, 504), (sp + word 560, 80)] := fun r mem => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨0, rfl, .inl (of_decide_eq_true rfl)⟩
  exact .inl ⟨560, rfl, .inr (of_decide_eq_true rfl)⟩

/-- A pop writes far from the tables. -/
theorem far_pop (few : n ≤ 504) : Far sp vm [(vm + 296, 8), (sp + word 0, n)] := fun r mem => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inr ⟨296, rfl, of_decide_eq_true rfl⟩
  exact .inl ⟨0, rfl, .inl (by dsimp only; omega)⟩

namespace Paused

/-- The part of the stack area below the buffers. -/
theorem lower (h : Paused p H I sp depth c start first d ops cost l m) :
    GoFrame p H ⟨sp, depth, 504⟩ c.thread I start m :=
  h.frame.enter (d := depth) (top := 504) le_rfl (show 504 ≤ 640 by decide)

/-- A new heap object is a table. -/
theorem fresh (h : Paused p H I sp depth c start first d ops cost l m)
    (env : Env p I c cur index flags script start) (fresh : Fresh p H o n m heap)
    (even : n % 8 = 0) : Block p H I sp c.vm depth o n heap :=
  .fresh h.frame (by decide) (by decide) ((h.engine env).mono fun _ both => both.1) fresh.read
    fresh.write fresh.free fresh.live (fresh.lined even)

/-- A buffer of the frame is a table. -/
theorem buffer (h : Paused p H I sp depth c start first d ops cost l m)
    (env : Env p I c cur index flags script start) (low : 504 ≤ off) (fits : off + n ≤ 560)
    (even : off % 8 = 0) : Block p H I sp c.vm depth (sp + word off) n m :=
  .buffer h.frame ((h.engine env).mono fun _ both => both.2) low fits (by decide) (by decide) even

/-- A write to a table keeps the facts between two steps. -/
theorem stored (h : Paused p H I sp depth c start first d ops cost l m)
    (b : Block p H I sp c.vm depth o n m) (place : Placed H sp first o n) (above : Above l)
    (writes : Changes [(o, n)] m heap) :
    Paused p H I sp depth c start first d ops cost l heap ∧ GoSpent H sp [(o, n)] 0 m heap := by
  have e : GoEffect p writerAssert H sp [(o, n)] 0 m heap := b.own.own (.head _) writes
  have words : Segwit.Holds heap sp l := fun q mem => by
    refine (writes.read (.single ?_)).trans (h.stage.kept.holds q mem)
    rcases above q mem with small | ⟨big, fits⟩
    · exact (b.below h.lower).field q.1 q.2.1 small
    have := b.high.field (q.1 - 560) q.2.1 (by omega)
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' big] at this
    exact this
  refine ⟨{
    stage := ⟨⟨h.frame.after e fun x mem r one => ?_, .refl, words, h.stage.kept.inside⟩, ?_⟩
    lent := fun q mem => (h.lent q mem).after e.grown
    items := (writes.read (.single (b.engine.field 296 8 (by decide)))).trans h.items
    count := (writes.read (.single (b.engine.field 376 8 (by decide)))).trans h.count },
    ⟨e.grown, e.kept⟩⟩
  · obtain rfl := List.mem_singleton.mp one
    exact b.own.apart x mem
  rcases place with free | ⟨off, rfl, fits⟩
  · exact h.stage.effect.fresh free writes
  exact h.stage.effect.trans (e.mono fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨(sp, 592), List.mem_append_right _ (.head _), off, rfl, by dsimp only; omega⟩)

/-- The opcode stores a word to a table and continues with its code in place. -/
theorem store (user : Canonical p) (h : Paused p H I sp depth c start first d ops cost l m)
    (text : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (b : Block p H I sp c.vm depth o n m) (place : Placed H sp first o n) (above : Above l)
    (j k : Nat) (at_ : a = o + word j) (fits : j + k ≤ n)
    (run : ∀ q, q = storeLE k m a v → Paused p H I sp depth c start first d ops cost l q →
      GoSpent H sp [(o, n)] 0 m q → Mapped here btcdAMD64OpCheckMultiSig q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post := by
  subst at_
  have next := h.stored b place above (heap := storeLE k m (o + word j) v)
    (.store (List.mem_singleton_self _) fits rfl _ _)
  exact ⟨user.write (b.own.write.field _ _ fits), run _ rfl next.1 next.2 (text.now next.1.frame)⟩

end Paused

/-- Far writes miss a table. -/
theorem block_far (b : Block p H I sp c.vm depth o n m)
    (f : GoFrame p H ⟨sp, depth, 504⟩ c.thread I start m) (far : Far sp c.vm rs) :
    Clear rs o n := by
  intro r mem
  rcases far r mem with ⟨off, at_, low | ⟨big, fits⟩⟩ | ⟨off, at_, fits⟩ <;> rw [at_]
  · exact ((b.below f).field off _ low).flip
  · have := b.high.field (off - 560) r.2 (by omega)
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' big] at this
    exact this.flip
  exact (b.engine.field off _ fits).flip

/-- Far writes spare the tables. -/
theorem tables_far (t : Tables p H I sp depth c flags keys sigs recs m)
    (f : GoFrame p H ⟨sp, depth, 504⟩ c.thread I start m) (s : GoSpent H sp rs cost m heap)
    (far : Far sp c.vm rs) : Tables p H I sp depth c flags keys sigs recs heap :=
  t.keep s (block_far t.keyBlock f far)
    (fun j lt => (block_far t.sigBlock f far).field _ 8 (by have := t.few; omega))
    fun rec mem => block_far (t.blocks rec mem) f far

/-- Writes to the frame spare the script code. -/
theorem scripted_frame (h : Scripted p H sp depth recs src cap code m)
    (f : GoFrame p H ⟨sp, depth, layout.top⟩ c.thread I start m)
    (s : GoSpent H sp [(sp + word 0, 504), (sp + word 560, 80)] cost m heap) :
    Scripted p H sp depth recs src cap code heap :=
  h.spent f.held s fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨0, rfl, of_decide_eq_true rfl⟩
    exact ⟨560, rfl, of_decide_eq_true rfl⟩

end BtcLean.Impl.ISA.X86.Multisig

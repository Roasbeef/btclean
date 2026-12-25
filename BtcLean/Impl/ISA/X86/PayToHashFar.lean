import BtcLean.Impl.ISA.X86.PayToHashDropRun
import BtcLean.Impl.ISA.X86.PayToHashGetRun
import BtcLean.Impl.ISA.X86.PayToHashView

/-!
  # Objects that a part of Step does not change on x86-64

  Checked claims:
  * An object apart from the written records keeps its bytes.
  * A new object lies apart from every object that existed before.
  * A callee sees the engine that its caller holds.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g vm main o b x ret data len room : Word}
  {rs : List (Word × Nat)} {depth cost n k d slots : Nat} {I J : Word → Prop}
  {start first m heap : Memory} {l E F : Fields} {u : State} {a : StackArea}

/-- The reads in a range agree in two memories. -/
def Same (m first : Memory) (b : Word) (n : Nat) : Prop :=
  ∀ off k, off + k ≤ n → readLE m (b + word off) k = readLE first (b + word off) k

/-- A slice header in such a range. -/
theorem Same.header (h : Same m first b n) (fits : 24 * k + 24 ≤ n)
    (slice : SliceAt first (b + word (24 * k)) data len room) :
    SliceAt m (b + word (24 * k)) data len room := by
  have at_ (off : Nat) : b + word (24 * k) + BitVec.ofNat 64 off = b + word (24 * k + off) := by
    rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have one := h (24 * k) 8 (by omega)
  have two := h (24 * k + 8) 8 (by omega)
  have three := h (24 * k + 16) 8 (by omega)
  rw [← at_] at two three
  obtain ⟨s1, s2, s3⟩ := slice
  have zero : b + word (24 * k) + 0 = b + word (24 * k) := BitVec.add_zero _
  rw [zero] at s1
  exact ⟨zero.symm ▸ one.trans s1, two.trans s2, three.trans s3⟩

/-- Copies of headers in such a range. -/
theorem Copied.from {c : Memory} {dst : Word} {i : Nat} (h : Same m first b n)
    (fits : 24 * i + 24 ≤ n) (copied : Copied c m dst b i) : Copied c first dst b i := by
  have at_ (off : Nat) : b + word (24 * i) + BitVec.ofNat 64 off = b + word (24 * i + off) := by
    rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have one := h (24 * i) 8 (by omega)
  have two := h (24 * i + 8) 8 (by omega)
  have three := h (24 * i + 16) 8 (by omega)
  rw [← at_] at two three
  obtain ⟨s1, s2, s3⟩ := copied
  exact ⟨s1.trans one, s2.trans two, s3.trans three⟩

/-- The copies stay where the range keeps its bytes. -/
theorem Copied.stays {c d : Memory} {dst : Word} {i : Nat} (h : Same d c dst n)
    (fits : 24 * i + 24 ≤ n) (copied : Copied c m dst b i) : Copied d m dst b i :=
  h.header fits copied

/-- The front part of a slice. -/
theorem source_front (h : Source p H a m b n) (le : k ≤ n) : Source p H a m b k :=
  ⟨span_front h.1 le, span_front h.2.1 le, span_front h.2.2 le⟩

/-- A part of a slice. -/
theorem part_source (h : Source p H a m b n) (off k : Nat) (fits : off + k ≤ n) :
    Source p H a m (b + word off) k :=
  ⟨h.1.field off k fits, h.2.1.field off k fits, h.2.2.field off k fits⟩

/-- The steps of a routine keep an object that lies apart from its records. -/
theorem _root_.BtcLean.Impl.ISA.X86.Stage.far
    (b' : Stage p H L rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first b n) (clear : Clear rs b n) :
    Source p H ⟨sp, depth, L.top⟩ m b n ∧ Same m first b n := by
  refine ⟨⟨source.1, source.2.1.mono fun _ s => s.grown b'.effect.grown, source.2.2⟩,
    fun off k fits => b'.effect.read (source.2.1.field off k fits) fun r mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact (clear r mem).field off k fits
  exact (b'.kept.clear source r mem).field off k fits

/-- They keep a string that lies apart from their records. -/
theorem _root_.BtcLean.Impl.ISA.X86.Stage.string {bytes : List UInt8}
    (b' : Stage p H L rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first b bytes.length) (clear : Clear rs b bytes.length)
    (stored : Stored b bytes first) : Stored b bytes m := fun i hi =>
  (b'.effect.kept _ (source.2.1.2 i hi) fun r mem => (List.mem_append.mp mem).elim
    (fun mem => clear r mem i hi) fun mem => b'.kept.clear source r mem i hi).trans (stored i hi)

/-- A new object lies apart from every object in use. -/
theorem _root_.BtcLean.Impl.ISA.X86.New.clear (h : New p H o n m heap)
    (source : Source p H a m b k) : DisjointRead b k o n := by
  intro i lt
  by_contra! inside
  refine h.free i lt ?_
  have at_ := (source.2.1.2 _ inside).live
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at at_
  convert at_ using 1
  simp only [word]
  bv_omega

/-- A callee sees the engine of its caller. -/
theorem Engine.enter (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main E)
    (k : Kept p H L sp g depth J start first l cost m) (at_ : Enters x ret sp g m u)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top) :
    Engine p H ⟨u.regs 4, d, slots⟩ I u.mem vm main E := by
  have inner := k.rebase.entered at_ (by omega)
  rw [← area_enter (depth := depth) (slots := L.top) at_]
  exact (e.kept inner).callee inner.frame deep fits

/-- Steps that write only the engine keep an item of the stack. -/
theorem ItemAt.past {slot ptr : Word} {bytes : List UInt8}
    (h : ItemAt p H ⟨sp, depth, L.top⟩ vm first slot ptr room bytes)
    (b' : Stage p H L [(vm, 440)] sp g depth I start first l cost m)
    (one : DisjointRead vm 440 slot 24) (two : DisjointRead vm 440 ptr bytes.length) :
    ItemAt p H ⟨sp, depth, L.top⟩ vm m slot ptr room bytes := by
  refine h.after b'.effect (fun r mem => ?_) fun r mem => ?_
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact one
    exact b'.kept.clear h.place r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact two
  exact b'.kept.clear h.source r mem

/-- The return of a callee that changes parts of the records. -/
theorem _root_.BtcLean.Impl.ISA.X86.Stage.settle {qs : List (Word × Nat)} {more : Nat}
    (b' : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters x ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) (qs ++ [(u.regs 4 + 8, n)]) more u.mem heap)
    (cover : ∀ q ∈ qs, ∃ r ∈ rs, Inside q r)
    (own : ∀ q ∈ qs, GoOwned p H ⟨sp, depth, L.top⟩ I q.1 q.2 m)
    (avoid : Segwit.Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    GoEffect p writerAssert H sp (qs ++ [(sp, n)]) more m heap ∧
      Stage p H L rs sp g depth I start first l (cost + more) heap := by
  have ⟨back, wide⟩ := (b'.widen (qs := qs ++ rs) fun r mem => List.mem_append_right _ mem).visit
    at_ deep e (fun q mem => List.mem_append_left _ mem) own avoid fits
  refine ⟨back, wide.kept, wide.effect.mono fun q mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨r, one, inside⟩ := cover q mem
      exact ⟨r, List.mem_append_left _ one, inside⟩
    exact ⟨q, List.mem_append_left _ mem, .refl q⟩
  exact ⟨q, List.mem_append_right _ mem, .refl q⟩

/-- A callee has changed the length of the stack, some of its slots and its
argument slots. -/
theorem Engine.resized {more : Nat} {v : Word}
    (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main E)
    (k : Kept p H L sp g depth J start m l 0 m)
    (effect : GoEffect p writerAssert H sp ([(vm + 296, 8), (main, 24 * 1003)] ++ [(sp, n)]) more
      m heap) (value : readLE heap (vm + 296) 8 = v) (fits : n ≤ L.frame)
    (free : spares 296 8 E = true) (same : F = E.map (replaced 296 8 v)) :
    Engine p H ⟨sp, depth, L.top⟩ I heap vm main F := by
  refine e.change effect 296 8 (by decide) value (fun q mem ne r one => ?_) same
  have small := e.inside q mem
  have order := List.all_eq_true.mp free q mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at order
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact (fields_apart (a := vm) (i := 296) (k := 8) (by omega) (by decide) (by omega) :
      DisjointRead (vm + word 296) 8 (vm + word q.1) q.2.1)
  · exact e.apart.field _ _ small
  have low := k.clear (e.source q.1 q.2.1 small) (sp, L.frame) (.head _)
  exact fun i hi => fits.trans (low i hi)

end BtcLean.Impl.ISA.X86.PayToHash

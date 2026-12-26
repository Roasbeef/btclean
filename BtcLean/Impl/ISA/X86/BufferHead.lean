import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # A Go routine and an object of its caller on x86-64

  The methods of bytes.Buffer get the address of the buffer. They load and
  store its fields while they also use their own frame.

  Checked claims:
  * The known fields survive a store to the frame and every call that spares
    the object.
  * A store to a field keeps the other known fields.
  * A slice that the routine does not write keeps its bytes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A slice that the routine does not write keeps its bytes. -/
theorem Stage.same {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
    {sp g src : Word} {depth cost n : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
    (b : Stage p H L rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) (clear : Clear rs src n) :
    ∀ i, i < n → m (src + word i) = first (src + word i) := fun i hi =>
  b.effect.kept _ (source.2.1.2 i hi) fun r mem => (List.mem_append.mp mem).elim
    (clear r · i hi) (b.kept.clear source r · i hi)

/-- Such a slice stays in use. -/
theorem Stage.source {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
    {sp g src : Word} {depth cost n : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
    (b : Stage p H L rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) :
    Source p H ⟨sp, depth, L.top⟩ m src n :=
  ⟨source.1, source.2.1.mono fun _ s => s.grown b.effect.grown, source.2.2⟩

/-- The routine with the frame at `sp` between two calls, and the object of
`n` bytes at `o` with the known fields `E`. The routine may write the object. -/
structure Handles (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat))
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat)
    (o : Word) (n : Nat) (E : Fields) (m : Memory) : Prop where
  /-- The frame and its known words. -/
  stage : Stage p H L rs sp g depth I start first l cost m
  /-- The routine may write the object. -/
  own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m
  /-- The object is among the changes of the routine. -/
  mine : (o, n) ∈ rs
  /-- The known fields. -/
  holds : Holds m o E
  /-- They lie in the object. -/
  inside : ∀ q ∈ E, q.1 + q.2.1 ≤ n

namespace Handles

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g o w x base pc fs : Word} {depth cost more n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l l' E F : Fields} {code : Array (BitVec 8)} {r : Nat → Word}
  {f : Flags} {post : State → Prop}

/-- The routine may write more records than it does. -/
theorem widen {qs : List (Word × Nat)}
    (b : Handles p H L rs sp g depth I start first l cost o n E m) (sub : ∀ r ∈ rs, r ∈ qs) :
    Handles p H L qs sp g depth I start first l cost o n E m :=
  { b with
    stage := b.stage.widen sub
    mine := sub _ b.mine }

/-- Some known words and fields are no longer needed. -/
theorem forget (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (words : ∀ q ∈ l', q ∈ l) (fields : ∀ q ∈ F, q ∈ E) :
    Handles p H L rs sp g depth I start first l' cost o n F m where
  stage := b.stage.forget words
  own := b.own
  mine := b.mine
  holds q mem := b.holds q (fields q mem)
  inside q mem := b.inside q (fields q mem)

/-- The current memory can serve as the one at the entry. -/
theorem rebase (b : Handles p H L rs sp g depth I start first l cost o n E m) :
    Handles p H L rs sp g depth I start m l 0 o n E m := { b with stage := b.stage.rebase }

/-- The steps before a rebase and those after it. -/
theorem join (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (c : Handles p H L rs sp g depth I start m l' more o n F heap) :
    Handles p H L rs sp g depth I start first l' (cost + more) o n F heap :=
  { c with stage := b.stage.join c.stage }

/-- Steps that change only the frame. -/
theorem turn (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (k : Kept p H L sp g depth I start m l' more heap) :
    Handles p H L rs sp g depth I start first l' (cost + more) o n E heap where
  stage := b.stage.turn k
  own := b.own.after k.effect.grown
  mine := b.mine
  holds q mem := (k.word ((Source.owned b.own).part q.1 q.2.1 (b.inside q mem))).trans
    (b.holds q mem)
  inside := b.inside

/-- The first field of the object. -/
theorem front (b : Handles p H L rs sp g depth I start first l cost o n E m) {k : Nat}
    (mem : (0, k, x) ∈ E) : readLE m o k = x := by
  simpa [word] using b.holds _ mem

/-- A field of the object can be read. -/
theorem get (user : Canonical p) (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (off k : Nat) (fits : off + k ≤ n) : UserSpan p.readable (o + word off) k :=
  user.read (b.own.read.field off k fits)

/-- The first field can be read. -/
theorem top (user : Canonical p) (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (k : Nat) (fits : 0 + k ≤ n) : UserSpan p.readable o k := by
  simpa [word] using b.get user 0 k fits

/-- The routine stores a word to its frame and continues with its code in
place. -/
theorem save (user : Canonical p) (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Handles p H L rs sp g depth I start first ((off, k, x) :: l) cost o n E q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post :=
  b.stage.kept.put user text off k avoid fits value fun q k => run q (b.turn k)

/-- The routine spills a value that it does not use later. -/
theorem spill (user : Canonical p) (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n E q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post :=
  b.stage.kept.spill user text off k avoid fits fun q k => run q (b.turn k)

/-- The routine stores a field of the object and continues with its code in
place. -/
theorem fill (user : Canonical p) (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid E [(off, k)] n)
    (fits : off + k ≤ n)
    (value : ∀ q, readLE (storeLE k q (o + word off) w) (o + word off) k = x)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n ((off, k, x) :: E) q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (o + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (o + word off) w, fs⟩ post := by
  have filled : Filled o n m E m := ⟨fun _ _ => rfl, b.inside, b.holds⟩
  have next := filled.store (w := w) b.own.write.1 off k avoid fits (value m)
  refine b.stage.store user text b.own b.mine off k rfl fits fun q eq stage e text =>
    run q ⟨stage, b.own.after e.grown, b.mine, ?_, next.inside⟩ text
  rw [eq]
  exact next.holds

/-- The routine stores the first field. -/
theorem fillBase (user : Canonical p)
    (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (k : Nat) (avoid : Avoid E [(0, k)] n)
    (fits : 0 + k ≤ n) (value : ∀ q, readLE (storeLE k q o w) o k = x)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n ((0, k, x) :: E) q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable o k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m o w, fs⟩ post := by
  have zero : o + word 0 = o := BitVec.add_zero _
  have done := b.fill (w := w) (x := x) (pc := pc) (r := r) (f := f) (fs := fs) user text 0 k avoid
    fits (by rw [zero]; exact value) run
  rwa [zero] at done

end Handles

/-- `part% b off k x` is the fact that the object holds `x` in its field of `k`
bytes at the offset `off`. -/
macro (name := knownPart) "part% " b:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Handles.holds $b ($off, $k, $x) (by field_mem))

end BtcLean.Impl.ISA.X86

import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
# Steps that may change the memory of a coin view

A coin view owns a table with many blocks. A call for one coin may add blocks,
return blocks and change any byte of the table. The caller names the ranges `F` of
the view before the call. After the call the view has new ranges `F'`. A byte of
`F'` was a byte of `F`, or it was not in use before the call.

Checked claims:

* `Since.through`: a step that only returns blocks of the view is such a step.
* `Through.view`: the view can include more ranges.
* `Through.join`: two steps in a row are one step.
* `Gained.apart`: a block in bytes that were free or of the view is apart from the ranges
  in use outside the view.
* `Through.owned`, `Through.copy`: a range in use that is apart from the view and
  from the stack stays in use and keeps its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {R : Memory → Nat → Prop}
  {S T F F' F'' gone : List (Word × Nat)} {c d n : Nat} {m mid heap : Memory} {a : Word}

/-- A byte in use that was not a byte of the ranges `F` is not one of `F'`. -/
def Spread (H : Heap ok) (m : Memory) (F F' : List (Word × Nat)) : Prop :=
  ∀ x, H.taken m x → Outside F x → Outside F' x

/-- Only the ranges `F` of a view, the ranges `S` and bytes that were not in use
have changed. The view may have returned blocks. The step costs at most `c`
units of the room `R`, which includes what the view needs for itself. -/
structure Through (H : Heap ok) (R : Memory → Nat → Prop) (F S : List (Word × Nat))
    (c : Nat) (m heap : Memory) : Prop where
  /-- Other bytes in use have their old values. -/
  keeps : H.Keeps (F ++ S) m heap
  /-- Bytes in use stay in use, apart from those of the view. -/
  used : ∀ x, H.taken m x → Outside F x → H.taken heap x
  /-- So do the blocks. -/
  blocks : ∀ a k, 0 < k → a ≠ 0#64 → H.block m a k → Outside F a → H.block heap a k
  /-- The cost. -/
  room : ∀ k, R m (k + c) → R heap k

/-- The ranges stay the same. -/
theorem Spread.refl : Spread H m F F := fun _ _ out => out

/-- A step that returns no block outside the view. -/
theorem Since.through (h : Since H gone S c m heap) (few : ∀ g ∈ gone, ∃ f ∈ F, Part g f)
    (some : ∀ g ∈ gone, 0 < g.2) (room : ∀ k, R m (k + c) → R heap k) :
    Through H R F S c m heap := by
  have away {x : Word} (out : Outside F x) : Outside gone x := outside_iff.mpr fun g mem hit => by
    obtain ⟨f, mem, part⟩ := few g mem
    exact outside_iff.mp out f mem (part x hit)
  refine ⟨h.keeps.parts fun q mem => ?_, fun x own out => h.used x own (away out),
    fun a k pos nonzero live out => h.blocks a k pos nonzero live fun g mem eq => ?_, room⟩
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨f, mem, part⟩ := few q mem
      exact ⟨f, List.mem_append_left _ mem, part⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  · refine outside_iff.mp (away out) g mem ?_
    rw [Hits, eq, BitVec.sub_self]
    exact some g mem

/-- A step that leaves the view alone. -/
theorem Since.beside (h : Since H [] S c m heap) (room : ∀ k, R m (k + c) → R heap k) :
    Through H R F S c m heap := h.through (by simp) (by simp) room

/-- The same step without a view. -/
theorem Since.plain (h : Since H [] S c m heap) : Through H H.room F S c m heap :=
  h.beside h.room

/-- A room includes every smaller one. -/
theorem rooms_fewer (less : ∀ m k, R m (k + 1) → R m k) (all : R m (c + n)) : R m c := by
  induction n with
  | zero => exact all
  | succ n ih => exact ih (less _ _ all)

/-- A step that costs less. -/
theorem Through.less (h : Through H R F S c m heap) (less : ∀ m k, R m (k + 1) → R m k)
    (le : c ≤ d) : Through H R F S d m heap :=
  { h with room := fun k all => h.room k (rooms_fewer less (n := d - c) (by
      rwa [Nat.add_assoc, Nat.add_sub_cancel' le])) }

/-- Larger ranges. -/
theorem Through.parts (h : Through H R F S c m heap) (inside : ∀ q ∈ S, ∃ r ∈ T, Part q r) :
    Through H R F T c m heap := by
  refine { h with keeps := h.keeps.parts fun q mem => ?_ }
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨q, List.mem_append_left _ mem, .refl⟩
  · obtain ⟨r, mem, part⟩ := inside q mem
    exact ⟨r, List.mem_append_right _ mem, part⟩

/-- A larger view. A range of the step may become a part of the view. -/
theorem Through.view (h : Through H R F S c m heap) (one : ∀ f ∈ F, ∃ g ∈ F', Part f g)
    (two : ∀ q ∈ S, ∃ g ∈ F' ++ T, Part q g) : Through H R F' T c m heap := by
  have away {x : Word} (out : Outside F' x) : Outside F x := outside_iff.mpr fun f mem hit => by
    obtain ⟨g, mem, part⟩ := one f mem
    exact outside_iff.mp out g mem (part x hit)
  refine ⟨h.keeps.parts fun q mem => ?_, fun x own out => h.used x own (away out),
    fun a k pos nonzero live out => h.blocks a k pos nonzero live (away out), h.room⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨g, mem, part⟩ := one q mem
    exact ⟨g, List.mem_append_left _ mem, part⟩
  · exact two q mem

/-- Two steps in a row. -/
theorem Through.join (h : Through H R F S c m mid) (k : Through H R F' T d mid heap)
    (new : Spread H m F F') (inside : ∀ q ∈ T, (∃ r ∈ F ++ S, Part q r) ∨ Unused H m q) :
    Through H R F S (c + d) m heap := by
  refine ⟨fun x own gap => ?_, fun x own out => k.used x (h.used x own out) (new x own out),
    fun a j pos nonzero live out => ?_, fun j all => ?_⟩
  · have first := h.keeps x own gap
    have outer := outside_iff.mp gap
    have second := k.keeps x first.2 (outside_iff.mpr fun q mem hit => ?_)
    · exact ⟨second.1.trans first.1, second.2⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp (new x own (outside_iff.mpr fun f mem =>
        outer f (List.mem_append_left _ mem))) q mem hit
    · rcases inside q mem with ⟨r, mem, part⟩ | fresh
      · exact outer r mem (part x hit)
      · exact fresh x hit own
  · have mine : H.taken m a := by
      have := H.inside m a j live 0 pos
      rwa [word, BitVec.add_zero] at this
    exact k.blocks a j pos nonzero (h.blocks a j pos nonzero live out) (new a mine out)
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- The ranges after two steps. -/
theorem Spread.trans (h : Spread H m F F') (step : Through H R F S c m mid)
    (k : Spread H mid F' F'') :
    Spread H m F F'' := fun x own out => k x (step.used x own out) (h x own out)

/-- A range that is apart from the ranges of a list has no byte in them. -/
theorem outside_apart (own : ∀ f ∈ F, Apart f (a, n)) {x : Word} (hit : Hits (a, n) x) :
    Outside F x := outside_iff.mpr fun f mem => fun other => own f mem x other hit

/-- A range in use that is apart from the old ranges is apart from the new ones. -/
theorem Spread.apart (h : Spread H m F F') (own : H.Owned m a n) (off : ∀ f ∈ F, Apart f (a, n)) :
    ∀ f ∈ F', Apart f (a, n) := fun f mem x hit other =>
  outside_iff.mp (h x (own.hit (r := (a, n)) other) (outside_apart off other)) f mem hit

/-- The bytes of a new block were free, or they were bytes of the view. A view may return blocks,
and a later request may get them again. -/
def Gained (H : Heap ok) (m : Memory) (F : List (Word × Nat)) (b : Word × Nat) : Prop :=
  ∀ x, Hits b x → Outside F x → ¬H.taken m x

/-- A block that was not in use is new for every view. -/
theorem Unused.gained {b : Word × Nat} (h : Unused H m b) : Gained H m F b :=
  fun x hit _ => h x hit

/-- A new block is apart from a range that was in use outside the view. -/
theorem Gained.apart {b : Word × Nat} (new : Gained H m F b) (own : H.Owned m a n)
    (off : ∀ f ∈ F, Apart f (a, n)) : Apart b (a, n) := fun x hit other =>
  new x hit (outside_apart off other) (own.hit (r := (a, n)) other)

/-- A range in use that is apart from the view stays in use. -/
theorem Through.owned (h : Through H R F S c m heap) (own : H.Owned m a n)
    (off : ∀ f ∈ F, Apart f (a, n)) : H.Owned heap a n := fun i lt =>
  h.used _ (own i lt) (outside_apart off (hits_offset lt))

/-- It keeps its bytes when it is apart from the stack too. -/
theorem Through.copy (h : Through H R F S c m heap) (own : H.Owned m a n)
    (off : ∀ q ∈ F ++ S, Apart q (a, n)) : Copy m heap a a n := fun _ lt =>
  h.keeps.byte own (fun r mem => (off r mem).reads) lt

end BtcLean.Impl.ISA.RV64.Chain

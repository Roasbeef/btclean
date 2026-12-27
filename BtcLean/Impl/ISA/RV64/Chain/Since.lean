import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # What a function with new and returned blocks leaves alone

  A reject path of Core builds strings, copies them and returns them. Each
  step may request blocks and may return blocks. `Since` bounds the effect
  of one or more steps from the view of the caller. The caller's bytes
  outside the listed ranges and the caller's blocks are the same afterwards.

  Checked claims:
  * Stores to ranges in use, a request and a return are such steps.
  * `Since.trans`: steps compose. The later step may change blocks that were
    not in use at the start, and may return them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {S T gone rs : List (Word × Nat)}
  {c d n : Nat} {m1 m mid heap : Memory} {a : Word} {b : Word × Nat}

/-- Only writable bytes have changed since the memory `m`. The tactics carry this fact
along with every step. -/
def Later (p : Permissions) (m heap : Memory) : Prop := Frozen p m heap

/-- Nothing has changed. -/
theorem Later.refl : Later p m m := Frozen.refl

/-- One more step. -/
theorem Later.frozen (h : Later p m1 m) (keep : Frozen p m heap) : Later p m1 heap :=
  Frozen.trans h keep

/-- No byte of the range is in use. -/
def Unused (H : Heap ok) (m : Memory) (b : Word × Nat) : Prop := ∀ x, Hits b x → ¬H.taken m x

/-- Only the ranges `S`, the returned blocks `gone` and bytes that were not in
use have changed. The step costs at most `c` units of the room. -/
structure Since (H : Heap ok) (gone S : List (Word × Nat)) (c : Nat) (m heap : Memory) : Prop where
  /-- Other bytes in use have their old values. -/
  keeps : H.Keeps (gone ++ S) m heap
  /-- Bytes in use stay in use, apart from the returned blocks. -/
  used : ∀ x, H.taken m x → Outside gone x → H.taken heap x
  /-- So do the blocks. -/
  blocks : ∀ a k, 0 < k → a ≠ 0#64 → H.block m a k → (∀ b ∈ gone, a ≠ b.1) → H.block heap a k
  /-- The cost. -/
  room : ∀ k, H.room m (k + c) → H.room heap k

/-- A smaller number of requests. -/
theorem room_fewer {k n : Nat} (h : H.room m (k + n)) : H.room m k := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (H.room_less m (k + n) h)

/-- Nothing has happened. -/
theorem Since.refl : Since H [] S 0 m m :=
  ⟨.refl, fun _ own _ => own, fun _ _ _ _ live _ => live, fun _ all => all⟩

/-- Stores to ranges in use. -/
theorem Since.changes (h : Changes S m heap) (own : ∀ q ∈ S, H.Owned m q.1 q.2) :
    Since H [] S 0 m heap := by
  obtain ⟨taken, block, room⟩ := Heap.same h own
  exact ⟨.changes h own, fun x mine _ => taken ▸ mine, fun a k _ _ live _ => block ▸ live,
    fun k all => room ▸ all⟩

/-- A request. -/
theorem Since.grant (g : H.Grant S m heap n a) : Since H [] S (units n) m heap :=
  ⟨g.keeps, fun x own _ => g.taken x own, fun a k _ _ live _ => g.blocks a k live, g.room⟩

/-- The new block was not in use. -/
theorem unused_grant (g : H.Grant S m heap n a) : Unused H m (a, n) := fun x hit => by
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact g.fresh i lt

/-- A returned block. -/
theorem Since.release (g : H.Release S m heap a n) : Since H [(a, n)] S 0 m heap := by
  refine ⟨g.keeps, fun x own gap => g.taken x own (gap _ (.head _)), fun b k _ _ live ne =>
    g.blocks b k live (ne _ (.head _)), g.room⟩

/-- A step that costs less. -/
theorem Since.less (h : Since H gone S c m heap) (le : c ≤ d) : Since H gone S d m heap :=
  { h with room := fun k all => h.room k (room_fewer (n := d - c) (by
      rwa [Nat.add_assoc, Nat.add_sub_cancel' le])) }

/-- Larger ranges. -/
theorem Since.parts (h : Since H gone S c m heap) (inside : ∀ q ∈ S, ∃ r ∈ T, Part q r) :
    Since H gone T c m heap := by
  refine { h with keeps := h.keeps.parts fun q mem => ?_ }
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨q, List.mem_append_left _ mem, .refl⟩
  · obtain ⟨r, mem, part⟩ := inside q mem
    exact ⟨r, List.mem_append_right _ mem, part⟩

/-- A range that is not in use now was not in use earlier. -/
theorem Unused.since (h : Since H [] S c m mid) (new : Unused H mid b) : Unused H m b :=
  fun x hit own => new x hit (h.used x own (by simp [Outside]))

/-- A new block is apart from every range in use. -/
theorem Unused.apart (new : Unused H m b) (own : H.Owned m a n) : Apart b (a, n) :=
  fun x hit other => new x hit (own.hit (r := (a, n)) other)

/-- Two steps in a row. -/
theorem Since.trans (h : Since H [] S c m mid) (k : Since H gone T d mid heap)
    (back : ∀ b ∈ gone, 0 < b.2 ∧ Unused H m b)
    (inside : ∀ q ∈ T, (∃ r ∈ S, Part q r) ∨ Unused H m q) : Since H [] S (c + d) m heap := by
  have still (x : Word) (own : H.taken m x) : H.taken mid x := h.used x own (by simp [Outside])
  have away (x : Word) (own : H.taken m x) : Outside gone x := outside_iff.mpr fun b mem hit =>
    (back b mem).2 x hit own
  refine ⟨fun x own gap => ?_, fun x own _ => k.used x (still x own) (away x own),
    fun a j pos nonzero live _ => ?_, fun j all => ?_⟩
  · have first := h.keeps x own gap
    have second := k.keeps x first.2 (outside_iff.mpr fun q mem hit => ?_)
    · exact ⟨second.1.trans first.1, second.2⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact (back q mem).2 x hit own
    · rcases inside q mem with ⟨r, mem, part⟩ | new
      · exact outside_iff.mp gap r mem (part x hit)
      · exact new x hit own
  · have mine : H.taken m a := by
      have := H.inside m a j live 0 pos
      rwa [word, BitVec.add_zero] at this
    refine k.blocks a j pos nonzero (h.blocks a j pos nonzero live (by simp)) fun b mem eq => ?_
    refine (back b mem).2 a ?_ mine
    rw [Hits, eq, BitVec.sub_self]
    exact (back b mem).1
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- A step in front of one that returns blocks of the caller. -/
theorem Since.before (h : Since H [] S c m mid) (k : Since H gone T d mid heap)
    (inside : ∀ q ∈ T, ∃ r ∈ S, Part q r) : Since H gone S (c + d) m heap := by
  have still (x : Word) (own : H.taken m x) : H.taken mid x := h.used x own (by simp [Outside])
  refine ⟨fun x own gap => ?_, fun x own gap => k.used x (still x own) gap,
    fun a j pos nonzero live ne =>
      k.blocks a j pos nonzero (h.blocks a j pos nonzero live (by simp)) ne, fun j all => ?_⟩
  · have first := h.keeps x own fun q mem => gap q (List.mem_append_right _ mem)
    have second := (k.parts inside).keeps x first.2 gap
    exact ⟨second.1.trans first.1, second.2⟩
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- A range in use that is clear of the changes stays in use. -/
theorem Since.owned (h : Since H [] S c m heap) (own : H.Owned m a n) : H.Owned heap a n :=
  fun i lt => h.used _ (own i lt) (by simp [Outside])

/-- And it keeps its bytes. -/
theorem Since.copy (h : Since H [] S c m heap) (own : H.Owned m a n)
    (gap : ∀ q ∈ S, Apart q (a, n)) : Copy m heap a a n := fun _ lt =>
  h.keeps.byte own (fun q mem => (gap q mem).reads) lt

/-- The room that is left. -/
theorem Since.left (h : Since H [] S c m heap) (all : ∃ k, H.room m (k + (c + d))) :
    ∃ k, H.room heap (k + d) := by
  obtain ⟨k, all⟩ := all
  exact ⟨k, h.room _ (by rwa [Nat.add_assoc, Nat.add_comm d])⟩

end BtcLean.Impl.ISA.RV64.Chain

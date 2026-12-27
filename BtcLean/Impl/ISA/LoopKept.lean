import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.LoopGiven

/-!
  # Parts of btcd's loop state that nothing touched

  Checked claims:
  * Each part of the state depends only on its own cell and on the inputs.
  * The part stays valid if these bytes keep their values and if more bytes
    become inputs.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState SigVersion)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {ctx : Context}
  {pl : Place} {m heap : Memory} {depth array b : Word} {limit n : Nat} {items : List Item}
  {x : Item} {st : ExecState} {cost : Nat}

/-- The bytes of a range that does not wrap around. -/
theorem hits_span (fits : b.toNat + n ≤ 2 ^ 64) : Span (Hits (b, n)) b n :=
  ⟨fits, fun _ lt => hits_offset lt⟩

/-- A field of a range that kept its bytes. -/
theorem read_part (same : ∀ x, Hits (b, n) x → heap x = m x) (fits : b.toNat + n ≤ 2 ^ 64)
    {off k : Nat} (inner : off + k ≤ n) :
    readLE heap (b + word off) k = readLE m (b + word off) k :=
  read_kept same ((hits_span fits).field off k inner)

/-- The first field of such a range. -/
theorem read_first (same : ∀ x, Hits (b, n) x → heap x = m x) (fits : b.toNat + n ≤ 2 ^ 64)
    {k : Nat} (inner : k ≤ n) : readLE heap b k = readLE m b k := by
  simpa [word] using read_part same fits (off := 0) (by omega)

/-- An item keeps its bytes. -/
theorem item_kept (h : x.At p I m) (same : ∀ x, I x → J x ∧ heap x = m x) : x.At p J heap :=
  ⟨h.1.mono fun x s => ⟨s.1, (same x s.2).1⟩,
    fun i lt => ((same _ (h.1.2 i lt).2).2).trans (h.2.1 i lt), h.2.2⟩

/-- A stack whose depth word and rows kept their bytes. -/
theorem stacked_kept (h : Stacked p I m depth array limit items)
    (same : ∀ x, I x → J x ∧ heap x = m x) (count : readLE heap depth 8 = readLE m depth 8)
    (rows : ∀ x, Hits (array, 24 * limit) x → heap x = m x)
    (fits : array.toNat + 24 * limit ≤ 2 ^ 64) : Stacked p J heap depth array limit items :=
  ⟨count.trans h.1, h.2.1, h.2.2.1.kept fun off n inner => read_part rows fits (by
    have := h.2.1; omega), fun x mem => item_kept (h.2.2.2 x mem) same⟩

/-- The open conditionals in an array that kept its bytes. -/
theorem conds_kept {conds : Word} {room : Nat} {cs : List Bool} (h : Conds m conds cs)
    (same : ∀ x, Hits (conds, 8 * room) x → heap x = m x) (few : cs.length ≤ room)
    (fits : conds.toNat + 8 * room ≤ 2 ^ 64) : Conds heap conds cs := by
  induction cs with
  | nil => trivial
  | cons c outer ih =>
    simp only [List.length_cons] at few
    exact ⟨(read_part same fits (by omega)).trans h.1, ih h.2 (by omega)⟩

/-- What an opcode leaves alone: the inputs, which may become more, and the
words of the engine that only the loop changes. -/
def Calm (p : Permissions) (H : GoHeap) (a : StackArea) (I J : Word → Prop) (vm : Word)
    (m heap : Memory) : Prop :=
  (∀ x, I x → J x ∧ heap x = m x) ∧
    ∀ r ∈ stillWords vm, GoOwned p H a J r.1 r.2 heap ∧ ∀ x, Hits r x → heap x = m x

/-- The words of the engine that change only between two scripts: the list of
scripts with its index, the fields for the witness program, and the pointer to the
record of the script path. -/
def scriptWords (vm : Word) : List (Word × Nat) :=
  [(vm + 128, 32), (vm + 384, 32), (vm + 424, 8)]

/-- No opcode changes them. -/
theorem script_still {vm : Word} (still : ∀ r ∈ stillWords vm, ∀ x, Hits r x → heap x = m x) :
    ∀ r ∈ scriptWords vm, ∀ x, Hits r x → heap x = m x := by
  intro r mem x hit
  simp only [scriptWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact still (vm + 128, 40) (.head _) x (Nat.lt_of_lt_of_le hit (show 32 ≤ 40 by decide))
  · exact still (vm + 384, 32) (by simp [stillWords]) x hit
  · exact still (vm + 424, 8) (by simp [stillWords]) x hit

/-- The fixed fields of the engine and the current script. -/
theorem Engine.kept (h : Engine p I ctx pl m) (same : ∀ x, I x → J x ∧ heap x = m x)
    (still : ∀ r ∈ scriptWords pl.vm, ∀ x, Hits r x → heap x = m x) :
    Engine p J ctx pl heap := by
  have words : ∀ r ∈ fixedWords pl.vm, Span (fun x => heap x = m x) r.1 r.2 := fun r mem =>
    (h.fixed r mem).mono fun x s => (same x s).2
  have loop {off n : Nat} (mem : (pl.vm + word off, n) ∈ scriptWords pl.vm) (le : off + n ≤ 440) :
      Span (fun x => heap x = m x) (pl.vm + word off) n :=
    (hits_span (h.read.field off n le).1).mono (still _ mem)
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at words
  obtain ⟨one, two, three, four, -⟩ := words
  have six := loop (off := 128) (n := 32) (by simp [scriptWords, word]) (by decide)
  have seven := loop (off := 424) (n := 8) (by simp [scriptWords, word]) (by decide)
  have keep {b : Word} {n : Nat} (span : Span (fun x => heap x = m x) b n) :
      readLE heap b n = readLE m b n := read_kept (fun _ eq => eq) span
  have seen {b : Word} {n : Nat} (span : Span (Seen p I) b n) : Span (Seen p J) b n :=
    span.mono fun x s => ⟨s.1, (same x s.2).1⟩
  have at_ {n : Nat} (off add k : Nat) (whole : Span (fun x => heap x = m x) (pl.vm + word off) n)
      (fits : add + k ≤ n) :
      readLE heap (pl.vm + word (off + add)) k = readLE m (pl.vm + word (off + add)) k := by
    have := keep (whole.field add k fits)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  obtain ⟨rec, r1, r2, r3⟩ := h.record
  have row {b : Word} (span : Span (Seen p I) b 24) (off k : Nat) (fits : off + k ≤ 24) :
      readLE heap (b + word off) k = readLE m (b + word off) k :=
    keep ((span.field off k fits).mono fun x s => (same x s.2).2)
  exact {
    lined := h.lined
    read := h.read
    write := h.write
    fixed := fun r mem => (h.fixed r mem).mono fun x s => (same x s).1
    flags := (keep (by simpa using one.field 0 4 (by decide))).trans h.flags
    main := ⟨(keep two).trans h.main.1, (at_ 304 0 8 three (by decide)).trans h.main.2⟩
    wide := h.wide
    alt := ⟨(at_ 304 16 8 three (by decide)).trans h.alt.1,
      (at_ 336 0 8 four (by decide)).trans h.alt.2⟩
    lax := ⟨(at_ 304 8 1 three (by decide)).trans h.lax.1,
      (at_ 336 8 1 four (by decide)).trans h.lax.2⟩
    scripts := ⟨(at_ 128 0 8 six (by decide)).trans h.scripts.1,
      (at_ 128 8 8 six (by decide)).trans h.scripts.2⟩
    index := ⟨(at_ 128 24 8 six (by decide)).trans h.index.1, h.index.2⟩
    record := ⟨seen rec, (row rec 0 8 (by decide)).trans r1, (row rec 8 8 (by decide)).trans r2,
      (row rec 16 8 (by decide)).trans r3⟩
    size := h.size
    code := ⟨seen h.code.1, fun i lt => (same _ (h.code.1.2 i lt).2).2.trans (h.code.2 i lt)⟩
    tap := (keep seven).trans h.tap }

/-- The record of the script path. -/
theorem tap_kept {tap : Word} (h : TapHolds p I tap st m ctx.sigVersion)
    (same : ∀ x, I x → J x ∧ heap x = m x)
    (words : ∀ r ∈ tapWords tap ctx.sigVersion, readLE heap r.1 r.2 = readLE m r.1 r.2) :
    TapHolds p J tap st heap ctx.sigVersion := by
  cases mode : ctx.sigVersion with
  | tapscript =>
    rw [mode] at h words
    simp only [tapWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at words
    obtain ⟨line, sep, left, range, seen, flag⟩ := h
    exact ⟨line, words.1.trans sep, words.2.trans left, range,
      seen.mono fun x s => ⟨s.1, (same x s.2).1⟩,
      (read_kept (fun x mem => (same x mem).2) (seen.mono fun _ s => s.2)).trans flag⟩
  | _ => trivial

/-- An object stays writable when new bytes become inputs. -/
theorem owned_joined {o : Word} (h : GoOwned p H a I o n m) (grown : H.Grown cost m heap)
    (fresh : ∀ x, J x → ¬H.live m x) : GoOwned p H a (fun x => I x ∨ J x) o n heap :=
  { h.after grown with
    apart := fun x mem => mem.elim (h.apart x) fun new => by
      by_contra! inside
      have live := (h.safe.2 _ inside).live
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at live
      exact fresh x new live }

end BtcLean.Impl.ISA.Loop

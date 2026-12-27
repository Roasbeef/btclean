import BtcLean.Impl.ISA.LoopKept

/-!
  # The scripts in the list of btcd's engine

  The engine has a list of scripts and the index of the current one. A P2SH
  spend and a witness program add a script to the list.

  Checked claims:
  * A script of the list keeps its bytes when more bytes become inputs.
  * With another script the engine has the same fixed fields.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context)

/-- The entry with the number `i` in the list of scripts. -/
structure ScriptAt (p : Permissions) (I : Word → Prop) (m : Memory) (table : Word) (i : Nat)
    (text : Word) (cap : Nat) (script : List UInt8) : Prop where
  /-- The list is aligned. -/
  lined : table.toNat % 8 = 0
  /-- The slice record. -/
  record : Span (Seen p I) (table + word (24 * i)) 24 ∧
    SliceAt m (table + word (24 * i)) text (word script.length) (word cap)
  /-- The script fits its slice, and its positions are 32-bit numbers. -/
  size : script.length ≤ cap ∧ cap < 2 ^ 63 ∧ script.length < 2 ^ 31
  /-- The bytes. -/
  code : Span (Seen p I) text script.length ∧
    ∀ i (h : i < script.length), m (text + word i) = script[i].toBitVec

variable {p : Permissions} {I J : Word → Prop} {ctx new : Context} {pl pl' : Place}
  {m heap : Memory} {table text : Word} {i cap : Nat} {script : List UInt8}

/-- The entry survives with the inputs. -/
theorem ScriptAt.kept (h : ScriptAt p I m table i text cap script)
    (same : ∀ x, I x → J x ∧ heap x = m x) : ScriptAt p J heap table i text cap script := by
  have seen {b : Word} {n : Nat} (span : Span (Seen p I) b n) : Span (Seen p J) b n :=
    span.mono fun x s => ⟨s.1, (same x s.2).1⟩
  obtain ⟨rec, r1, r2, r3⟩ := h.record
  have row (off k : Nat) (fits : off + k ≤ 24) :
      readLE heap (table + word (24 * i) + word off) k =
        readLE m (table + word (24 * i) + word off) k :=
    read_kept (fun _ eq => eq) ((rec.field off k fits).mono fun x s => (same x s.2).2)
  exact ⟨h.lined, ⟨seen rec, (row 0 8 (by decide)).trans r1, (row 8 8 (by decide)).trans r2,
    (row 16 8 (by decide)).trans r3⟩, h.size,
    seen h.code.1, fun i lt => (same _ (h.code.1.2 i lt).2).2.trans (h.code.2 i lt)⟩

/-- The engine with another script. -/
theorem Engine.next (h : Engine p I ctx pl m) (same : ∀ x, I x → J x ∧ heap x = m x)
    (place : pl'.vm = pl.vm ∧ pl'.main = pl.main ∧ pl'.alt = pl.alt ∧
      pl'.rows = pl.rows)
    (flags : new.flags = ctx.flags)
    (scripts : readLE heap (pl.vm + 128) 8 = pl'.table ∧
      readLE heap (pl.vm + 136) 8 = word pl'.count)
    (index : readLE heap (pl.vm + 152) 8 = word pl'.index ∧ pl'.index < pl'.count)
    (script : ScriptAt p J heap pl'.table pl'.index pl'.text pl'.cap new.script)
    (tap : readLE heap (pl.vm + 424) 8 = pl'.tap) : Engine p J new pl' heap := by
  obtain ⟨vm, main, alt, table, count, index', text, cap, tap', rows⟩ := pl'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := place
  have words : ∀ r ∈ fixedWords pl.vm, Span (fun x => heap x = m x) r.1 r.2 := fun r mem =>
    (h.fixed r mem).mono fun x s => (same x s).2
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at words
  obtain ⟨one, two, three, four, _⟩ := words
  have keep {b : Word} {n : Nat} (span : Span (fun x => heap x = m x) b n) :
      readLE heap b n = readLE m b n := read_kept (fun _ eq => eq) span
  have at_ {n : Nat} (off add k : Nat) (whole : Span (fun x => heap x = m x) (pl.vm + word off) n)
      (fits : add + k ≤ n) :
      readLE heap (pl.vm + word (off + add)) k = readLE m (pl.vm + word (off + add)) k := by
    have := keep (whole.field add k fits)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  exact {
    lined := h.lined
    read := h.read
    write := h.write
    fixed := fun r mem => (h.fixed r mem).mono fun x s => (same x s).1
    flags := by
      rw [flags]
      exact (keep (by simpa using one.field 0 4 (by decide))).trans h.flags
    main := ⟨(keep two).trans h.main.1, (at_ 304 0 8 three (by decide)).trans h.main.2⟩
    wide := h.wide
    alt := ⟨(at_ 304 16 8 three (by decide)).trans h.alt.1,
      (at_ 336 0 8 four (by decide)).trans h.alt.2⟩
    lax := ⟨(at_ 304 8 1 three (by decide)).trans h.lax.1,
      (at_ 336 8 1 four (by decide)).trans h.lax.2⟩
    scripts := scripts
    index := index
    record := script.record
    size := script.size
    code := script.code
    tap := tap }

end BtcLean.Impl.ISA.Loop

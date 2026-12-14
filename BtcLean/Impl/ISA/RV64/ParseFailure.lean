import BtcLean.Impl.ISA.RV64.NextFailureAccess
import BtcLean.Impl.ISA.RV64.ParseComplete

/-!
  # Finding the first failed token in the linked RV64 parser

  A script can fail after an arbitrary valid prefix. Each preceding
  checked call advances by the exact number of bytes consumed by
  Token.read. No allocation is required before the failed call.

  Checked claims:
  * Every malformed suffix leads to a live cursor at a failed read.
  * The runtime layout at entry remains available at that cursor.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {sp ra g data : Word} {bytes : List UInt8}
  {protect : Word → Prop} {s t : State} {cap : Nat}

/-- A malformed suffix reaches the first failing live cursor without
a runtime call. The parser frame and original capacity remain valid. -/
theorem reach_failure (access : Readable p sp g data bytes) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) (pos : Nat) (s : State)
    (ready : AtNext sp ra g data bytes pos s) (capacity : readLE s.mem (sp + 128) 8 = word cap)
    (invalid : ¬Spend.Parses (bytes.drop pos)) :
    CheckedArrives p s (fun t => Preserved sp s.mem t.mem ∧
      readLE t.mem (sp + 128) 8 = word cap ∧
      ∃ (i : Nat) (_hi : i < bytes.length), AtNext sp ra g data bytes i t ∧
        Script.Token.read bytes[i] (bytes.drop (i + 1)) = none) := by
  have lt : pos < bytes.length := by
    by_contra! done
    rw [List.drop_eq_nil_of_le done] at invalid
    exact invalid Spend.parses_nil
  cases h : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) with
  | none => exact ⟨s, .refl, ⟨rfl, fun _ _ _ _ => rfl⟩, capacity, pos, lt, ready, h⟩
  | some pair =>
    obtain ⟨token, rest⟩ := pair
    have bad : ¬Spend.Parses rest := by
      intro valid
      rw [List.drop_eq_getElem_cons lt, Spend.parses_cons] at invalid
      exact invalid ⟨token, rest, h, valid⟩
    obtain ⟨t, run, progress, suffix, next, room, kept⟩ :=
      consume_read access ready capacity lt bound fits limit h
    obtain ⟨u, path, after, failure⟩ :=
      reach_failure access bound fits limit (bytes.length - rest.length) t next room
        (by rw [← suffix]; exact bad)
    exact ⟨u, run.trans path, kept.trans after, failure⟩
termination_by bytes.length - pos
decreasing_by omega

/-- The error-building code, names and protected parser fields are
available throughout the checked prefix and both runtime calls. -/
structure ErrorSupport (p : Permissions) (protect : Word → Prop) (m : Memory)
    (sp : Word) : Prop where
  /-- The original caller supplies the tokenizer's error layout. -/
  layout : Next.ErrorLayout protect p.readable m sp (sp + 112)
  /-- Any malformed opcode can access its name, frame and trampolines. -/
  access : ∀ op, Next.ErrorAccess p sp op
  /-- The string helper's code is protected from ordinary writes. -/
  concat : Span p.executable btcdRV64ConcatString4Base btcdRV64ConcatString4.size
  /-- The boxing helper's code is protected from ordinary writes. -/
  box : Span p.executable btcdRV64ConvTBase btcdRV64ConvT.size
  /-- Both runtime responses preserve the parser code. -/
  parser : (Next.writes sp (sp + 112)).Image protect m
    btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses
  /-- Both runtime responses preserve the parser's link slot. -/
  link : Span protect sp 8

private theorem namesAfter (h : ErrorSupport p protect s.mem sp)
    (access : Readable p sp g data bytes) (kept : Preserved sp s.mem t.mem) :
    Names t.mem btcdRV64OpcodesBase rvData := by
  let region : Footprint := ⟨sp, 248, Next.frame sp, sp + 112⟩
  have keep : region.Preserves protect s.mem t.mem :=
    fun _ _ _ away => kept.2 _ _ away.1 away.2.1
  exact keep.names h.layout.names h.layout.table
    ⟨access.tables.2.2.1, access.spill.2.2.1, (access.tables.field 112 88 (by decide)).2.2.1⟩

/-- The original code mappings, name fields and live ranges
supply the nested error layout after any checked parser prefix that
preserves disjoint reads. -/
theorem ErrorSupport.after (h : ErrorSupport p protect s.mem sp)
    (access : Readable p sp g data bytes) (path : CheckedTrace p s t)
    (kept : Preserved sp s.mem t.mem) :
    Next.ErrorLayout protect p.readable t.mem sp (sp + 112) := by
  have a := h.layout
  have ex := h.access 0
  exact ⟨⟨CheckedTrace.mapped path a.code.1 access.layout.next.2, a.code.2⟩,
    ⟨CheckedTrace.mapped path a.toString.1 ex.toString.2, a.toString.2⟩,
    ⟨CheckedTrace.mapped path a.toBox.1 ex.toBox.2, a.toBox.2⟩,
    ⟨CheckedTrace.mapped path a.concat.1 h.concat, a.concat.2⟩,
    ⟨CheckedTrace.mapped path a.box.1 h.box, a.box.2⟩,
    namesAfter h access kept, a.table, a.records, a.data, a.separate, a.receiver, a.link,
    a.saved, a.localArea, a.access, a.barrier, a.flag⟩

end BtcLean.Impl.ISA.RV64.Parse

import BtcLean.Impl.ISA.X86.NextFailureAccess
import BtcLean.Impl.ISA.X86.ParseComplete

/-!
  # Finding the first failed token in the linked x86-64 parser

  A script can fail after an arbitrary valid prefix. Each preceding
  checked call advances by the exact number of bytes consumed by
  Token.read. No allocation is required before the failed call.

  Checked claims:
  * Every malformed suffix leads to a live cursor at a failed read.
  * The runtime layout at entry remains available at that cursor.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {sp ra bp g fs data : Word} {bytes : List UInt8}
  {protect : Word → Prop} {s t : State} {cap : Nat}

/-- A malformed suffix reaches the first failing live cursor without
a runtime call. The parser frame and original capacity remain valid. -/
theorem reach_failure (access : CompleteAccess p sp g data bytes)
    (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) (pos : Nat) (s : State)
    (ready : AtNext sp ra bp g fs data bytes pos s)
    (capacity : readLE s.mem (sp + 128) 8 = word cap)
    (invalid : ¬Spend.Parses (bytes.drop pos)) :
    CheckedArrives p s (fun t => CompleteFrame sp s.mem t.mem ∧
      readLE t.mem (sp + 128) 8 = word cap ∧
      ∃ (i : Nat) (_hi : i < bytes.length), AtNext sp ra bp g fs data bytes i t ∧
        Script.Token.read bytes[i] (bytes.drop (i + 1)) = none) := by
  have lt : pos < bytes.length := by
    by_contra! done
    rw [List.drop_eq_nil_of_le done] at invalid
    exact invalid Spend.parses_nil
  cases h : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) with
  | none =>
    refine ⟨?_, s, .refl, ⟨rfl, fun _ _ _ _ _ => rfl⟩, capacity, pos, lt, ready, h⟩
    rw [ready.1]
    decide
  | some pair =>
    obtain ⟨token, rest⟩ := pair
    have bad : ¬Spend.Parses rest := by
      intro valid
      rw [List.drop_eq_getElem_cons lt, Spend.parses_cons] at invalid
      exact invalid ⟨token, rest, h, valid⟩
    obtain ⟨user, t, run, progress, suffix, next, room, kept⟩ :=
      consume_read access ready capacity lt bound fits limit h
    obtain ⟨_, u, path, after, failure⟩ :=
      reach_failure access bound fits limit (bytes.length - rest.length) t next room
        (by rw [← suffix]; exact bad)
    exact ⟨user, u, run.trans path, kept.trans after, failure⟩
termination_by bytes.length - pos
decreasing_by omega

/-- The error-building code, names and protected parser fields are
available throughout the checked prefix and both runtime calls. -/
structure ErrorSupport (p : Permissions) (protect : Word → Prop) (m : Memory)
    (sp : Word) : Prop where
  /-- The original caller supplies the tokenizer's error layout. -/
  layout : Next.ErrorLayout protect (Next.ErrorReadable p) m sp (sp + 112)
  /-- Any malformed opcode can access its name and both stack frames. -/
  access : ∀ op, Next.ErrorAccess p sp op
  /-- The string helper's code is protected from ordinary writes. -/
  concat : UserSpan p.executable btcdAMD64ConcatString4Base btcdAMD64ConcatString4.size
  /-- The boxing helper's code is protected from ordinary writes. -/
  box : UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size
  /-- Both runtime responses preserve the parser code. -/
  parser : (Next.writes sp (sp + 112)).Image protect m
    btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses
  /-- Both runtime responses preserve the parser's saved frame pointer and link. -/
  caller : Span protect (sp + 224) 16

private theorem namesAfter (h : ErrorSupport p protect s.mem sp)
    (access : CompleteAccess p sp g data bytes) (kept : CompleteFrame sp s.mem t.mem) :
    Names t.mem btcdAMD64OpcodesBase amdData := by
  intro op
  have bound := op.toNat_lt
  have offset : btcdAMD64OpcodesBase + BitVec.ofNat 64 (op.toNat * 32) =
      record btcdAMD64OpcodesBase op := by
    have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [BitVec.ofNat_mul, record, eq]
    rfl
  have same (off : Nat) (fits : off + 8 ≤ 32) :
      readLE t.mem (record btcdAMD64OpcodesBase op + word off) 8 =
        readLE s.mem (record btcdAMD64OpcodesBase op + word off) 8 := by
    rw [← offset]
    exact kept.2 _ _
      ((access.tables.2.2.1.field (op.toNat * 32) 32 (by omega)).field off 8 fits)
      ((access.spill.2.2.1.field (op.toNat * 32) 32 (by omega)).field off 8 fits)
      ((access.recordTables.2.2.1.field (op.toNat * 32) 32 (by omega)).field off 8 fits)
  dsimp only
  erw [same 8 (by decide), same 16 (by decide)]
  exact h.layout.names op

/-- The original code mappings, name fields and live ranges
supply the nested error layout after any checked parser prefix that
preserves disjoint reads. -/
theorem ErrorSupport.after (h : ErrorSupport p protect s.mem sp)
    (access : CompleteAccess p sp g data bytes) (path : CheckedTrace p s t)
    (kept : CompleteFrame sp s.mem t.mem) :
    Next.ErrorLayout protect (Next.ErrorReadable p) t.mem sp (sp + 112) := by
  have a := h.layout
  exact ⟨⟨Eval.preserve path a.code.1 access.layout.next, a.code.2⟩,
    ⟨Eval.preserve path a.concat.1 h.concat, a.concat.2⟩,
    ⟨Eval.preserve path a.box.1 h.box, a.box.2⟩,
    namesAfter h access kept, a.table, a.records, a.data, a.separate, a.receiver, a.caller,
    a.ret, a.link, a.nested, a.saved, a.localArea, a.access, a.barrier, a.flag⟩

end BtcLean.Impl.ISA.X86.Parse

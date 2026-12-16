import SailError
import BtcLean.Impl.ISA.RV64.ParseRejected

/-!
  # A malformed RV64 version-zero parser return in Sail

  The failure path calls Next after consuming an arbitrary complete
  prefix. Two Go helper contracts supply a message and a boxed error.
  Their text remains mapped, and the caller instructions execute in
  Sail through the final parser return.

  Checked claims:
  * The checked parser reaches a failed independent token read.
  * Both runtime entries have the linked bytes at the actual calls.
  * All native segments retire in Sail with the same state and return
    the non-nil error interface and concatenated description.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word} {bytes : List UInt8}
  {protect : Word → Prop} {respond : State → Option State}

/-- The parser's executable mappings include both runtime entries.
Their bodies remain external to the checked native execution. -/
def ParserErrorImages (addr : Word) (code : Array (BitVec 8)) : Prop :=
  (addr = btcdRV64CheckScriptParsesBase ∧ code = btcdRV64CheckScriptParses) ∨
    (addr = btcdRV64ConcatString4Base ∧ code = btcdRV64ConcatString4) ∨
    (addr = btcdRV64ConvTBase ∧ code = btcdRV64ConvT) ∨ ErrorImages addr code

private theorem fetches : everyHalfword btcdRV64CheckScriptParses 0
    (btcdRV64CheckScriptParses.size / 2) = true ∧
    everyHalfword btcdRV64ConcatString4 0 (btcdRV64ConcatString4.size / 2) = true ∧
    everyHalfword btcdRV64ConvT 0 (btcdRV64ConvT.size / 2) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem parser_gap : Gapped ParserErrorImages := by
  rintro a left b right (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ha)
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hb)
  all_goals first
    | exact error_gap _ _ _ _ ha hb
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr (by decide +kernel)
    | rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr (by decide +kernel)
    | rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr (by decide +kernel)

private theorem narrowerParser (h : Parse.Readable p sp (r 27) (r 11) bytes) :
    Parse.Readable (withinImages p ParserErrorImages) sp (r 27) (r 11) bytes :=
  ⟨⟨member_access (.inl ⟨rfl, rfl⟩) h.layout.parser, h.layout.separate, h.layout.read,
      h.layout.write, h.layout.aligned,
      member_access (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) h.layout.next,
      h.layout.away, h.layout.spill, h.layout.reload⟩,
    h.guard, h.guardFrame, h.guardSpill, h.tables, h.spill, h.separate, h.barrier,
    h.flag, h.flagSpill, h.lookup⟩

private theorem narrowerSupport (h : Parse.ErrorSupport p protect m sp) :
    Parse.ErrorSupport (withinImages p ParserErrorImages) protect m sp :=
  ⟨h.layout, fun op => narrowerError (fun _ _ mem => .inr (.inr (.inr mem))) (h.access op),
    (member_access (images := ParserErrorImages) (.inr (.inl ⟨rfl, rfl⟩))
      (p := p) ⟨by decide, h.concat⟩).2,
    (member_access (images := ParserErrorImages) (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      (p := p) ⟨by decide, h.box⟩).2, h.parser, h.link⟩

/-- For a malformed script the version-zero parser returns a non-nil
error with its exact message after two Go responses. On ordinary user
RAM every other instruction through the final return retires in Sail. -/
theorem paired_parser_malformed (ramOK : UserRAM p)
    (access : Parse.Readable p sp (r 27) (r 11) bytes)
    (support : Parse.ErrorSupport p protect m sp)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (even : r 1 &&& ~~~1 = r 1) (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 13).toNat)
    (limit : (r 13).toNat < 2 ^ 63) (invalid : ¬Spend.Parses bytes)
    (runtime : Next.ErrorRuntime respond protect p.readable
      ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (Next.frame sp) (r 27)) :
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      Relation.ReflTransGen (PairedIn p ParserErrorImages)
        ⟨btcdRV64CheckScriptParsesBase, r, m⟩ active ∧
      Parse.AtNext sp (r 1) (r 27) (r 11) bytes i active ∧
      Parse.Preserved sp m active.mem ∧ FailedAt active.mem (r 11) bytes[i] i bytes.length why ∧
      Relation.ReflTransGen (PairedIn p ParserErrorImages) active s ∧
      Next.ConcatArgs s.mem (Next.frame sp) (r 27) bytes[i] why s.regs ∧
      PairedError p ParserErrorImages protect respond why s u ∧
      PairedReturnIn p ParserErrorImages u (fun t =>
        t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 10 ≠ 0 ∧
        (Next.writes sp (sp + 112)).Preserves protect active.mem t.mem ∧
        PackedError protect p.readable t.mem (t.regs 11)
          (message s.mem (Next.strings s.regs))) := by
  obtain ⟨loaded, stable⟩ := error_loaded access.layout.next (support.access 0) support.layout
  have code : Loaded p ParserErrorImages m := by
    rintro a image (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | mem)
    · exact ⟨access.layout.parser, support.parser.1, _, fetches.1⟩
    · exact ⟨⟨by decide, support.concat⟩, support.layout.concat.1, _, fetches.2.1⟩
    · exact ⟨⟨by decide, support.box⟩, support.layout.box.1, _, fetches.2.2⟩
    · exact loaded _ _ mem
  have safe : Protected protect ParserErrorImages := by
    rintro a image (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | mem)
    · exact support.parser.2.1
    · exact support.layout.concat.2.1
    · exact support.layout.box.2.1
    · exact stable _ _ mem
  obtain ⟨i, hi, why, active, s, u, failed, start, ready, preserved, reason, path, actual,
      calls, ret⟩ :=
    Parse.returns_malformed_at (narrowerParser access) (narrowerSupport support) stack version
      size even room disabled contents live bound fits limit invalid (preserving_runtime runtime)
  have call : s.pc = btcdRV64ConcatString4Base := by
    obtain ⟨_, _, dest, _⟩ := calls
    exact dest
  have aligned : active.pc.toNat % 2 = 0 := by
    rw [ready.1]
    decide
  have prefixRun := paired_segment ramOK parser_gap code start aligned
  have current := code.after start
  have run := paired_segment ramOK parser_gap current path (by rw [call]; decide)
  obtain ⟨paired, mapped⟩ := paired_error ramOK parser_gap (current.after path) safe calls
  exact ⟨i, hi, why, active, s, u, failed, prefixRun, ready, preserved, reason, run, actual,
    paired, paired_end ramOK parser_gap mapped ret⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_parser_malformed

end BtcLean.Impl.ISA.RV64.SailCheck

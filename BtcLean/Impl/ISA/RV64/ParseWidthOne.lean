import BtcLean.Impl.ISA.RV64.ParseIteration

/-!
  # Finite RV64 parsing of sequences of width-one opcodes

  For each in-range cursor, Next publishes the matching token and
  strictly reduces the number of remaining bytes. At the end, Next
  returns false and the parser returns a nil error. This establishes
  syntactic acceptance only. An opcode can still fail during execution.

  Checked claims:
  * The independent reader consumes a single byte at each index.
  * OP_0 and OP_1 through OP_16 satisfy the width hypothesis.
  * The loop terminates with a nil interface, preserving reads outside
    the tokenizer and the nested link spill.
  * From parser entry the original caller link survives, and the only
    stores are in the frame, argument spill area and nested link slot.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8}

/-- A script consisting entirely of width-one opcodes contains no
additional length or payload bytes for the parser to skip. -/
def WidthOne (bytes : List UInt8) : Prop :=
  ∀ i (hi : i < bytes.length), OpcodeTable.width bytes[i] = 1

/-- From any represented cursor the parser loop on width-one opcodes
terminates at a nil interface, retaining all disjoint reads. -/
theorem loop (access : Readable p sp g data bytes) (bound : bytes.length < 2 ^ 31)
    (simple : WidthOne bytes) (even : ra &&& ~~~1 = ra)
    (pos : Nat) (s : State) (ready : AtNext sp ra g data bytes pos s) :
    Returns p s (fun t => Success sp ra g t ∧ Stable sp s.mem t.mem) := by
  by_cases lt : pos < bytes.length
  · obtain ⟨t, run, next, kept⟩ := consume access ready lt bound (simple pos lt)
    obtain ⟨before, out, path, ret, last, ok, final⟩ :=
      loop access bound simple even (pos + 1) t next
    exact ⟨before, out, run.trans path, ret, last, ok, kept.trans final⟩
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨dest, link, stack, thread, tok, parser, next, room, saved, _, _, view,
    itab, payload⟩ := ready
  dsimp only at dest link stack thread tok parser next room saved view itab payload
  subst pc
  have done := stopped_at_end view bound (Nat.le_of_not_lt lt)
  obtain ⟨before, out, path, ret, last, ok, mem⟩ :=
    exhausted access.layout parser next stack tok link (by rw [thread]; exact access.guard)
      (by rwa [thread]) done itab payload saved even
  rw [thread] at ok
  refine ⟨before, out, path, ret, last, ok, ?_⟩
  rw [mem]
  exact fun _ _ slot _ => read_after_spill _ _ _ _ _ slot
termination_by bytes.length - pos
decreasing_by omega

/-- The parser preserves the caller's saved link and every read outside
its reserved slots and the nested link spill. -/
def Preserved (sp : Word) (m out : Memory) : Prop :=
  readLE out (sp + 224) 8 = readLE m (sp + 224) 8 ∧
  ∀ a n, DisjointRead sp 248 a n → Apart (Next.frame sp) a n → readLE out a n = readLE m a n

private theorem finalFrame {out : Memory}
    (kept : Stable sp (initialized m sp r) out) :
    Preserved sp m out := by
  constructor
  · exact (kept _ _ ((below sp).field 224 8 (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans (links m sp r).2
  intro a n frame spill
  exact (kept _ _ spill (frame.storeField 112 88 (by decide))).trans
    (initialized_framed m sp r _ _ frame)

/-- With sufficient stack and the barrier disabled, the version-zero
parser accepts every represented sequence of width-one opcodes shorter
than 2³¹ bytes, returns to the original link and preserves the caller. -/
theorem returns_widthOne (access : Readable p sp (r 27) (r 11) bytes)
    (parser : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (even : r 1 &&& ~~~1 = r 1) (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (simple : WidthOne bytes) :
    Returns p ⟨btcdRV64CheckScriptParsesBase, r, m⟩
      (fun t => Success sp (r 1) (r 27) t ∧ Preserved sp m t.mem) := by
  have layout := access.layout
  have space : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat := by
    have limit := layout.write.1
    rw [BitVec.toNat_add]
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  obtain ⟨⟨pc, rs, out⟩, path, dest, link, top, g, tok, mem⟩ :=
    firstNext parser layout.parser layout.separate layout.write layout.aligned layout.read
      stack version access.guard space
  dsimp only at dest link top g tok mem
  subst pc out
  have fresh := receiver m sp r
  have payload := fresh.2.2.2.2.2.2
  have frame := initialized_framed m sp r
  have cap : r 13 = word (r 13).toNat := by simp [word]
  have input := (show Scan.Fresh (initialized m sp r) (sp + 112) (r 11)
      (word bytes.length) (word (r 13).toNat) from by
    rw [← size, ← cap]
    exact fresh).input frame access.tables access.flag disabled contents live
  have first : AtNext sp (r 1) (r 27) (r 11) bytes 0
      ⟨btcdRV64NextBase, rs, initialized m sp r⟩ := by
    refine ⟨rfl, link, top, g, tok, CheckedTrace.mapped path parser layout.parser.2,
      CheckedTrace.mapped path next layout.next.2, ?_, ?_, input.disabled,
      input.live, input.view, ?_, ?_⟩
    · dsimp only
      rw [frame _ _ access.guardFrame]
      exact room
    · simpa using (links m sp r).1
    · simpa [BitVec.add_assoc] using input.clear
    · simpa [BitVec.add_assoc] using payload
  obtain ⟨before, t, run, ret, last, ok, kept⟩ := loop access bound simple even 0 _ first
  exact ⟨before, t, path.trans run, ret, last, ok, finalFrame kept⟩

/-- At each index the independent reader consumes one byte and
returns an empty payload. -/
theorem WidthOne.read (simple : WidthOne bytes) (i : Nat) (hi : i < bytes.length)
    (tail : List UInt8) :
    Script.Token.read bytes[i] tail = some (⟨bytes[i], []⟩, tail) :=
  OpcodeTable.read_of_width_one _ _ (simple i hi)

/-- OP_0 and the positive constants OP_1 through OP_16 each give
a one-byte script covered by the loop proof. -/
theorem WidthOne.constant {op : UInt8} (kind : op = 0 ∨ 81 ≤ op.toNat ∧ op.toNat ≤ 96) :
    WidthOne [op] := by
  intro i hi
  have bound : i < 1 := hi
  have eq : i = 0 := by omega
  subst i
  change OpcodeTable.width op = 1
  rcases kind with rfl | ⟨lo, _⟩
  · decide +kernel
  have large : ¬op.toNat ≤ 75 := by omega
  have a : op ≠ 0x4c := by rintro rfl; exact absurd lo (by decide)
  have b : op ≠ 0x4d := by rintro rfl; exact absurd lo (by decide)
  have c : op ≠ 0x4e := by rintro rfl; exact absurd lo (by decide)
  simp [OpcodeTable.width, Script.Token.directPushLength, Script.Token.lengthFieldSize,
    large, a, b, c]

end BtcLean.Impl.ISA.RV64.Parse

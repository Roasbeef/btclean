import BtcLean.Impl.ISA.X86.ParseIteration
import BtcLean.Impl.ISA.RV64.ParseWidthOne

/-!
  # Finite x86-64 parsing of sequences of width-one opcodes

  Each successful Next call reduces the number of remaining bytes
  by one. At exhaustion the last call returns false and the parser
  returns a nil error. An opcode can still fail during execution.

  Checked claims:
  * With the barrier disabled and enough stack, every represented
    script of width-one opcodes shorter than 2³¹ bytes parses.
  * The original link, saved BP and disjoint reads survive.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (WidthOne)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g fs data : Word} {bytes : List UInt8}

/-- From any represented cursor the parser loop on width-one opcodes
terminates at a nil interface, retaining all disjoint reads. -/
theorem loop (access : Readable p sp g data bytes) (bound : bytes.length < 2 ^ 31)
    (simple : WidthOne bytes) (canonical : ra.toNat < 2 ^ 47)
    (pos : Nat) (s : State) (ready : AtNext sp ra bp g fs data bytes pos s) :
    Returns p s (fun t => Success sp ra bp g fs t ∧ Stable sp s.mem t.mem) := by
  by_cases lt : pos < bytes.length
  · obtain ⟨_, t, run, next, kept⟩ := consume access ready lt bound (simple pos lt)
    obtain ⟨before, out, path, ret, last, ok, final⟩ :=
      loop access bound simple canonical (pos + 1) t next
    exact ⟨before, out, run.trans path, ret, last, ok, kept.trans final⟩
  obtain ⟨pc, rs, flags, heap, tls⟩ := s
  obtain ⟨dest, link, stack, base, thread, seg, lo, hi, tok, parser, next, room, caller, saved,
    _, _, view, itab, payload⟩ := ready
  dsimp only at dest link stack base thread seg lo hi tok parser next room caller saved
  dsimp only at view itab payload
  subst pc tls
  have done := stopped_at_end view bound (Nat.le_of_not_lt lt)
  obtain ⟨before, out, path, ret, last, ok, mem⟩ :=
    exhausted (f := flags) (fs := fs) access.layout parser next stack tok base lo hi link
      (by rw [thread]; exact access.guard) (by rwa [thread]) done itab payload caller saved
      canonical
  rw [thread] at ok
  refine ⟨before, out, path, ret, last, ok, ?_⟩
  rw [mem]
  exact fun _ _ slot _ => read_after_spill _ _ _ _ _ slot
termination_by bytes.length - pos
decreasing_by omega

/-- The parser preserves the caller's link and every read outside
its reserved slots and the nested BP spill. -/
def Preserved (sp : Word) (m out : Memory) : Prop :=
  readLE out (sp + 232) 8 = readLE m (sp + 232) 8 ∧
  ∀ a n, DisjointRead sp 256 a n → Apart (sp - 8) a n → readLE out a n = readLE m a n

private theorem finalFrame {out : Memory}
    (kept : Stable sp (initialized m sp r) out) :
    Preserved sp m out := by
  constructor
  · exact (kept _ _ ((below sp).field 232 8 (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans (links m sp r).2.2
  intro a n frame spill
  exact (kept _ _ spill (frame.storeField 112 88 (by decide))).trans
    (initialized_framed m sp r _ _ frame)

/-- With sufficient stack and the barrier disabled, the version-zero
parser accepts every represented sequence of width-one opcodes shorter
than 2³¹ bytes, returns to the original link and preserves the caller. -/
theorem returns_widthOne (access : Readable p sp (r 14) (r 3) bytes)
    (parser : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : r 4 = sp + 232) (version : r 0 = 0) (size : r 1 = word bytes.length)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (sp + 232) 8).toNat < 2 ^ 47)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 3 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (simple : WidthOne bytes) :
    Returns p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩
      (fun t => Success sp (readLE m (sp + 232) 8) (r 5) (r 14) fs t ∧ Preserved sp m t.mem) := by
  have layout := access.layout
  have space : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
    have limit := layout.write.1
    rw [BitVec.toNat_add]
    change _ < (sp.toNat + 136) % 2 ^ 64
    omega
  obtain ⟨_, ⟨pc, rs, flags, out, tls⟩, path, dest, top, base, g, seg, low, high, tok, mem⟩ :=
    firstNext (f := f) (fs := fs) parser layout.parser layout.separate layout.write layout.read
      lo hi stack version access.guard space
  dsimp only at dest top base g seg low high tok mem
  subst pc tls out
  have fresh := receiver m sp r
  have payload := fresh.2.2.2.2.2.2
  have frame := initialized_framed m sp r
  have cap : r 7 = word (r 7).toNat := by simp [word]
  have input := (show Scan.Fresh (initialized m sp r) (sp + 112) (r 3)
      (word bytes.length) (word (r 7).toNat) from by
    rw [← size, ← cap]
    exact fresh).input frame access.tables access.flag disabled contents live
  obtain ⟨link, caller, saved⟩ := links m sp r
  have first : AtNext sp (readLE m (sp + 232) 8) (r 5) (r 14) fs (r 3) bytes 0
      ⟨btcdAMD64NextBase, rs, flags, initialized m sp r, fs⟩ := by
    refine ⟨rfl, by simpa using link, top, base, g, rfl, low, high, tok,
      Eval.preserve path parser layout.parser, Eval.preserve path next layout.next,
      ?_, caller, saved, input.disabled, input.live, input.view, ?_, ?_⟩
    · dsimp only
      rw [frame _ _ access.guardFrame]
      exact room
    · simpa [BitVec.add_assoc] using input.clear
    · simpa [BitVec.add_assoc] using payload
  obtain ⟨before, t, run, ret, last, ok, kept⟩ := loop access bound simple canonical 0 _ first
  exact ⟨before, t, path.trans run, ret, last, ok, finalFrame kept⟩

end BtcLean.Impl.ISA.X86.Parse

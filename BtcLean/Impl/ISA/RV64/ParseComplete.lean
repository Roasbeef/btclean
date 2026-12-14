import BtcLean.Impl.ISA.RV64.ParseRead
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # Linked RV64 parsing of complete scripts

  The constructor parses the entire script before executing it. A
  successful read can skip arbitrary payload bytes. Its suffix is
  strictly shorter, even for a zero-byte PUSHDATA.

  Checked claims:
  * When successive Token.read calls exhaust the independent byte list,
    the linked loop terminates with a nil error and preserves the caller.
  * The entry theorem starts at checkScriptParses with a represented
    version-zero Go slice and ends after its return instruction.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8} {cap : Nat}

/-- The caller link and every protected read survive consecutive calls. -/
theorem Preserved.trans (h : Preserved sp m heap) (j : Preserved sp heap out) :
    Preserved sp m out :=
  ⟨j.1.trans h.1, fun a n off slot => (j.2 a n off slot).trans (h.2 a n off slot)⟩

/-- Starting at any complete suffix, successive checked calls to Next
consume it and the parser returns a nil interface. -/
theorem loop_complete (access : Readable p sp g data bytes) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) (even : ra &&& ~~~1 = ra)
    (pos : Nat) (s : State) (ready : AtNext sp ra g data bytes pos s)
    (capacity : readLE s.mem (sp + 128) 8 = word cap)
    (valid : Spend.Parses (bytes.drop pos)) :
    Returns p s (fun t => Success sp ra g t ∧ Preserved sp s.mem t.mem) := by
  by_cases lt : pos < bytes.length
  · obtain ⟨token, rest, parsed, more⟩ := valid.read lt
    obtain ⟨t, run, progress, suffix, next, room, kept⟩ :=
      consume_read access ready capacity lt bound fits limit parsed
    obtain ⟨before, out, path, ret, last, ok, final⟩ :=
      loop_complete access bound fits limit even (bytes.length - rest.length) t next room
        (by rw [← suffix]; exact more)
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
  exact ⟨read_after_spill _ _ _ _ _ ((below sp).field 224 8 (by decide)),
    fun _ _ _ slot => read_after_spill _ _ _ _ _ slot⟩
termination_by bytes.length - pos
decreasing_by omega

/-- The linked parser prepares a clean tokenizer and passes the
original script capacity to the first call of Next. -/
theorem startLoop (access : Readable p sp (r 27) (r 11) bytes)
    (parser : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (fun t =>
      AtNext sp (r 1) (r 27) (r 11) bytes 0 t ∧
      readLE t.mem (sp + 128) 8 = word (r 13).toNat ∧ Preserved sp m t.mem) := by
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
  have capacity : readLE (initialized m sp r) (sp + 128) 8 = word (r 13).toNat := by
    simpa [BitVec.add_assoc] using input.capacity
  have started : Preserved sp m (initialized m sp r) := ⟨(links m sp r).2,
    fun a n outside _ => frame a n outside⟩
  exact ⟨_, path, first, capacity, started⟩

/-- With sufficient stack and the barrier disabled, the linked version-zero
parser accepts every complete script shorter than 2³¹ bytes in a valid Go
slice. It restores the caller and returns through the original link. -/
theorem returns_complete (access : Readable p sp (r 27) (r 11) bytes)
    (parser : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (even : r 1 &&& ~~~1 = r 1) (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 13).toNat)
    (limit : (r 13).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    Returns p ⟨btcdRV64CheckScriptParsesBase, r, m⟩
      (fun t => Success sp (r 1) (r 27) t ∧ Preserved sp m t.mem) := by
  obtain ⟨s, path, first, capacity, started⟩ :=
    startLoop access parser next stack version size room disabled contents live
  obtain ⟨before, t, run, ret, last, ok, kept⟩ :=
    loop_complete access bound fits limit even 0 _ first capacity (by simpa using valid)
  exact ⟨before, t, path.trans run, ret, last, ok, started.trans kept⟩

end BtcLean.Impl.ISA.RV64.Parse

import BtcLean.Impl.ISA.X86.ParseRead
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # Linked x86-64 parsing of complete scripts

  The constructor parses the entire script before executing it. A
  successful read can skip arbitrary payload bytes. Its suffix is
  strictly shorter, even for a zero-byte PUSHDATA.

  Checked claims:
  * When successive Token.read calls exhaust the independent byte list,
    the linked loop terminates with a nil error and preserves the caller.
  * The entry theorem starts at checkScriptParses with a represented
    version-zero Go slice and ends after its return instruction.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g fs data : Word} {bytes : List UInt8} {cap : Nat}

/-- The return link and the protected reads survive consecutive calls. -/
theorem CompleteFrame.trans (h : CompleteFrame sp m heap) (j : CompleteFrame sp heap out) :
    CompleteFrame sp m out :=
  ⟨j.1.trans h.1, fun a n outside bp record =>
    (j.2 a n outside bp record).trans (h.2 a n outside bp record)⟩

/-- Starting at a complete suffix, the checked loop consumes the
remaining bytes and returns a nil error to its caller. -/
theorem loop_complete (access : CompleteAccess p sp g data bytes)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (canonical : ra.toNat < 2 ^ 47)
    (pos : Nat) (s : State) (ready : AtNext sp ra bp g fs data bytes pos s)
    (capacity : readLE s.mem (sp + 128) 8 = word cap)
    (valid : Spend.Parses (bytes.drop pos)) :
    Returns p s (fun t => Success sp ra bp g fs t ∧ CompleteFrame sp s.mem t.mem) := by
  by_cases lt : pos < bytes.length
  · obtain ⟨token, rest, parsed, more⟩ := valid.read lt
    obtain ⟨_, t, run, progress, suffix, next, room, kept⟩ :=
      consume_read access ready capacity lt bound fits limit parsed
    obtain ⟨before, out, path, ret, last, ok, final⟩ :=
      loop_complete access bound fits limit canonical _ t next room (suffix ▸ more)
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
  exact ⟨read_after_spill _ _ _ _ _ ((below sp).field 232 8 (by decide)),
    fun _ _ _ slot _ => read_after_spill _ _ _ _ _ slot⟩
termination_by bytes.length - pos
decreasing_by omega

/-- The linked parser entry initializes the tokenizer, preserves the
slice capacity and reaches the first nested call with cursor zero. -/
theorem startLoop (access : CompleteAccess p sp (r 14) (r 3) bytes)
    (parser : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : r 4 = sp + 232) (version : r 0 = 0) (size : r 1 = word bytes.length)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 3 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    ∃ t, CheckedTrace p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ t ∧
      AtNext sp (readLE m (sp + 232) 8) (r 5) (r 14) fs (r 3) bytes 0 t ∧
      readLE t.mem (sp + 128) 8 = word (r 7).toNat ∧ CompleteFrame sp m t.mem := by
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
  have capacity : readLE (initialized m sp r) (sp + 128) 8 = word (r 7).toNat := by
    simpa [BitVec.add_assoc] using input.capacity
  have started : CompleteFrame sp m (initialized m sp r) := ⟨(links m sp r).2.2,
    fun a n outside _ _ => frame a n outside⟩
  exact ⟨_, path, first, capacity, started⟩

/-- With enough stack and a disabled barrier, the linked version-zero
parser accepts a represented Go slice of any complete script shorter
than 2³¹ bytes. It restores the caller and preserves disjoint reads. -/
theorem returns_complete (access : CompleteAccess p sp (r 14) (r 3) bytes)
    (parser : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : r 4 = sp + 232) (version : r 0 = 0) (size : r 1 = word bytes.length)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (sp + 232) 8).toNat < 2 ^ 47)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 3 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 7).toNat)
    (limit : (r 7).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    Returns p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩
      (fun t => Success sp (readLE m (sp + 232) 8) (r 5) (r 14) fs t ∧
        CompleteFrame sp m t.mem) := by
  obtain ⟨initial, path, first, capacity, started⟩ :=
    startLoop (f := f) (fs := fs) access parser next stack version size lo hi room disabled
      contents live
  obtain ⟨before, t, run, ret, last, ok, kept⟩ :=
    loop_complete access bound fits limit canonical 0 initial first capacity (by simpa using valid)
  exact ⟨before, t, path.trans run, ret, last, ok, started.trans kept⟩

end BtcLean.Impl.ISA.X86.Parse

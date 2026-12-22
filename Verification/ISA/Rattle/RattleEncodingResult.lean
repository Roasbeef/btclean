import RattleEncodingInput

/-!
  # From the linked Go method entry to the Script encoding result

  Success includes the actual return, both zero interface words and
  the restored caller frame. A DER failure stops at a constructor
  with the original consensus word and the live stack. The caller's
  small-state flags remain part of the checked trace. The matching
  processor run permits any arithmetic flags before the first CMP.

  Checked claims:
  * The selected encoding result agrees with checkSignatureEncoding.
  * Each successful result satisfies Execute.EncodingReturned.
  * Each failed result identifies a linked DER error constructor.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

/-- The physical execution starts at the original PC with the original
registers and memory. The first CMP overwrites the starting arithmetic
flags and reaches the same state as the incoming checked trace. -/
theorem EncodingInput.fromBody {post : Nat → State → Prop}
    (h : EncodingInput p s sp flags sig) (body : Segment p (encodingStartState s sp) post) :
    Segment p { s with flags := .unknown } (fun k t =>
      CheckedTrace p s t ∧ ∃ j, k = 6 + j ∧ post j t) := by
  obtain ⟨live, user, _, _, path, run, rfl, rfl⟩ := h.enter
  obtain ⟨_, j, t, rest, suffixRun, done⟩ := body
  exact ⟨user, 6 + j, t, path.trans rest, run.append suffixRun, live.trans rest, j, rfl, done⟩

/-- The body preserves both stack stores, the original caller registers
and the consensus word in RDX at every encoding decision. -/
def EncodingLive (s : State) (sp : Word) (flags : BtcLean.Script.Flags) (t : State) : Prop :=
  t.mem = encodingWrites s.mem sp s.regs ∧ t.fsBase = s.fsBase ∧ t.regs 4 = sp ∧
    t.regs 5 = sp + 40 ∧ t.regs 14 = s.regs 14 ∧
    t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
    t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 ∧ t.regs 2 = Spend.btcdFlagArgument flags

/-- Every consensus encoding decision arises from the original method
entry. Each linked endpoint preserves the actual call frame. -/
theorem EncodingInput.branches (h : EncodingInput p s sp flags sig) :
    Segment p { s with flags := .unknown } (fun k t =>
      6 ≤ k ∧ CheckedTrace p s t ∧ EncodingLive s sp flags t ∧ EncodingBranches flags sig t.pc) := by
  have len : sig.length = sig.dropLast.length + 1 := by
    rw [List.length_dropLast]
    have := h.nonempty
    omega
  let args := encodingRegs s.regs sp
  have body := signature_consensus (r := args) (f := (encodingStartState s sp).flags)
    (fs := s.fsBase) h.code h.ex h.receiver h.wordAligned h.word h.payload len h.size h.small
  refine (h.fromBody body).mono ?_
  rintro k t ⟨path, j, lenRun, ⟨mem, fs, regs⟩, branches⟩
  refine ⟨by omega, path, ⟨mem, fs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, branches⟩
  all_goals
    first
    | exact regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact (regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (receiver_flags (r := args) h.word)

/-- A successful result includes the checker's linked RET. A failure
reaches a constructor while its arguments and caller frame are live. -/
def EncodingStop (p : RV64.Permissions) (s : State) (sp : Word)
    (flags : BtcLean.Script.Flags) (sig : List UInt8) (t : State) : Prop :=
  (checkSignatureEncoding flags sig = .ok () ∧ EncodingReturned p sp s t) ∨
  (checkSignatureEncoding flags sig = .error .sigDer ∧
    encodingErrorPC t.pc ∧ EncodingLive s sp flags t)

/-- The linked method realizes the Script encoding decision, including
the restored parser frame and both nil words on either successful exit. -/
theorem EncodingInput.finish (h : EncodingInput p s sp flags sig) :
    Segment p { s with flags := .unknown } (fun k t =>
      6 ≤ k ∧ CheckedTrace p s t ∧ EncodingStop p s sp flags sig t) := by
  obtain ⟨user, k, u, path, run, count, checked, live, branches⟩ := h.branches
  by_cases success : checkSignatureEncoding flags sig = .ok ()
  · obtain ⟨heap, fs, stack, _, g, lo, hi, _⟩ := live
    have link : readLE u.mem (sp + 48) 8 = readLE s.mem (sp + 48) 8 := by
      rw [heap, encoding_link]
    have base : readLE u.mem (sp + 40) 8 = s.regs 5 := by rw [heap, encoding_bp]
    have code := Eval.preserve checked h.mapped h.ex
    obtain ⟨_, j, t, tail, complete, _, ret, pc, top, bp, th, tls, l, x, out, ax, bx⟩ :=
      signature_nil_exit code h.ex (branches.2.2.1.mpr success) h.read stack h.aligned
        (by rw [link]; exact h.user)
    exact ⟨user, k + j, t, path.trans tail, run.append complete, by omega, checked.trans tail,
      .inl ⟨success, Returns.prepend checked ret, pc.trans link, top, bp.trans base,
        th.trans g, tls.trans fs, l.trans lo, x.trans hi, ax, bx, out.trans heap⟩⟩
  have error : checkSignatureEncoding flags sig = .error .sigDer := by
    unfold checkSignatureEncoding at success ⊢
    split
    · rfl
    rename_i ok
    exact (success (ite_eq_right ok)).elim
  exact ⟨user, k, u, path, run, count, checked, .inr ⟨error, branches.2.2.2.mpr error, live⟩⟩

#assert_axioms EncodingInput.fromBody
#assert_axioms EncodingInput.branches
#assert_axioms EncodingInput.finish

end BtcLean.Impl.ISA.X86.Rattle

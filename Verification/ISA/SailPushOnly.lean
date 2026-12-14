import SailError
import BtcLean.Impl.ISA.RV64.PushOnlyFailed

/-!
  # The linked RV64 push-only scan in lockstep with Sail

  The scanner can reject a non-push before a later malformed token.
  A failure during a read instead reaches the tokenizer's two error
  helpers. Each helper keeps its existing runtime contract. The
  executable regions include their text so the mapped bytes remain
  protected on the way to each call.

  Checked claims:
  * Each direct result pairs the scanner and all nested token reads
    with Sail and returns the independent push-only verdict.
  * A failed read pairs the segments on either side of both runtime
    responses, publishes the error and restores the incoming links.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word} {bytes : List UInt8}
  {protect : Word → Prop} {respond : State → Option State}

/-- Executable images for IsPushOnlyScript, Next, the error trampolines
and the runtime entries whose mappings the scanner must preserve. -/
def PushImages (addr : Word) (code : Array (BitVec 8)) : Prop :=
  (addr = btcdRV64PushOnlyBase ∧ code = btcdRV64PushOnly) ∨
  (addr = btcdRV64ConcatString4Base ∧ code = btcdRV64ConcatString4) ∨
  (addr = btcdRV64ConvTBase ∧ code = btcdRV64ConvT) ∨ ErrorImages addr code

private theorem push_fetches : everyHalfword btcdRV64PushOnly 0
    (btcdRV64PushOnly.size / 2) = true := by decide +kernel

private theorem string_fetches : everyHalfword btcdRV64ConcatString4 0
    (btcdRV64ConcatString4.size / 2) = true := by decide +kernel

private theorem convert_fetches : everyHalfword btcdRV64ConvT 0
    (btcdRV64ConvT.size / 2) = true := by decide +kernel

private theorem push_gap : Gapped PushImages := by
  rintro a left b right
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

private theorem narrowerPush (h : PushOnly.Access p sp (r 27) (r 10) bytes) :
    PushOnly.Access (withinImages p PushImages) sp (r 27) (r 10) bytes :=
  ⟨⟨member_access (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) h.next, h.read, h.write, h.aligned,
    h.spill, h.reload, h.code, h.tables, h.guard, h.safe, h.barrier, h.flag, h.lookup, h.opcode⟩,
    member_access (.inl ⟨rfl, rfl⟩) h.scan, h.separate⟩

private theorem narrowerSupport (h : PushOnly.ErrorSupport p protect m sp (r 10) bytes.length) :
    PushOnly.ErrorSupport (withinImages p PushImages) protect m sp (r 10) bytes.length :=
  ⟨h.layout, fun op => narrowerError (fun _ _ mem => .inr (.inr (.inr mem))) (h.access op),
    (member_access (p := p) (images := PushImages) (.inr (.inl ⟨rfl, rfl⟩))
      ⟨by decide, h.concat⟩).2,
    (member_access (p := p) (images := PushImages) (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      ⟨by decide, h.box⟩).2,
    h.code, h.text, h.script, h.link, h.caller⟩

/-- On ordinary user RAM the push-only scanner returns the independent
verdict directly or reaches a failed token read, the two modeled error
helpers and a false return. Every native step retires in Sail. -/
theorem paired_pushOnly (ramOK : UserRAM p)
    (access : PushOnly.Access p sp (r 27) (r 10) bytes)
    (scan : Text.Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (next : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (support : PushOnly.ErrorSupport p protect m sp (r 10) bytes.length)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63)
    (runtime : Next.ErrorRuntime respond protect p.readable ⟨btcdRV64PushOnlyBase, r, m⟩
      (Next.frame sp) (r 27)) :
    PairedReturnIn p PushImages ⟨btcdRV64PushOnlyBase, r, m⟩ (fun t =>
      PushOnly.CheckedResult sp r m bytes t ∧ readLE t.mem (r 2) 8 = readLE m (r 2) 8) ∨
    Script.isPushOnly bytes = false ∧
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      Relation.ReflTransGen (PairedIn p PushImages) ⟨btcdRV64PushOnlyBase, r, m⟩ active ∧
      active.pc = btcdRV64NextBase ∧
      active.regs 10 = sp + 16 ∧
      ScriptView active.mem (sp + 16) (r 10) bytes i ∧
      FailedAt active.mem (r 10) bytes[i] i bytes.length why ∧
      Relation.ReflTransGen (PairedIn p PushImages) active s ∧
      Next.ConcatArgs s.mem (Next.frame sp) (r 27) bytes[i] why s.regs ∧
      PairedError p PushImages protect respond why s u ∧
      PairedReturnIn p PushImages u
        (PushOnly.MalformedResult protect p.readable sp r m bytes active s) := by
  obtain ⟨loaded, stable⟩ := error_loaded access.next (support.access 0) support.layout
  have code : Loaded p PushImages m := by
    rintro a image (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | mem)
    · exact ⟨access.scan, scan, _, push_fetches⟩
    · exact ⟨⟨by decide, support.concat⟩, support.layout.concat.1, _, string_fetches⟩
    · exact ⟨⟨by decide, support.box⟩, support.layout.box.1, _, convert_fetches⟩
    · exact loaded _ _ mem
  have safe : Protected protect PushImages := by
    rintro a image (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | mem)
    · exact support.code
    · exact support.layout.concat.2.1
    · exact support.layout.box.2.1
    · exact stable _ _ mem
  rcases PushOnly.returns_all (narrowerPush access) scan next
      (narrowerSupport (bytes := bytes) support) stack size even room disabled contents live
      bound fits limit (preserving_runtime runtime) with direct |
      ⟨no, i, hi, why, active, s, u, failed, start, pc, tok, view, reason, path,
        actual, calls, ret⟩
  · exact .inl (paired_end ramOK push_gap code direct)
  have call : s.pc = btcdRV64ConcatString4Base := by
    obtain ⟨_, _, dest, _⟩ := calls
    exact dest
  have prefixRun := paired_segment ramOK push_gap code start (by rw [pc]; decide)
  have current := code.after start
  have run := paired_segment ramOK push_gap current path (by rw [call]; decide)
  obtain ⟨paired, mapped⟩ := paired_error ramOK push_gap (current.after path) safe calls
  exact .inr ⟨no, i, hi, why, active, s, u, failed, prefixRun, pc, tok, view, reason, run, actual,
    paired,
    paired_end ramOK push_gap mapped ret⟩

#assert_axioms BtcLean.Impl.ISA.RV64.PushOnly.returns_all
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_pushOnly

end BtcLean.Impl.ISA.RV64.SailCheck

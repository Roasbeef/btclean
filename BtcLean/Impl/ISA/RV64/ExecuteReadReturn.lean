import BtcLean.Impl.ISA.RV64.ExecuteReadAccess

/-!
  # The checked RV64 tokenizer return inside Step

  A successful call can update the embedded tokenizer, the nested
  link and a receiver spill at SP + 8. The rest of the caller frame
  includes the loop link and the pointers used by Step.

  Checked claims:
  * The actual return to Step publishes the independent token and
    leaves the next cursor at the start of the exact suffix.
  * The tokenizer ordinal increases by one. The engine opcode index
    and operation count retain their separate values.
  * The saved receiver, tokenizer pointer and loop link survive.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

/-- Outside the tokenizer and two nested spills, Step sees the
memory it supplied to Next, including its own three stores. -/
def ReadEffects (m out : Memory) (sp vm : Word) : Prop :=
  ∀ a n, DisjointRead (vm + 176) 88 a n → Apart (Next.frame sp) a n →
    Apart (sp + 8) a n → readLE out a n = readLE (stepStores m sp vm) a n

/-- All reads disjoint from the Step frame, link and tokenizer
retain their values at Step entry. -/
theorem ReadEffects.keep (h : ReadEffects m out sp vm) {a : Word} {n : Nat}
    (frame : DisjointRead sp 296 a n) (link : Apart (Next.frame sp) a n)
    (tok : DisjointRead (vm + 176) 88 a n) : readLE out a n = readLE m a n :=
  (h a n tok link (frame.storeField 8 8 (by decide))).trans
    (stepStores_framed m sp vm a n frame)

/-- The three actual stores to the Step frame remain available
after the return to Step. -/
theorem ReadEffects.slots (h : ReadEffects m out sp vm)
    (apart : DisjointRead sp 296 vm 440) :
    readLE out (sp + 0) 8 = btcdRV64ExecuteLoopBase + 40 ∧
    readLE out (sp + 264) 8 = vm ∧ readLE out (sp + 248) 8 = vm + 176 := by
  have tok := (apart.field 176 88 (by decide)).flip
  have saved (off : Nat) (fits : off + 8 ≤ 296) (safe : Apart (sp + 8) (sp + word off) 8) :
      readLE out (sp + word off) 8 = readLE (stepStores m sp vm) (sp + word off) 8 :=
    h _ _ (tok.field off 8 fits) ((below sp).field off 8 fits) safe
  refine ⟨(saved 0 (by decide) (DisjointRead.atOffsets _ (by decide))).trans ?_,
    (saved 264 (by decide) (DisjointRead.atOffsets _ (by decide))).trans ?_,
    (saved 248 (by decide) (DisjointRead.atOffsets _ (by decide))).trans ?_⟩
  all_goals
    simp (disch := decide) only [word, stepStores, BitVec.ofNat_eq_ofNat,
      DisjointRead.read_field, Scan.read_eight]

/-- The tokenizer return leaves the engine opcode index and
operation count unchanged. Neither represents the byte offset. -/
theorem ReadEffects.counters (h : ReadEffects m out sp vm)
    (apart : DisjointRead sp 296 vm 440) (link : Apart (Next.frame sp) vm 440) :
    readLE out (vm + 160) 8 = readLE m (vm + 160) 8 ∧
    readLE out (vm + 376) 8 = readLE m (vm + 376) 8 :=
  ⟨h.keep (apart.field 160 8 (by decide)) (link.field 160 8 (by decide))
      (DisjointRead.atOffsets _ (by decide)),
    h.keep (apart.field 376 8 (by decide)) (link.field 376 8 (by decide))
      (DisjointRead.atOffsets _ (by decide))⟩

/-- Step resumes at the actual call link with a successful Boolean,
the published token and suffix and the original error data word. -/
def ReadReturn (m : Memory) (sp vm g data : Word) (bytes : List UInt8) (pos cap : Nat)
    (token : Script.Token) (rest : List UInt8) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 114 ∧ t.regs 1 = btcdRV64EngineStepBase + 114 ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧
  ReadEffects m t.mem sp vm ∧
  readLE t.mem (vm + 176 + 80) 8 = readLE m (vm + 176 + 80) 8 ∧
  Published m t.mem (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier bytes pos cap token rest ∧
  SliceHeader t.mem (vm + 176) data pos cap token

/-- A successful independent read at the represented cursor gives
a checked Next return with the full token and actual frame effects. -/
theorem ToNext.readOfRead (entry : ToNext m sp vm g s)
    (h : ReadLayout p sp vm g data bytes)
    (code : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (room : (readLE m (g + 16) 8).toNat < sp.toNat)
    (input : Input m (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (inside : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Returns p s (ReadReturn m sp vm g data bytes pos cap token rest) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, link, top, tok, thread, mem⟩ := entry
  dsimp only at addr link top tok thread mem
  subst pc heap
  have access := h.access (r := rs) ⟨rfl, link, top, tok, thread, rfl⟩
    code room input inside bound fits limit
  obtain ⟨before, after, run, ret, step, pc, saved, stack, goroutine, ok, kept, err,
      published, header⟩ :=
    Next.checked_readSlice access parsed
  unfold Next.Preserves at kept
  rw [tok, top, readSpill] at kept
  rw [tok] at err published header
  have frame := stepStores_framed m sp vm
  have away := h.apart.field 176 88 (by decide)
  refine ⟨before, after, run, ret, step, pc.trans link, saved.trans link, stack.trans top,
    goroutine.trans thread, ok, kept,
    err.trans (frame _ _ (away.field 80 8 (by decide))), ?_, header⟩
  unfold Published at published
  erw [frame _ _ (away.field 32 4 (by decide))] at published
  exact published

end BtcLean.Impl.ISA.RV64.Execute

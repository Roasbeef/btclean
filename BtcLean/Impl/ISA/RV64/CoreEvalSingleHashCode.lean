import BtcLean.Impl.ISA.RV64.CoreEvalDigest
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The code of RIPEMD160, SHA1 and SHA256 on RV64

  Each of the three opcodes has its own copy of the same code. It
  constructs a context in the frame, writes the top element to it and
  finalizes it into the block of the result.

  Checked claims:
  * The machine steps around the three calls.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def ripemdRaw := isa_region coreRV64EvalScript 12364 36
private def sha1Raw := isa_region coreRV64EvalScript 12400 38
private def sha256Raw := isa_region coreRV64EvalScript 12548 38

private def ripemdCode := ripemdRaw.val
private def sha1Code := sha1Raw.val
private def sha256Code := sha256Raw.val

private def ripemdSlice : Slice := ⟨12364, ripemdCode, by decide +kernel, _, by decide +kernel,
  ripemdRaw.property⟩
private def sha1Slice : Slice := ⟨12400, sha1Code, by decide +kernel, _, by decide +kernel,
  sha1Raw.property⟩
private def sha256Slice : Slice := ⟨12548, sha256Code, by decide +kernel, _, by decide +kernel,
  sha256Raw.property⟩

/-- The opcodes with one digest, their classes, the slots of the contexts and
the places after the constructors. -/
def singles : List (HashKind × Hasher × Word × Nat) :=
  [(.ripemd160, .short .ripemd160, 960#64, 12372), (.sha1, .short .sha1, 1056#64, 12410),
    (.sha256, .sha256, 1248#64, 12558)]

variable {p : Permissions} {m : Memory} {E : EvalCall} {a b o head : Word} {r : Nat → Word}
  {n l : Nat} {k : HashKind} {c : Hasher}

/-- The context is constructed. -/
theorem singleStart (one : (k, c, o, l) ∈ singles) (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + word (digestPlace k), r, m⟩ fun t =>
      Calling E.sp t.regs m (constructEntry c) (evalEntry + word l) t ∧ EvalHold E t.regs ∧
      Regs [(8, E.sp + o), (20, r 20)] t.regs ∧ t.regs 10 = E.sp + o := by
  obtain ⟨r2, -⟩ := hold.all
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine enterSlice ripemdSlice ripemdCode 0 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r2]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl⟩
  · refine enterSlice sha1Slice sha1Code 0 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r2]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl⟩
  · refine enterSlice sha256Slice sha256Code 0 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r2]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl⟩

/-- The contents of the top element go to the context. -/
theorem singleWrite (one : (k, c, o, l) ∈ singles) (linked : Linked p m) (hold : EvalHold E r)
    (r8 : r 8 = a) (r20 : r 20 = head) (source : Span p.readable head 24)
    (headEven : head.toNat % 8 = 0) (begin_ : readLE m head 8 = b)
    (end_ : readLE m (head + 8#64) 8 = b + word n) :
    CheckedArrives p ⟨evalEntry + word l, r, m⟩ fun t =>
      Calling E.sp t.regs m (writeEntry c) (evalEntry + word (l + 16)) t ∧ EvalHold E t.regs ∧
      t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = word n := by
  obtain ⟨r2, -⟩ := hold.all
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine enterSlice ripemdSlice ripemdCode 8 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r8, r20, begin_, end_, X86.Counts.distance, X86.Counts.span]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), rfl, rfl, rfl⟩
  · refine enterSlice sha1Slice sha1Code 10 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r8, r20, begin_, end_, X86.Counts.distance, X86.Counts.span]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), rfl, rfl, rfl⟩
  · refine enterSlice sha256Slice sha256Code 10 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r8, r20, begin_, end_, X86.Counts.distance, X86.Counts.span]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), rfl, rfl, rfl⟩

/-- The digest goes to the block of the result. -/
theorem singleLast (one : (k, c, o, l) ∈ singles) (linked : Linked p m)
    (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (first : readLE m (E.sp + 816#64) 8 = b) :
    CheckedArrives p ⟨evalEntry + word (l + 16), r, m⟩ fun t =>
      Calling E.sp t.regs m (finalizeEntry c) (evalEntry + word (l + 24)) t ∧
      EvalHold E t.regs ∧ t.regs 10 = r 10 ∧ t.regs 11 = b := by
  obtain ⟨r2, -⟩ := hold.all
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine enterSlice ripemdSlice ripemdCode 24 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, first]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩
  · refine enterSlice sha1Slice sha1Code 26 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, first]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩
  · refine enterSlice sha256Slice sha256Code 26 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, first]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩

/-- The handler goes on with the release of the top element. -/
theorem singleDone (one : (k, c, o, l) ∈ singles) (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + word (l + 24), r, m⟩ fun t =>
      EvalSite E (evalEntry + 1812) t ∧ t.mem = m := by
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine enterSlice ripemdSlice ripemdCode 32 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩
  · refine enterSlice sha1Slice sha1Code 34 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩
  · refine enterSlice sha256Slice sha256Code 34 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval

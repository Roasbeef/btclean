import BtcLean.Impl.ISA.RV64.NextSuccessAccess
import BtcLean.Impl.ISA.RV64.ParseWidthOne

/-!
  # A checked RV64 parser iteration for any successful token

  A push reloads the capacity and spills its receiver eight bytes above
  the parser's stack pointer. This is inside the reserved parser frame
  and misses the parser's saved link, caller link and receiver.

  Checked claims:
  * Every successful Token.read advances the loop to the exact suffix.
  * Both words of the error interface remain zero, the original capacity
    is unchanged and reads outside the stack frames are preserved.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes rest : List UInt8} {pos cap : Nat}

private theorem spillAddress (sp : Word) : Next.frame sp + 112 = sp + 8 := by
  rw [Next.frame, BitVec.add_assoc]
  rfl

/-- The parser's stack and read permissions suffice for a nested
successful call, including the extra spill on the push paths. -/
theorem pushAccess (access : Readable p sp g data bytes)
    (ready : AtNext sp ra g data bytes pos ⟨btcdRV64NextBase, r, m⟩)
    (capacity : readLE m (sp + 128) 8 = word cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r m data bytes pos cap lt := by
  obtain ⟨_, link, top, thread, tok, _, next, room, _, disabled, live, view, itab, _⟩ := ready
  dsimp only at link top thread tok next room disabled live view itab
  have h := access.layout
  have entry := h.entry top tok (by rw [thread]; exact access.guard)
  refine ⟨bound, fits, limit, entry, access.lookup pos lt, ?_, ?_, access.barrier, next,
    by rwa [thread, top], by rw [link]; decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tok]
    exact h.write.field 112 88 (by decide)
  · rw [top, spillAddress]
    exact Spend.rvSlot h.write h.aligned (by decide) (by decide) (by decide)
  · rw [tok]
    exact ⟨view, live, by rw [BitVec.add_assoc]; exact capacity,
      by rw [BitVec.add_assoc]; exact itab, disabled⟩
  · rw [top, tok]
    exact ⟨(below sp).field 112 88 (by decide), access.spill, access.flagSpill⟩
  · rw [top, spillAddress, tok]
    exact ⟨DisjointRead.atOffsets _ (by decide), access.tables.field 8 8 (by decide),
      access.flag.storeField 8 8 (by decide)⟩
  · rw [tok]
    exact access.tables.field 112 88 (by decide)
  · rw [tok]
    exact access.flag.storeField 112 88 (by decide)
  · rw [top]
    exact h.away
  · rw [tok]
    exact access.separate

private theorem keptLinks (top : r 2 = sp) (tok : r 10 = sp + 112)
    (kept : Next.Preserves r m out) :
    readLE out sp 8 = readLE m sp 8 ∧ Preserved sp m out := by
  unfold Next.Preserves at kept
  rw [top, tok, spillAddress] at kept
  refine ⟨?_, ?_, ?_⟩
  · have link := kept (sp + 0) 8 (DisjointRead.atOffsets _ (by decide))
      ((below sp).field 0 8 (by decide)) (DisjointRead.atOffsets _ (by decide))
    simpa using link
  · exact kept _ _ (DisjointRead.atOffsets _ (by decide))
      ((below sp).field 224 8 (by decide)) (DisjointRead.atOffsets _ (by decide))
  · intro a n frame slot
    exact kept a n (frame.storeField 112 88 (by decide)) slot (frame.storeField 8 8 (by decide))

/-- A successful independent read leads to a checked call on the exact
remaining suffix, with the same Go capacity and both links intact. -/
theorem consume_read {s : State} {token : Script.Token} (access : Readable p sp g data bytes)
    (ready : AtNext sp ra g data bytes pos s)
    (capacity : readLE s.mem (sp + 128) 8 = word cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    let next := bytes.length - rest.length
    CheckedArrives p s (fun t => pos < next ∧ rest = bytes.drop next ∧
      AtNext sp ra g data bytes next t ∧ readLE t.mem (sp + 128) 8 = word cap ∧
      Preserved sp s.mem t.mem) := by
  dsimp only
  obtain ⟨pc, r, m⟩ := s
  have dest : pc = btcdRV64NextBase := ready.1
  subst pc
  have h := pushAccess access ready capacity lt bound fits limit
  obtain ⟨_, link, top, thread, tok, parser, next, room, saved, _, _, _, _, payload⟩ := ready
  dsimp only at link top thread tok parser next room saved payload
  obtain ⟨before, ⟨pc, rs, out⟩, path, _, last, addr, _, rsp, gEq, yes, kept, dataEq, result⟩ :=
    Next.checked_of_read h parsed
  dsimp only at addr rsp gEq yes kept dataEq result
  rw [link] at addr
  subst pc
  have run := path.tail last
  have mapped := CheckedTrace.mapped run parser access.layout.parser.2
  have again := CheckedTrace.mapped run next access.layout.next.2
  obtain ⟨t, trace, back, ret, stack, gBack, receiver, mem⟩ :=
    repeatCall mapped access.layout.parser (rsp.trans top) yes
  obtain ⟨same, frame⟩ := keptLinks top tok kept
  rw [tok, BitVec.add_assoc] at dataEq
  rw [tok] at result
  obtain ⟨progress, suffix, input, _⟩ := result
  refine ⟨t, run.trans trace, progress, suffix, ⟨back, ret, stack, gBack.trans (gEq.trans thread),
    receiver, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals rw [mem]
  · exact mapped
  · exact again
  · rw [frame.2 _ _ access.guardFrame access.guardSpill]
    exact room
  · exact same.trans saved
  · exact input.disabled
  · exact input.live
  · exact input.view
  · simpa [BitVec.add_assoc] using input.clear
  · exact dataEq.trans payload
  · simpa [BitVec.add_assoc] using input.capacity
  · exact frame

end BtcLean.Impl.ISA.RV64.Parse

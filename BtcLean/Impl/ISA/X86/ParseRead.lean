import BtcLean.Impl.ISA.X86.NextSuccessAccess
import BtcLean.Impl.ISA.X86.ParseWidthOne

/-!
  # A checked x86-64 parser iteration for any successful token

  The receiver spill occupies a reserved slot inside the parser frame.
  A prefixed push also saves the selected record forty bytes below
  the nested return link, outside that frame.

  Checked claims:
  * Each successful read advances to the exact remaining suffix.
  * The capacity, both error words, caller links and reads disjoint
    from the parser frame and two nested spills survive.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g fs data : Word} {bytes rest : List UInt8} {pos cap : Nat}

/-- In addition to the usual parser layout, a prefixed push needs
the nested record slot to be accessible and separate from live inputs. -/
structure CompleteAccess (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop
    extends Readable p sp g data bytes where
  /-- The tokenizer saves and reloads the selected record. -/
  recordRW : UserSpan p.writable (sp - 40) 8 ∧ UserSpan p.readable (sp - 40) 8
  /-- The record slot misses the guard. -/
  recordGuard : Apart (sp - 40) (g + 16) 8
  /-- The record slot misses the script and opcode tables. -/
  recordTables : OutsideTables (sp - 40) 8 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The record slot misses the barrier flag. -/
  recordFlag : Apart (sp - 40) btcdAMD64Barrier 4

/-- The return link and reads outside the frame and both spills
retain their original values. -/
def CompleteFrame (sp : Word) (m out : Memory) : Prop :=
  readLE out (sp + 232) 8 = readLE m (sp + 232) 8 ∧
  ∀ a n, DisjointRead sp 256 a n → Apart (sp - 8) a n → Apart (sp - 40) a n →
    readLE out a n = readLE m a n

private theorem spillAddress (sp : Word) : Next.frame sp + 120 = sp + 8 := by
  simp only [Next.frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem recordAddress (sp : Word) : Next.frame sp + 72 = sp - 40 := by
  simp only [Next.frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem under (sp : Word) : Apart (sp - 40) sp 256 := by
  have apart : Apart (sp - 40 + 0#64) (sp - 40 + 40) 256 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero, BitVec.sub_add_cancel] at apart
  exact apart

private theorem missesNext {a : Word}
    (write : UserSpan p.writable a 8)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :
    Apart a btcdAMD64NextBase btcdAMD64Next.size := by
  intro j hj
  apply Nat.le_of_not_gt
  intro overlap
  have atByte := (write.2 _ overlap).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at atByte
  exact p.protectedCode _ (ex.2 j hj).2 atByte

/-- The parser layout permits all stack and receiver accesses of
a checked successful call, including the two additional push spills. -/
theorem pushAccess (access : CompleteAccess p sp g data bytes)
    (ready : AtNext sp ra bp g fs data bytes pos ⟨btcdAMD64NextBase, r, f, m, fs⟩)
    (capacity : readLE m (sp + 128) 8 = word cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r m data bytes pos cap lt := by
  obtain ⟨_, link, top, _, thread, _, low, high, tok, _, next, room,
    _, _, disabled, live, view, itab, _⟩ := ready
  dsimp only at link top thread low high tok next room disabled live view itab
  have h := access.layout
  have entry := h.entry top tok (by rw [thread]; exact access.guard)
  have save : UserSpan p.writable (Next.frame (r 4) + 120) 8 := by
    rw [top, spillAddress]
    exact h.write.field 8 8 (by decide)
  refine ⟨bound, fits, limit, entry, access.lookup pos lt, ?_, save, ?_, access.barrier, next,
    by rwa [thread, top], by rw [top, link]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    missesNext save h.next, ?_, low, high⟩
  · rw [tok]
    exact h.write.field 112 88 (by decide)
  · rw [top, recordAddress]
    exact access.recordRW
  · rw [tok, top]
    simpa using (show DisjointRead (sp + 112) 88 (sp + 0) 8 from
      DisjointRead.atOffsets _ (by decide))
  · rw [tok]
    exact ⟨view, live, by rw [BitVec.add_assoc]; exact capacity,
      by rw [BitVec.add_assoc]; exact itab, disabled⟩
  · rw [top, tok]
    exact ⟨(below sp).field 112 88 (by decide), access.spill, access.flagSpill⟩
  · rw [top, spillAddress, tok]
    exact ⟨DisjointRead.atOffsets _ (by decide), access.tables.field 8 8 (by decide),
      access.flag.storeField 8 8 (by decide)⟩
  · rw [top, recordAddress, tok]
    exact ⟨(under sp).field 112 88 (by decide), access.recordTables, access.recordFlag⟩
  · rw [tok]
    exact access.tables.field 112 88 (by decide)
  · rw [tok]
    exact access.flag.storeField 112 88 (by decide)
  · rw [top]
    exact h.away
  · rw [tok]
    exact access.separate
  · rw [top, recordAddress]
    exact missesNext access.recordRW.1 h.next

private theorem keptLinks (top : r 4 = sp) (tok : r 0 = sp + 112)
    (kept : Next.Preserves r m out) :
    readLE out sp 8 = readLE m sp 8 ∧ readLE out (sp + 224) 8 = readLE m (sp + 224) 8 ∧
    CompleteFrame sp m out := by
  unfold Next.Preserves at kept
  rw [top, tok, spillAddress, recordAddress] at kept
  refine ⟨?_, ?_, ?_, ?_⟩
  · have link := kept (sp + 0) 8 (DisjointRead.atOffsets _ (by decide))
      ((below sp).field 0 8 (by decide)) (DisjointRead.atOffsets _ (by decide))
      ((under sp).field 0 8 (by decide))
    simpa using link
  · exact kept _ _ (DisjointRead.atOffsets _ (by decide))
      ((below sp).field 224 8 (by decide)) (DisjointRead.atOffsets _ (by decide))
      ((under sp).field 224 8 (by decide))
  · exact kept _ _ (DisjointRead.atOffsets _ (by decide))
      ((below sp).field 232 8 (by decide)) (DisjointRead.atOffsets _ (by decide))
      ((under sp).field 232 8 (by decide))
  · intro a n frame slot record
    exact kept a n (frame.storeField 112 88 (by decide)) slot (frame.storeField 8 8 (by decide))
      record

/-- A successful independent read advances the parser to the next
call with its links, capacity and the exact remaining suffix. -/
theorem consume_read {s : State} {token : Script.Token}
    (access : CompleteAccess p sp g data bytes)
    (ready : AtNext sp ra bp g fs data bytes pos s)
    (capacity : readLE s.mem (sp + 128) 8 = word cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    let next := bytes.length - rest.length
    CheckedArrives p s (fun t => pos < next ∧ rest = bytes.drop next ∧
      AtNext sp ra bp g fs data bytes next t ∧ readLE t.mem (sp + 128) 8 = word cap ∧
      CompleteFrame sp s.mem t.mem) := by
  dsimp only
  obtain ⟨pc, r, f, m, tls⟩ := s
  have dest : pc = btcdAMD64NextBase := ready.1
  have seg : tls = fs := ready.2.2.2.2.2.1
  subst pc tls
  have h := pushAccess access ready capacity lt bound fits limit
  obtain ⟨_, link, top, base, thread, _, low, high, tok, parser, next, room,
    caller, saved, _, _, _, _, payload⟩ := ready
  dsimp only at link top base thread low high tok parser next room caller saved payload
  obtain ⟨before, ⟨pc, rs, flags, out, tls⟩, path, _, last, addr, rsp, rbp, gEq, segment,
    lo, hi, yes, kept, dataEq, result⟩ := Next.checked_of_read h f fs parsed
  dsimp only at addr rsp rbp gEq segment lo hi yes kept dataEq result
  rw [top, link] at addr
  rw [top] at rsp
  subst pc tls
  have run := path.tail last
  have mapped := Eval.preserve run parser access.layout.parser
  have again := Eval.preserve run next access.layout.next
  obtain ⟨ret, bpEq, frame⟩ := keptLinks top tok kept
  have same := ret.trans link
  obtain ⟨_, t, trace, back, stack, bpBack, gBack, seg, l, u, receiver, mem⟩ :=
    repeatCall (f := flags) (fs := fs) mapped access.layout.parser access.layout.write rsp yes same
  rw [tok, BitVec.add_assoc] at dataEq
  rw [tok] at result
  obtain ⟨progress, suffix, input, _⟩ := result
  refine ⟨?_, t, run.trans trace, progress, suffix, ⟨back, ?_, stack, bpBack.trans (rbp.trans base),
    gBack.trans (gEq.trans thread), seg, l.trans (lo.trans low), u.trans (hi.trans high), receiver,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    decide
  all_goals rw [mem]
  · exact same
  · exact mapped
  · exact again
  · rw [frame.2 _ _ access.guardFrame access.guardSpill access.recordGuard]
    exact room
  · exact bpEq.trans caller
  · exact frame.1.trans saved
  · exact input.disabled
  · exact input.live
  · exact input.view
  · simpa [BitVec.add_assoc] using input.clear
  · exact dataEq.trans payload
  · simpa [BitVec.add_assoc] using input.capacity
  · exact frame

end BtcLean.Impl.ISA.X86.Parse

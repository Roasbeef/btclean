import BtcLean.Impl.ISA.X86.NextOneAccess
import BtcLean.Impl.ISA.X86.ParseEmpty
import BtcLean.Impl.ISA.Outcome
import BtcLean.Impl.ISA.X86.VerifyTruth

/-!
  # A checked x86-64 parser iteration for a width-one opcode

  The version-zero parser calls Next until its result is false. After
  a successful call the parser reloads the same receiver address. The
  cursor advances and the error interface remains nil.

  Checked claims:
  * A successful iteration reenters Next with the same SP, g and receiver.
  * Only the receiver and the nested BP spill can change in the loop.
  * The second word of the nil interface stays clear.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart read_after_spill)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m out heap : Memory} {r : Nat → Word}
  {sp ra bp g data fs : Word} {f : Flags} {bytes : List UInt8} {pos : Nat}

/-- Within the parser loop all reads outside the receiver and the
nested BP slot retain their original values. -/
def Stable (sp : Word) (m out : Memory) : Prop :=
  ∀ a n, Apart (sp - 8) a n → DisjointRead (sp + 112) 88 a n →
    readLE out a n = readLE m a n

/-- The loop's read guarantee composes across calls. -/
theorem Stable.trans (h : Stable sp m heap) (j : Stable sp heap out) :
    Stable sp m out :=
  fun a n slot tok => (j a n slot tok).trans (h a n slot tok)

/-- The entry spill, ordinal increment, cursor store and token publication
leave all disjoint reads untouched. -/
theorem stable_one {op : UInt8} (stack : r 4 = sp) (tok : r 0 = sp + 112)
    (mem : out = oneMemory (Next.advanced r m) (r 0) pos (record btcdAMD64OpcodesBase op)) :
    Stable sp m out := by
  intro a n slot recv
  rw [mem, tok, oneMemory_read recv, Next.advanced, stack, tok]
  exact read_advanced slot (recv.storeField 32 4 (by decide)) _ _ _

/-- The data word of the error interface also survives an ordinary
token publication. -/
theorem error_data {op : UInt8} (stack : r 4 = sp) (tok : r 0 = sp + 112)
    (mem : out = oneMemory (Next.advanced r m) (r 0) pos (record btcdAMD64OpcodesBase op))
    (data : readLE m (sp + 192) 8 = 0) :
    readLE out (sp + 192) 8 = 0 := by
  rw [mem, tok, Next.advanced, stack, tok]
  simp (disch := decide) only [oneMemory, BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne,
    BtcLean.Impl.Btcd.RiscV.Tokenizer.advanceCursor, store64, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  exact (read_after_spill _ _ _ _ _ ((below sp).field 192 8 (by decide))).trans data

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- When Next returns true, the parser reloads the receiver address.
The new CALL pushes the identical link, leaving memory unchanged. -/
theorem repeatCall (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (ex : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (write : UserSpan p.writable sp 256) (stack : r 4 = sp + 8) (yes : r 0 = 1)
    (link : readLE m sp 8 = btcdAMD64CheckScriptParsesBase + 328) :
    CheckedArrives p ⟨btcdAMD64CheckScriptParsesBase + 328, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = sp + 112 ∧
      t.mem = m) := by
  x86_block mapped
  rw [yes, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_sub_cancel]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  · have same := Verify.restoreWord m sp
    rw [link] at same
    exact same

/-- The script and lookup data are readable and separate from the
parser frame and the nested spill. The write barrier has a live word. -/
structure Readable (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop where
  /-- The ordinary parser frame is accessible. -/
  layout : Layout p sp
  /-- The nested call reads its stack guard. -/
  guard : UserSpan p.readable (g + 16) 8
  /-- Initialization leaves the guard untouched. -/
  guardFrame : DisjointRead sp 256 (g + 16) 8
  /-- The guard survives the nested BP spill. -/
  guardSpill : Apart (sp - 8) (g + 16) 8
  /-- Both frames are separated from the script bytes and tables. -/
  tables : OutsideTables sp 256 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The nested spill also misses all table bytes. -/
  spill : OutsideTables (sp - 8) 8 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The receiver cannot overlap any instruction byte of Next. -/
  separate : DisjointRead (sp + 112) 88 btcdAMD64NextBase btcdAMD64Next.size
  /-- The runtime write barrier flag is readable. -/
  barrier : UserSpan p.readable btcdAMD64Barrier 4
  /-- The parser frame cannot modify that flag. -/
  flag : DisjointRead sp 256 btcdAMD64Barrier 4
  /-- The nested spill cannot modify the flag. -/
  flagSpill : Apart (sp - 8) btcdAMD64Barrier 4
  /-- Each in-range byte selects a readable opcode width. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

/-- The parser has reached the next call with the two return links,
saved BP, a clean error interface and the specified cursor. -/
def AtNext (sp ra bp g fs data : Word) (bytes : List UInt8) (pos : Nat) (s : State) : Prop :=
  s.pc = btcdAMD64NextBase ∧ readLE s.mem sp 8 = btcdAMD64CheckScriptParsesBase + 328 ∧
  s.regs 4 = sp ∧ s.regs 5 = sp + 224 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = sp + 112 ∧
  Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses s.mem ∧
  Mapped btcdAMD64NextBase btcdAMD64Next s.mem ∧
  (readLE s.mem (g + 16) 8).toNat < sp.toNat ∧
  readLE s.mem (sp + 224) 8 = bp ∧ readLE s.mem (sp + 232) 8 = ra ∧
  readLE s.mem btcdAMD64Barrier 4 = 0 ∧
  LiveTables s.mem btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase ∧
  ScriptView s.mem (sp + 112) data bytes pos ∧
  readLE s.mem (sp + 184) 8 = 0 ∧ readLE s.mem (sp + 192) 8 = 0

/-- A width-one token advances the cursor by one and restores the
loop invariant at the next call. -/
theorem consume {s : State} (access : Readable p sp g data bytes)
    (ready : AtNext sp ra bp g fs data bytes pos s) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (one : Btcd.RiscV.OpcodeTable.width bytes[pos] = 1) :
    CheckedArrives p s (fun t =>
      AtNext sp ra bp g fs data bytes (pos + 1) t ∧ Stable sp s.mem t.mem) := by
  obtain ⟨pc, r, f, m, tls⟩ := s
  obtain ⟨atPC, link, top, base, thread, seg, low, high, tok, parser, next, room,
    caller, saved, disabled, live, view, itab, payload⟩ := ready
  dsimp only at atPC link top base thread seg low high tok parser next room caller saved
  dsimp only at disabled live view itab payload
  subst pc tls
  have h := access.layout
  have entry := h.entry top tok (by rw [thread]; exact access.guard)
  have clear : readLE m (r 0 + 72) 8 = 0 := by
    rw [tok, BitVec.add_assoc]
    exact itab
  have slot : DisjointRead (sp + 112) 88 sp 8 := by
    simpa using (show DisjointRead (sp + 112) 88 (sp + 0) 8 from
      DisjointRead.atOffsets _ (by decide))
  obtain ⟨before, ⟨pc, rs, flags, out, tls⟩, path, _, last, addr, rsp, rbp, gEq, segment,
    lo, hi, yes, mem, result⟩ :=
    Next.checked_one r f m fs data bytes pos lt bound entry
      (by rw [tok]; exact h.write.field 112 88 (by decide)) (access.lookup pos lt)
      access.barrier (by rw [top, link]; decide) next
      (by rwa [thread, top]) (by rw [top]; exact h.away)
      (by rw [top, tok]; exact (below sp).field 112 88 (by decide))
      (by rwa [tok]) live
      (by rw [top]; exact access.spill) (by rw [tok]; exact access.tables.field 112 88 (by decide))
      (by rw [tok]; exact access.separate) clear
      (by rw [tok]; exact access.flag.storeField 112 88 (by decide))
      (by rw [top]; exact access.flagSpill) disabled low high (by rwa [tok, top]) one
  dsimp only at addr rsp rbp gEq segment lo hi yes mem result
  rw [top, link] at addr
  rw [top] at rsp
  subst pc tls
  have run := path.tail last
  have kept := stable_one top tok mem
  have mapped := Eval.preserve run parser h.parser
  have again := Eval.preserve run next h.next
  have same := (kept _ _ (fun j hj => below sp j (by omega)) slot).trans link
  obtain ⟨_, t, trace, dest, stack, frame, gBack, tls, l, u, receiver, heap⟩ :=
    repeatCall (f := flags) (fs := fs) mapped h.parser h.write rsp yes same
  refine ⟨?_, t, run.trans trace, ⟨dest, ?_, stack, frame.trans (rbp.trans base),
    gBack.trans (gEq.trans thread), tls, l.trans lo, u.trans hi, receiver,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    decide
  all_goals rw [heap]
  · exact same
  · exact mapped
  · exact again
  · rw [kept _ _ access.guardSpill (access.guardFrame.storeField 112 88 (by decide))]
    exact room
  · exact (kept _ _ ((below sp).field 224 8 (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans caller
  · exact (kept _ _ ((below sp).field 232 8 (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans saved
  · exact (kept _ _ access.flagSpill (access.flag.storeField 112 88 (by decide))).trans disabled
  · exact result.2.2.1
  · rw [← tok]
    exact result.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, clean⟩ := result
    rw [tok, BitVec.add_assoc] at clean
    exact clean
  · exact error_data top tok mem payload
  · exact kept

end BtcLean.Impl.ISA.X86.Parse

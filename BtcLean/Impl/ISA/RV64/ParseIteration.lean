import BtcLean.Impl.ISA.RV64.NextOneAccess
import BtcLean.Impl.ISA.RV64.ParseEmpty
import BtcLean.Impl.ISA.Outcome

/-!
  # A checked RV64 parser iteration for a width-one opcode

  The version-zero parser calls Next until its result is false. After
  a successful call the parser reloads the same receiver address. The
  cursor advances and the error interface remains nil.

  Checked claims:
  * A successful iteration reenters Next with the same SP, g and receiver.
  * Only the receiver and the nested link spill can change in the loop.
  * The second word of the nil interface stays clear.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m out heap : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8} {pos : Nat}

/-- Within the parser loop all reads outside the receiver and the
nested link slot retain their original values. -/
def Stable (sp : Word) (m out : Memory) : Prop :=
  ∀ a n, Apart (Next.frame sp) a n → DisjointRead (sp + 112) 88 a n →
    readLE out a n = readLE m a n

/-- The loop's read guarantee composes across calls. -/
theorem Stable.trans (h : Stable sp m heap) (j : Stable sp heap out) :
    Stable sp m out :=
  fun a n slot tok => (j a n slot tok).trans (h a n slot tok)

/-- The entry spill, ordinal increment, cursor store and token publication
leave all disjoint reads untouched. -/
theorem stable_one {op : UInt8} (stack : r 2 = sp) (tok : r 10 = sp + 112)
    (mem : out = oneMemory (Next.advanced r m) (r 10) pos (record btcdRV64OpcodesBase op)) :
    Stable sp m out := by
  intro a n slot recv
  rw [mem, tok, oneMemory_read recv, Next.advanced, stack, tok]
  exact read_advanced slot (recv.storeField 32 4 (by decide)) _ _ _

/-- The data word of the error interface also survives an ordinary
token publication. -/
theorem error_data {op : UInt8} (stack : r 2 = sp) (tok : r 10 = sp + 112)
    (mem : out = oneMemory (Next.advanced r m) (r 10) pos (record btcdRV64OpcodesBase op))
    (data : readLE m (sp + 192) 8 = 0) :
    readLE out (sp + 192) 8 = 0 := by
  rw [mem, tok, Next.advanced, stack, tok]
  simp (disch := decide) only [oneMemory, BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne,
    BtcLean.Impl.Btcd.RiscV.Tokenizer.advanceCursor, store64, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  exact (read_after_spill _ _ _ _ _ ((below sp).field 192 8 (by decide))).trans data

/-- After Next returns true the parser reloads the receiver address
and makes another linked call without further writes. -/
theorem repeatCall (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (ex : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (stack : r 2 = sp) (yes : r 10 = 1) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase + 298, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64CheckScriptParsesBase + 298 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 112 ∧ t.mem = m) := by
  rv_block mapped
  rw [yes, ite_eq_left (by decide)]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, stack, rfl, by simp [put_apply, stack], rfl⟩

/-- The script and lookup data are readable and separate from the
parser frame and the nested spill. The write barrier has a live word. -/
structure Readable (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop where
  /-- The ordinary parser frame is accessible. -/
  layout : Layout p sp
  /-- The nested call reads its stack guard. -/
  guard : DataAccess p.readable (g + 16) 8
  /-- Initialization leaves the guard untouched. -/
  guardFrame : DisjointRead sp 248 (g + 16) 8
  /-- The guard survives the nested return spill. -/
  guardSpill : Apart (Next.frame sp) (g + 16) 8
  /-- Both frames are separated from the script bytes and tables. -/
  tables : OutsideTables sp 248 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The nested spill also misses all table bytes. -/
  spill : OutsideTables (Next.frame sp) 8 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The receiver cannot overlap any instruction byte of Next. -/
  separate : DisjointRead (sp + 112) 88 btcdRV64NextBase btcdRV64Next.size
  /-- The runtime write barrier flag is readable. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- The parser frame cannot modify that flag. -/
  flag : DisjointRead sp 248 btcdRV64Barrier 4
  /-- The nested spill cannot modify the flag. -/
  flagSpill : Apart (Next.frame sp) btcdRV64Barrier 4
  /-- Each in-range byte selects a readable opcode width. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

/-- The parser has reached the next call with a clean error interface
and the receiver represents the specified cursor. -/
def AtNext (sp ra g data : Word) (bytes : List UInt8) (pos : Nat) (s : State) : Prop :=
  s.pc = btcdRV64NextBase ∧ s.regs 1 = btcdRV64CheckScriptParsesBase + 298 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = sp + 112 ∧
  Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses s.mem ∧
  Mapped btcdRV64NextBase btcdRV64Next s.mem ∧
  (readLE s.mem (g + 16) 8).toNat < sp.toNat ∧ readLE s.mem sp 8 = ra ∧
  readLE s.mem btcdRV64Barrier 4 = 0 ∧
  LiveTables s.mem btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase ∧
  ScriptView s.mem (sp + 112) data bytes pos ∧
  readLE s.mem (sp + 184) 8 = 0 ∧ readLE s.mem (sp + 192) 8 = 0

/-- A width-one token advances the cursor by one and restores the
loop invariant at the next call. -/
theorem consume {s : State} (access : Readable p sp g data bytes)
    (ready : AtNext sp ra g data bytes pos s) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (one : OpcodeTable.width bytes[pos] = 1) :
    CheckedArrives p s (fun t =>
      AtNext sp ra g data bytes (pos + 1) t ∧ Stable sp s.mem t.mem) := by
  obtain ⟨pc, r, m⟩ := s
  obtain ⟨atPC, link, top, thread, tok, parser, next, room, saved, disabled, live, view,
    itab, payload⟩ := ready
  dsimp only at atPC link top thread tok parser next room saved disabled live view itab payload
  subst pc
  have h := access.layout
  have entry := h.entry top tok (by rw [thread]; exact access.guard)
  have clear : readLE m (r 10 + 72) 8 = 0 := by
    rw [tok, BitVec.add_assoc]
    exact itab
  obtain ⟨before, ⟨pc, rs, out⟩, path, _, last, addr, _, rsp, gEq, yes, mem, result⟩ :=
    Next.checked_one r m data bytes pos lt bound entry (access.lookup pos lt)
      (by rw [tok]; exact h.write.field 112 88 (by decide)) access.barrier next
      (by rwa [thread, top]) (by rw [top]; exact h.away)
      (by rw [top, tok]; exact (below sp).field 112 88 (by decide))
      (by rw [link]; decide +kernel) (by rwa [tok]) live
      (by rw [top]; exact access.spill) (by rw [tok]; exact access.tables.field 112 88 (by decide))
      (by rw [tok]; exact access.separate) clear
      (by rw [tok]; exact access.flag.storeField 112 88 (by decide))
      (by rw [top]; exact access.flagSpill) disabled one
  dsimp only at addr rsp gEq yes mem result
  rw [link] at addr
  subst pc
  have run := path.tail last
  have kept := stable_one top tok mem
  have mapped := CheckedTrace.mapped run parser h.parser.2
  have again := CheckedTrace.mapped run next h.next.2
  obtain ⟨t, trace, dest, back, stack, gBack, receiver, heap⟩ :=
    repeatCall mapped h.parser (rsp.trans top) yes
  refine ⟨t, run.trans trace, ⟨dest, back, stack, gBack.trans (gEq.trans thread), receiver,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals rw [heap]
  · exact mapped
  · exact again
  · rw [kept _ _ access.guardSpill (access.guardFrame.storeField 112 88 (by decide))]
    exact room
  · have slot : DisjointRead (sp + 112) 88 sp 8 := by
      simpa using (show DisjointRead (sp + 112) 88 (sp + 0) 8 from
        DisjointRead.atOffsets _ (by decide))
    exact (kept _ _ (fun j hj => below sp j (by omega)) slot).trans saved
  · exact (kept _ _ access.flagSpill (access.flag.storeField 112 88 (by decide))).trans disabled
  · exact result.2.2.1
  · rw [← tok]
    exact result.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, clean⟩ := result
    rw [tok, BitVec.add_assoc] at clean
    exact clean
  · exact error_data top tok mem payload
  · exact kept

end BtcLean.Impl.ISA.RV64.Parse

import BtcLean.Impl.ISA.X86.VerifyStackSaved
import BtcLean.Impl.ISA.X86.VerifyStackUnlock

/-!
  # The verifier's frame around the x86-64 stack copy

  Both branches after the first interpreter call reach the same continuation.
  The original stack, the caller's arguments and the images survive either.

  Checked claims:
  * Every item of the original stack is a legal source for the copy loop.
  * The copy loop and the header's installation keep the verifier's inputs.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized)
open Core.SequencePool (headers headers_nat)
open VerifyWitness (low)
open KeyHash (flagMemory flagRegisters)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk : List UInt8} {tokens : List Script.Token}
  {capacity n : Nat} {items : Items} {m heap : Memory} {empty : Bool} {t u : State}

/-- The verifier preserves these fields from the first return through the
second interpreter call. -/
structure Retained (flags : Script.Flags) (capacity : Nat) (items : Items) (m : Memory)
    (u : State) : Prop where
  /-- The original caller and saved arguments survive. -/
  args : Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee (flagRegisters flags) m u
  /-- The active vector still owns exactly the unlocking payloads. -/
  main : MainStack permissions live u.mem sp (headers capacity) capacity items
  /-- Protected caller reads and linked images agree with the entry memory. -/
  frame : LockFrame permissions live low sp (registers 9) m u.mem
  /-- The service counter and bulk-copy import are unchanged. -/
  supply : Supply u.mem items.length
  /-- The saved selector records exactly the original bit. -/
  bit : (readLE u.mem (sp + 1896#64) 4).truncate 32 = if flags.p2sh then 1 else 0
  /-- With P2SH the verifier owns a copy, and otherwise three zero words. -/
  copy : if flags.p2sh then SavedStack u.mem items else Output.Header u.mem (sp + 2016) 0 0 0

/-- The return of the first interpreter call supplies every item to the copy
loop. -/
theorem Pushed.sources (h : Pushed flags sig pk tokens capacity items m empty t)
    (sized : Sized items) (few : items.length ≤ 1000) :
    Sources t.mem (headers capacity) items := by
  intro j hj
  have member : (items[j].1, items[j].2) ∈ items := List.getElem_mem hj
  obtain ⟨pos, bound⟩ := sized _ member
  dsimp only at pos bound
  have base := headers_nat h.few
  have fits := h.main.fits
  have place : (headers capacity + word (24 * j)).toNat = 0x4200000 + 32 * capacity + 24 * j := by
    have := h.few
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, base]
    omega
  have full := List.ne_nil_of_length_pos pos
  refine ⟨by rw [InPool, place]; have := h.few; omega, bound, fun _ => ?_,
    fun nil => absurd nil full, h.main.storage.1 j hj⟩
  have own := h.main.storage.2.1
  have hi := h.earlier items[j].1 (by simpa using (own.span member).2 0 pos)
  have lo : ¬live items[j].1 := fun old =>
    (own.fresh member).1.2.2.2 0 pos (by simpa using old)
  unfold live at lo
  unfold InPool
  omega

/-- The saved region and the headers of the copy are outside this set. -/
theorem Within.preserved (h : Within m heap 0 n) (limit : n ≤ 1000) :
    Heap.Preserved (occupied backup) sp 1920 m heap := by
  intro a k span gap
  refine h a k (span.mono fun x hx => hx.imp_left fun lt => ?_)
    (gap.storeField 1864 8 (by decide)) fun j _ hj => ?_
  · have eq := area_toNat (i := 0) (by decide)
    change x.toNat < 0x4300000 at lt
    omega
  exact ((arrayFresh (n := 1000) le_rfl).apart span).storeField (24 * j) 24 (by omega)

/-- The saved arguments live above the spills, outside the new header. -/
private theorem fixed (preserve : Heap.Preserved (occupied backup) sp 1920 m heap)
    {out : Memory} (writes : Framed heap out (sp + 2016) 24)
    (off : Word) (k : Nat) (lo : 1920 ≤ off.toNat) (hi : off.toNat + k ≤ 2632)
    (gap : off.toNat + k ≤ 2016 ∨ 2040 ≤ off.toNat) :
    readLE out (sp + off) k = readLE m (sp + off) k := by
  have liveAt : Span live sp 2632 := held (by decide)
  have here : Span live (sp + off) k := by simpa using liveAt.field off.toNat k hi
  refine (writes _ _ ?_).trans (preserve _ _
    (here.mono fun _ h => .inl (lt_of_lt_of_le h (by decide))) ?_)
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 24 ≤ (2 ^ 64 - 2016 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  intro i bound
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A return through either branch retains the original stack and all inputs
required for the next interpreter call. -/
theorem restored (h : Pushed flags sig pk tokens capacity items m empty t)
    (preserve : Heap.Preserved (occupied backup) sp 1920 t.mem heap)
    (writes : Framed heap u.mem (sp + 2016) 24)
    (tls : u.fsBase = 0x6000) (regs : Live sp (registers 9) u.regs) :
    Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee (flagRegisters flags)
      (flagMemory m empty sig pk) u ∧
    MainStack permissions live u.mem sp (headers capacity) capacity items ∧
    LockFrame permissions live low sp (registers 9) (flagMemory m empty sig pk) u.mem := by
  have liveIn : ∀ {a k}, Span live a k → Span (occupied backup) a k := fun s =>
    s.mono fun _ h => .inl (lt_of_lt_of_le h (by decide))
  have prior : Heap.Preserved live sp 2632 t.mem u.mem := fun _ _ area gap =>
    (writes _ _ (gap.storeField 2016 24 (by decide))).trans
      (preserve _ _ (liveIn area) (stackPrefix gap (by decide)))
  have keep : ∀ a k, Protected live low sp (registers 9) a k →
      readLE u.mem a k = readLE (flagMemory m empty sig pk) a k :=
    fun _ _ safe => (prior _ _ safe.1 safe.2.2.1).trans (h.frame.1 _ _ safe)
  obtain ⟨_, _, saved, inputs, selected, main, _⟩ := h.args
  refine ⟨⟨tls, regs.2.2, ?_, ?_, ?_, ?_, keep⟩, ?_, keep, ?_⟩
  · simp (disch := decide) only [Saved, fixed preserve writes]
    exact saved
  · simp (disch := decide) only [Inputs, fixed preserve writes]
    exact inputs
  · rw [fixed preserve writes _ _ (by decide) (by decide) (by decide)]
    exact selected
  · rw [fixed preserve writes _ _ (by decide) (by decide) (by decide)]
    exact main
  · have caller : Span live sp 2632 := held (by decide)
    have header := h.main.header.after (out := u.mem) fun i hi => by
      have out := writes _ _ ((separate (by decide) (by decide) (by decide) :
        DisjointRead (sp + 2016) 24 (sp + 1984#64) 24).field i 8 hi)
      exact out.trans (preserve _ _
        ((liveIn (held (by decide) : Span live (sp + 1984#64) 24)).field i 8 hi)
        ((separate (by decide) (by decide) (by decide) :
          DisjointRead sp 1920 (sp + 1984#64) 24).field i 8 hi))
    obtain ⟨contents, own, alloc⟩ := h.main.storage
    have base := headers_nat h.few
    have most := h.few
    have fits := h.main.fits
    have away : ∀ {a k}, (∀ b j, Span live b j → DisjointRead b j a k) →
        DisjointRead (sp + 2016) 24 a k := fun gap => gap _ _ (held (by decide))
    refine ⟨h.main.nonempty, fits, header, contents.after (StackItems.headersOfReads ?_)
      (own.protectedReads ?_), own, alloc⟩
    · intro i k fit
      have gap := (h.main.apart caller).field i k (by omega)
      have area : Span (occupied backup) (headers capacity) (24 * capacity) := by
        apply RV64.EngineWitness.interval (by omega)
        intro x _ upper
        exact .inl (by change x.toNat < 0x4300000; omega)
      exact (writes _ _ (gap.storeField 2016 24 (by decide))).trans
        (preserve _ _ (area.field i k (by omega)) (stackPrefix gap (by decide)))
    intro a k region gap
    exact (writes _ _ (away gap)).trans (preserve _ _ (region.mono fun x hx => .inl (by
      have := h.earlier x hx
      change x.toNat < 0x4300000
      omega)) (stackPrefix (gap _ _ caller) (by decide)))
  intro a code image ex span
  exact prior.mapped span (Eval.Payload.textAway (writable (by decide) (by decide)) ex)
    (h.frame.2 image ex span)


end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

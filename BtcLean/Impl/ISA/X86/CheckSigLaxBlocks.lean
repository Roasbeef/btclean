import BtcLean.Impl.ISA.X86.CheckSigStorage
import BtcLean.Impl.ISA.X86.EvalPubKeyZeros
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The frame and the calls of the x86-64 lax DER parser

  The parser clears a 64-byte pair and lets the compact parser initialize
  the result. After the headers it calls the compact parser again, with
  the two integers or with zeros after an overflow.

  Checked claims:
  * The prologue saves the caller's registers above the pair.
  * All three calls pass the context, the result pointer and the pair.
  * The epilogue checks the guard and restores the registers.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)
open Eval.PubKey (cleared)

set_option maxRecDepth 65536

/-- The entry of ecdsa_signature_parse_der_lax. -/
abbrev laxRule : Word := coreAMD64ParseDerLaxBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs back guard obj : Word}

/-- The words that the parser's epilogue reads. -/
def laxSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(72, guard), (88, g 3), (96, g 5), (104, g 12), (112, g 13), (120, back)]

/-- The registers of the parser. RBX holds the length, RBP the input, R12
the result and R13 the pair. -/
def laxHeld (g : Nat → Word) (sp n data obj : Word) : Nat → Word
  | 3 => n
  | 5 => data
  | 12 => obj
  | 13 => sp
  | j => g j

/-- The parser reads the context pointer relative to its own code. -/
private theorem slotAddress :
    coreAMD64ParseDerLaxBase + 7981280#64 = coreAMD64SecpContextSlotBase := by decide

/-- The prologue and the first call. -/
theorem laxEnter (linked : Linked p m) (room : StackRoom p 53248 128 0 sp)
    (top : r 4 = sp + 120#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 53248) 53376 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 120#64) 8 = back)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (gap : DisjointRead (sp - BitVec.ofNat 64 53248) 53376 coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨laxRule + 0, r, f, m, fs⟩ (fun t => ∃ low,
      Calling sp fs (laxHeld g sp (r 2) (r 6) (r 7)) (cleared low sp)
        coreAMD64SecpParseCompactBase (laxRule + 83) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = r 7 ∧ t.regs 2 = sp ∧
      Changes (spots sp [(0, 120)]) m (cleared low sp) ∧
      Slots (cleared low sp) sp (laxSaved g guard back)) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  x86_walk linked ex room [top, StackReads.foreign away, StackReads.foreignTop away,
    StackReads.foreign gap, StackReads.foreignTop gap, canary, slot, slotAddress,
    slotRead, tls, true_and, room.vector 0 (by decide), room.vector 16 (by decide),
    room.vector 32 (by decide), room.vector 48 (by decide)]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq]; rfl, ?_, ?_⟩, rfl,
    rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply, laxHeld, kept]
  · unfold cleared
    dsimp only
    spot_changes
  · unfold cleared
    simp only [Slots, laxSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [kept, link]

/-- Both integers fit. The parser passes the filled pair. -/
theorem laxMeasured {site : Word} (linked : Linked p m) (room : StackRoom p 53248 128 0 sp)
    (top : r 4 = sp) (pair : r 13 = sp) (result : r 12 = obj) (fits : r 1 = 0)
    (path : site = laxRule + 848 ∨ site = laxRule + 761)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64SecpParseCompactBase (laxRule + 782) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = obj ∧ t.regs 2 = sp) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  rcases path with rfl | rfl
  · x86_walk linked ex room [top, pair, result, fits, slot, slotAddress, slotRead, true_and]
    simp (config := { decide := true }) only [↓reduceIte]
    x86_walk linked ex room [top, pair, result]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · rw [linkSlot_eq]
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
  · x86_walk linked ex room [top, pair, result, slot, slotAddress, slotRead, true_and]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · rw [linkSlot_eq]
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]

/-- An integer is too large. The parser passes zeros instead. -/
theorem laxReset {site : Word} (linked : Linked p m) (room : StackRoom p 53248 128 0 sp)
    (top : r 4 = sp) (pair : r 13 = sp) (result : r 12 = obj)
    (path : site = laxRule + 367 ∨ (site = laxRule + 848 ∧ r 1 = 1) ∨
      (site = laxRule + 782 ∧ (r 0).truncate 32 = 0))
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t =>
      Calling sp fs r (cleared m sp) coreAMD64SecpParseCompactBase (laxRule + 408) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = obj ∧ t.regs 2 = sp) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  rcases path with rfl | ⟨rfl, over⟩ | ⟨rfl, over⟩
  · x86_walk linked ex room [top, pair, result, slot, slotAddress, slotRead, true_and,
      room.vector 0 (by decide), room.vector 16 (by decide), room.vector 32 (by decide),
      room.vector 48 (by decide)]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
  · x86_walk linked ex room [over, slot, slotAddress, slotRead, true_and]
    simp (config := { decide := true }) only [↓reduceIte]
    x86_walk linked ex room [top, pair, result, room.vector 0 (by decide),
      room.vector 16 (by decide), room.vector 32 (by decide), room.vector 48 (by decide)]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
  · x86_walk linked ex room [over]
    simp (config := { decide := true }) only [↓reduceIte]
    x86_walk linked ex room [top, pair, result, slot, slotAddress, slotRead, true_and,
      room.vector 0 (by decide), room.vector 16 (by decide), room.vector 32 (by decide),
      room.vector 48 (by decide)]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]

/-- The parser reports success after either call. -/
theorem laxFinish {site : Word} (linked : Linked p m)
    (path : site = laxRule + 408 ∨ (site = laxRule + 782 ∧ (r 0).truncate 32 = 1)) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t => t.pc = laxRule + 416 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.regs 0 = 1) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  rcases path with rfl | ⟨rfl, good⟩
  · x86_block linked 416
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      rfl⟩
  · x86_steps 1 linked ex linked [good]
    simp (config := { decide := true }) only [↓reduceIte]
    x86_block linked 416
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      rfl⟩

/-- The epilogue. -/
theorem laxLeave (linked : Linked p m) (room : StackRoom p 53248 128 0 sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : Slots m sp (laxSaved g guard back)) (user : back.toNat < 2 ^ 47)
    (kept : r 14 = g 14 ∧ r 15 = g 15) :
    CheckedArrives p ⟨laxRule + 416, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 128#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, laxSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s72, s88, s96, s104, s112, s120, -⟩ := saved
  x86_steps 1 linked ex room [top, s72, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s88, s96, s104, s112, s120,
    calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, user, trivial, trivial, ?_⟩
  simp [kept]

end BtcLean.Impl.ISA.X86.CheckSig

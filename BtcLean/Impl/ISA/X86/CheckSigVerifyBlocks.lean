import BtcLean.Impl.ISA.X86.CheckSigLaxBlocks
import BtcLean.Impl.ISA.X86.SecpService

/-!
  # The blocks of x86-64 CPubKey::Verify

  The function parses the key and the signature, normalizes the pair and
  verifies it. Each call is followed by a test of its status.

  Checked claims:
  * The prologue passes the key with the size of its first byte.
  * Each later block passes the context and the objects on the stack.
  * The epilogue checks the guard and restores the registers.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The entry of CPubKey::Verify. -/
abbrev verifyRule : Word := coreAMD64PubKeyVerifyBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs back guard vec first last : Word}

/-- The words that the epilogue reads. -/
def verifySaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(136, guard), (144, g 3), (152, g 5), (160, g 12), (168, back)]

/-- The registers of the function. RBX holds the signature vector and
later the pair. RBP holds the digest and R12 the parsed key. -/
def verifyHeld (g : Nat → Word) (sp digest work : Word) : Nat → Word
  | 3 => work
  | 5 => digest
  | 12 => sp
  | j => g j

/-- The context pointer relative to the code. -/
private theorem slotAddress :
    coreAMD64PubKeyVerifyBase + 7978128#64 = coreAMD64SecpContextSlotBase := by decide

/-- The first bytes of a key of each size. -/
def KeyTag (tag : Word) (n : Word) : Prop :=
  (tag = 2 ∧ n = 33 ∨ tag = 3 ∧ n = 33) ∨ tag = 4 ∧ n = 65 ∨ tag = 6 ∧ n = 65 ∨ tag = 7 ∧ n = 65

/-- The prologue and the call of the key parser. -/
theorem verifyEnter {n : Word} (linked : Linked p m) (room : StackRoom p 57344 176 0 sp)
    (top : r 4 = sp + 168#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 57344) 57520 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 168#64) 8 = back)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (gap : DisjointRead (sp - BitVec.ofNat 64 57344) 57520 coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase)
    (byte : UserSpan p.readable (r 7) 1)
    (byteGap : DisjointRead (sp - BitVec.ofNat 64 57344) 57520 (r 7) 1)
    (tag : KeyTag (readLE m (r 7) 1) n) :
    CheckedArrives p ⟨verifyRule + 0, r, f, m, fs⟩ (fun t => ∃ low,
      Calling sp fs (verifyHeld g sp (r 6) (r 2)) low coreAMD64SecpPubKeyParseBase
        (verifyRule + 138) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = sp ∧ t.regs 2 = r 7 ∧ t.regs 1 = n ∧
      Changes (spots sp [(136, 32)]) m low ∧ Slots low sp (verifySaved g guard back)) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  have k13 := kept 13 (by decide)
  have k14 := kept 14 (by decide)
  have k15 := kept 15 (by decide)
  rcases tag with (⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  all_goals
    x86_walk linked ex room [top, StackReads.foreign away, StackReads.foreignTop away,
      StackReads.foreign gap, StackReads.foreignTop gap, StackReads.foreign byteGap,
      StackReads.foreignTop byteGap, canary, slot, slotAddress, slotRead, tls, true_and, c, byte]
    simp (config := { decide := true }) only [↓reduceIte]
    x86_walk linked ex room [top, StackReads.foreign gap, slot, slotAddress, slotRead, true_and]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl,
      rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, verifyHeld, k13, k14, k15]
    · spot_changes
    · simp only [Slots, verifySaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat]
      refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [kept, link]

/-- The key is good. The parser gets the signature of the vector. -/
theorem verifyKey (linked : Linked p m) (room : StackRoom p 57344 176 0 sp)
    (top : r 4 = sp) (good : (r 0).truncate 32 = 1) (ptr : r 3 = vec)
    (vecRead : UserSpan p.readable vec 16) (one : readLE m vec 8 = first)
    (two : readLE m (vec + 8#64) 8 = last) :
    CheckedArrives p ⟨verifyRule + 138, r, f, m, fs⟩ (fun t =>
      Calling sp fs (fun j => if j = 3 then sp + 64#64 else r j) m laxRule (verifyRule + 165) t ∧
      t.regs 7 = sp + 64#64 ∧ t.regs 6 = first ∧ t.regs 2 = last - first) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  have vecRead0 : UserSpan p.readable vec 8 := by simpa using vecRead.field 0 8 (by decide)
  have vecRead8 : UserSpan p.readable (vec + 8#64) 8 := vecRead.field 8 8 (by decide)
  x86_walk linked ex room [good]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk linked ex room [top, ptr, vecRead0, vecRead8, one, two, true_and]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]

/-- The parsed pair is normalized in place. -/
theorem verifyNormalize (linked : Linked p m) (room : StackRoom p 57344 176 0 sp)
    (top : r 4 = sp) (good : (r 0).truncate 32 = 1) (ptr : r 3 = sp + 64#64)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨verifyRule + 165, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64SecpSignatureNormalizeBase (verifyRule + 187) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = sp + 64#64 ∧ t.regs 2 = sp + 64#64) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  x86_walk linked ex room [good]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk linked ex room [top, ptr, slot, slotAddress, slotRead, true_and]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]

/-- The key, the pair and the digest go to the verifier. -/
theorem verifyPair (linked : Linked p m) (room : StackRoom p 57344 176 0 sp)
    (top : r 4 = sp) (ptr : r 3 = sp + 64#64)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨verifyRule + 187, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64SecpVerifyBase (verifyRule + 208) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = sp + 64#64 ∧ t.regs 2 = r 5 ∧
      t.regs 1 = r 12) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  x86_walk linked ex room [top, ptr, slot, slotAddress, slotRead, true_and]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl,
    rfl⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]

/-- A failed parser or the verifier decides the result. -/
theorem verifyBit {site : Word} {ok : Bool} (linked : Linked p m)
    (path : site = verifyRule + 208 ∧ (r 0).truncate 32 = (if ok then (1 : BitVec 32) else 0) ∨
      (site = verifyRule + 138 ∨ site = verifyRule + 165) ∧ (r 0).truncate 32 = 0 ∧ ok = false) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t => t.pc = verifyRule + 69 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      (t.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0)) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  rcases path with ⟨rfl, bit⟩ | ⟨rfl | rfl, bad, rfl⟩
  · x86_block linked 69
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      by cases ok <;> simp [put_apply, bit]⟩
  · x86_steps 1 linked ex linked [bad]
    simp (config := { decide := true }) only [↓reduceIte]
    x86_block linked 69
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      rfl⟩
  · x86_steps 1 linked ex linked [bad]
    simp (config := { decide := true }) only [↓reduceIte]
    x86_block linked 69
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      rfl⟩

/-- The epilogue. -/
theorem verifyLeave (linked : Linked p m) (room : StackRoom p 57344 176 0 sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : Slots m sp (verifySaved g guard back)) (user : back.toNat < 2 ^ 47)
    (kept : r 13 = g 13 ∧ r 14 = g 14 ∧ r 15 = g 15) :
    CheckedArrives p ⟨verifyRule + 69, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 176#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, verifySaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s136, s144, s152, s160, s168, -⟩ := saved
  x86_steps 1 linked ex room [top, s136, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s144, s152, s160, s168,
    calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    user, trivial, trivial, ?_⟩
  simp [kept]

end BtcLean.Impl.ISA.X86.CheckSig

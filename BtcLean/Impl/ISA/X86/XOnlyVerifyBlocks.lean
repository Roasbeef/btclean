import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic
import BtcLean.Impl.ISA.X86.XOnlyCall

/-!
  # The code blocks of x86-64 XOnlyPubKey::VerifySchnorr

  The method parses the key into a local object and passes that object to
  the BIP340 verifier. Each call is followed by a test of its result.

  Checked claims:
  * The prologue calls the parser with the key and the local object.
  * After a good parse the verifier gets the signature, the message and
    the object. After a bad one the result is false.
  * With the saved slots and the guard intact, control returns to the
    caller's link with the callee-saved registers restored.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of XOnlyPubKey::VerifySchnorr. -/
abbrev verifyBase : Word := coreAMD64XOnlyVerifySchnorrBase

/-- The method is mapped and executable. -/
abbrev VerifyText (p : Permissions) (m : Memory) : Prop :=
  Mapped verifyBase coreAMD64XOnlyVerifySchnorr m ∧
    UserSpan p.executable verifyBase coreAMD64XOnlyVerifySchnorr.size

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs back guard : Word}

/-- The words that the epilogue reads. -/
def verifySaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(72, guard), (80, g 3), (88, g 5), (96, g 12), (104, back)]

/-- The registers of the method. RBX holds the object, RBP the message and
R12 the signature. -/
def verifyHeld (g : Nat → Word) (sp msg sig : Word) : Nat → Word
  | 3 => sp
  | 5 => msg
  | 12 => sig
  | j => g j

/-- The context pointer relative to the code. -/
private theorem slotAddress :
    coreAMD64XOnlyVerifySchnorrBase + 7979232#64 = coreAMD64SecpContextSlotBase := by decide

/-- The prologue and the call of the key parser. -/
theorem verifyEnter (text : VerifyText p m) (room : Room p sp 104 8)
    (top : r 4 = sp + 104#64) (kept : ∀ j ∈ calleeSaved, r j = g j) (len : r 1 = 64)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 49160) 49264 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 104#64) 8 = back)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (gap : DisjointRead (sp - BitVec.ofNat 64 49160) 49264 coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨verifyBase, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (verifyHeld g sp (r 6) (r 2)) heap coreAMD64SecpXOnlyParseBase
        (verifyBase + 61) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = sp ∧ t.regs 2 = r 7 ∧
      Changes (spots sp [(72, 32)]) m heap ∧ Slots heap sp (verifySaved g guard back)) := by
  obtain ⟨code, ex⟩ := text
  have k13 := kept 13 (by decide)
  have k14 := kept 14 (by decide)
  have k15 := kept 15 (by decide)
  x86_walk code ex room [top, StackReads.foreign away, StackReads.foreignTop away,
    StackReads.foreign gap, StackReads.foreignTop gap, canary, slot, slotAddress, slotRead, tls,
    true_and, len]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk code ex room [top, StackReads.foreign gap, slot, slotAddress, slotRead, true_and]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl,
    rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply, verifyHeld, k13, k14, k15]
  · spot_changes
  · simp only [Slots, verifySaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat]
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [kept, link]

/-- After a good parse the verifier is called. -/
theorem verifyCall (text : VerifyText p m) (room : Room p sp 104 8)
    (top : r 4 = sp) (good : (r 0).truncate 32 = 1) (obj : r 3 = sp)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨verifyBase + 61, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64SecpSchnorrVerifyBase (verifyBase + 95) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = r 12 ∧ t.regs 2 = r 5 ∧
      t.regs 1 = 32 ∧ t.regs 8 = sp) := by
  obtain ⟨code, ex⟩ := text
  x86_walk code ex room [good]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk code ex room [top, obj, slot, slotAddress, slotRead, true_and]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl,
    rfl, rfl⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]

/-- A failed parser or the verifier decides the result. -/
theorem verifyBit {site : Word} {ok : Bool} (text : VerifyText p m)
    (path : site = verifyBase + 95 ∧ (r 0).truncate 32 = (if ok then (1 : BitVec 32) else 0) ∨
      site = verifyBase + 61 ∧ (r 0).truncate 32 = 0 ∧ ok = false) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t => t.pc = verifyBase + 100 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      (t.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0)) := by
  obtain ⟨code, ex⟩ := text
  rcases path with ⟨rfl, bit⟩ | ⟨rfl, bad, rfl⟩
  · x86_block code 100
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      by cases ok <;> simp [put_apply, bit]⟩
  · x86_steps 1 code ex code [bad]
    simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      rfl⟩

/-- The epilogue. -/
theorem verifyLeave (text : VerifyText p m) (room : Room p sp 104 8) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : Slots m sp (verifySaved g guard back)) (user : back.toNat < 2 ^ 47)
    (kept : r 13 = g 13 ∧ r 14 = g 14 ∧ r 15 = g 15) :
    CheckedArrives p ⟨verifyBase + 100, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 112#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  obtain ⟨code, ex⟩ := text
  simp only [Slots, verifySaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s72, s80, s88, s96, s104, -⟩ := saved
  x86_steps 1 code ex room [top, s72, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s80, s88, s96, s104,
    calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    user, trivial, trivial, ?_⟩
  simp [kept]

end BtcLean.Impl.ISA.X86.XOnly

import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic
import BtcLean.Impl.ISA.X86.XOnlyCall

/-!
  # The blocks of x86-64 XOnlyPubKey::CheckTapTweak

  Checked claims:
  * The prologue passes the internal key to the parser of libsecp256k1.
  * After a good parse the key and the root are passed to
    ComputeTapTweakHash, and its result to the tweak check.
  * A failed parse gives false. Otherwise the result is the one of the tweak
    check.
  * With the guard and the slots intact, control returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of XOnlyPubKey::CheckTapTweak. -/
abbrev here : Word := coreAMD64XOnlyCheckTapTweakBase

/-- The method is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64XOnlyCheckTapTweak m ∧
    UserSpan p.executable here coreAMD64XOnlyCheckTapTweak.size

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs back guard key root out : Word}

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(104, guard), (120, g 3), (128, g 5), (136, g 12), (144, g 13), (152, g 14), (160, g 15),
    (168, back)]

/-- The registers of the method. RBX holds the internal key, RBP the parity,
R12 the output key, R13 the object and R14 the root. -/
def live (g : Nat → Word) (sp : Word) : Nat → Word
  | 3 => g 6
  | 5 => ((g 1).truncate 32).zeroExtend 64
  | 12 => g 7
  | 13 => sp + 32#64
  | 14 => g 2
  | j => g j

/-- The context pointer relative to the code. -/
private theorem slotAddress : here + 7978656#64 = coreAMD64SecpContextSlotBase := by decide

/-- The prologue and the call of the key parser. -/
theorem parseSite (text : Text p m) (room : XOnly.Room p sp 168 8) (top : r 4 = sp + 168#64)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 49160) 49328 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 168#64) 8 = back)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (gap : DisjointRead (sp - BitVec.ofNat 64 49160) 49328 coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (live r sp) heap coreAMD64SecpXOnlyParseBase (here + 68) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = sp + 32#64 ∧ t.regs 2 = r 6 ∧
      Changes (spots sp [(104, 64)]) m heap ∧ Slots heap sp (saved r guard back)) := by
  obtain ⟨code, ex⟩ := text
  x86_walk code ex room [top, StackReads.foreign away, StackReads.foreignTop away,
    StackReads.foreign gap, StackReads.foreignTop gap, canary, slot, slotAddress, slotRead, tls,
    true_and]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl,
    rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply, live]
  · spot_changes
  · simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [top, link]

/-- After a good parse the tweak is computed for the key and the root. -/
theorem hashSite (text : Text p m) (room : XOnly.Room p sp 168 8) (top : r 4 = sp)
    (good : (r 0).truncate 32 = 1) :
    CheckedArrives p ⟨here + 68, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 15 sp) m coreAMD64ComputeTapTweakHashBase (here + 93) t ∧
      t.regs 7 = sp ∧ t.regs 6 = r 3 ∧ t.regs 2 = r 14) := by
  obtain ⟨code, ex⟩ := text
  x86_steps 1 code ex code [good]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk code ex room [top]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]

/-- The tweak, the object, the output key and its parity are passed to
libsecp256k1. -/
theorem tweakSite (text : Text p m) (room : XOnly.Room p sp 168 8) (top : r 4 = sp)
    (slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨here + 93, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64SecpXOnlyTweakCheckBase (here + 118) t ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = r 12 ∧
      t.regs 2 = ((r 5).truncate 8).zeroExtend 64 ∧ t.regs 1 = r 13 ∧ t.regs 8 = r 15) := by
  obtain ⟨code, ex⟩ := text
  x86_walk code ex room [top, slot, slotAddress, slotRead, true_and]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, ?_,
    rfl, rfl⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]
  · simp [put_apply]

/-- A failed parser or the tweak check decides the result. -/
theorem bit {site : Word} {ok : Bool} (text : Text p m)
    (path : site = here + 118 ∧ (r 0).truncate 32 = (if ok then (1 : BitVec 32) else 0) ∨
      site = here + 68 ∧ (r 0).truncate 32 = 0 ∧ ok = false) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t => t.pc = here + 123 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      (t.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0)) := by
  obtain ⟨code, ex⟩ := text
  rcases path with ⟨rfl, bit⟩ | ⟨rfl, bad, rfl⟩
  · x86_block code 123
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl,
      by simp [calleeSaved, put_apply], ?_⟩
    simp only [put_apply, ↓reduceIte, bit]
    generalize r 0 = x
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      bv_decide
    · simp only [↓reduceIte]
      bv_decide
  · x86_steps 1 code ex code [bad]
    simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      rfl⟩

/-- The epilogue. -/
theorem leave (text : Text p m) (room : XOnly.Room p sp 168 8) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (held : Slots m sp (saved g guard back)) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 123, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 176#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  obtain ⟨code, ex⟩ := text
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at held
  obtain ⟨s104, s120, s128, s136, s144, s152, s160, s168, -⟩ := held
  x86_steps 1 code ex room [top, s104, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s120, s128, s136, s144, s152, s160,
    s168, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.CoreTapCheck

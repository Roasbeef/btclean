import BtcLean.Impl.ISA.X86.BuildWitnessLayout

/-!
  # The x86-64 buildWitnessProgram prologue

  The helper spills both script slices, the receiver and the
  witness presence byte. It then calls IsWitnessProgram on the
  locking slice.

  Checked claims:
  * The call supplies the exact locking pointer, length and
    capacity, preserving both saved words and the witness byte.
  * Both script slices stay in the argument slots.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {bytes : List UInt8}
  {sp vm data bp g fs : Word} {s t : State} {protect : Word → Prop}
  {respond : State → Option State}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- Any write permitted by this frame misses every executable byte. -/
theorem textAway {a : Word} {n : Nat} (write : UserSpan p.writable sp 161)
    (text : UserSpan p.executable a n) : DisjointRead sp 161 a n := by
  intro i hi
  by_contra! inside
  have bad := (write.2 _ inside).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm sp, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi).2 bad

/-- Reuse the mapped method after a checked store to its frame. -/
theorem continueWrite {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (safe : DisjointRead sp 161 btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (framed : Framed m heap sp 161)
    (run : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram heap →
      Framed m heap sp 161 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (framed.mapped safe mapped) framed

private theorem stored {v : Word} {b : BitVec 8} (h : v.truncate 8 = b) (m : Memory) (a : Word) :
    readLE (storeLE 1 m a v) a 1 = b.zeroExtend 64 := by
  rw [BtcLean.Impl.Btcd.RiscV.readByte]
  simp [storeLE, h]

/-- The nested recognizer gets the locking script slice. The receiver,
witness byte and the two helper return slots are present on the stack. -/
def ToCheckWith (b : BitVec 8) (m : Memory) (sp fs : Word) (r : Nat → Word) (s : State) : Prop :=
  s.pc = btcdAMD64IsWitnessProgramBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 88 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
  s.regs 0 = r 6 ∧ s.regs 3 = r 8 ∧ s.regs 1 = r 9 ∧ Framed m s.mem sp 161 ∧
  readLE s.mem sp 8 = btcdAMD64BuildWitnessProgramBase + 84 ∧
  readLE s.mem (sp + 88) 8 = r 5 ∧ readLE s.mem (sp + 96) 8 = readLE m (sp + 96) 8 ∧
  readLE s.mem (sp + 104) 8 = r 0 ∧ readLE s.mem (sp + 160) 1 = b.zeroExtend 64

/-- The prologue keeps both script slices in the argument slots of its caller. -/
def ScriptSlots (m : Memory) (sp : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 112) 8 = r 3 ∧ readLE m (sp + 120) 8 = r 1 ∧ readLE m (sp + 128) 8 = r 7 ∧
  readLE m (sp + 136) 8 = r 6 ∧ readLE m (sp + 144) 8 = r 8 ∧ readLE m (sp + 152) 8 = r 9

/-- For either witness presence byte the linked prologue saves the
byte and both script slices, and calls IsWitnessProgram with the
locking slice intact. -/
theorem callCheckSlots {b : BitVec 8}
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (write : UserSpan p.writable sp 161) (stack : r 4 = sp + 96)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 96).toNat)
    (witness : (r 10).truncate 8 = b) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase, r, f, m, fs⟩ (fun s =>
      ToCheckWith b m sp fs r s ∧ ScriptSlots s.mem sp r) := by
  have safe := textAway write ex
  have initial : Framed m m sp 161 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (Execute.above room)]
  x86_block mapped
  iterate 9
    simp (config := { failIfUnchanged := false }) only [zeroAdd, stack, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    apply continueWrite mapped safe
    · exact Framed.write (by decide) (by assumption)
    intro image framed
    x86_block image
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply continueWrite mapped safe
  · exact Framed.write (by decide) (by assumption)
  intro image framed
  refine ⟨by change btcdAMD64IsWitnessProgramBase.toNat < 2 ^ 47; decide,
    _, .refl, ⟨rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, framed, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [BitVec.add_zero]
    exact Scan.read_eight ..
  all_goals
    dsimp only
    simp (disch := decide) only [ScriptSlots, BitVec.ofNat_eq_ofNat, DisjointRead.read_field,
      Scan.read_eight, stored witness, and_self]

/-- For either witness presence byte the linked prologue saves the
byte and calls IsWitnessProgram with the locking slice intact. -/
theorem callCheckWith {b : BitVec 8}
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (write : UserSpan p.writable sp 161) (stack : r 4 = sp + 96)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 96).toNat)
    (witness : (r 10).truncate 8 = b) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase, r, f, m, fs⟩ (ToCheckWith b m sp fs r) :=
  let ⟨s, t, run, call, _⟩ := callCheckSlots mapped ex write stack guard room witness
  ⟨s, t, run, call⟩

/-- When the witness is nonempty, the saved presence byte is one. -/
def ToCheck (m : Memory) (sp fs : Word) (r : Nat → Word) (s : State) : Prop :=
  ToCheckWith 1 m sp fs r s

/-- With a nonempty witness and enough room on the stack, the linked
prologue calls IsWitnessProgram with the locking slice intact. -/
theorem callCheck (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (write : UserSpan p.writable sp 161) (stack : r 4 = sp + 96)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 96).toNat)
    (witness : (r 10).truncate 8 = 1) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase, r, f, m, fs⟩ (ToCheck m sp fs r) :=
  callCheckWith mapped ex write stack guard room witness

end BtcLean.Impl.ISA.X86.BuildWitness

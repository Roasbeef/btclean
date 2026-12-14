import BtcLean.Impl.ISA.X86.BuildWitnessLayout
import BtcLean.Impl.ISA.X86.EngineWitnessReady
import BtcLean.Impl.ISA.X86.EngineParseInput

/-!
  # Reusing the x86-64 parser and constructor frames for witness checks

  buildWitnessProgram uses 96 bytes below its incoming link and
  65 bytes starting at the link. Those ranges lie within the old
  parser and constructor frames. The conversion needs the helper's
  incoming link and saved RBP in addition to the original live set.

  Checked claims:
  * A read clear of both earlier frames misses the witness frame.
  * Parser and constructor permissions suffice for every helper slot.
  * The mapped helpers, selected locking bytes, unmodified guard
    and engine allocation supply the helper's entry conditions.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded withObject)
open BtcLean.Impl.ISA.X86.BuildWitness (frame)

set_option maxRecDepth 32768

variable {p : Permissions} {live allow : Word → Prop} {m heap model : Memory} {r : Nat → Word}
  {sp vm pair script len cap a : Word} {n : Nat} {bytes : List UInt8}

/-- The three executable helpers and error table survive the allocations. -/
structure WitnessImage (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word) : Prop where
  /-- The constructor calls its linked witness method. -/
  build : Loaded live sp m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
    (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
  /-- The method calls the witness program recognizer. -/
  test : Loaded live sp m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
    (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
  /-- The linked conversion is executable. -/
  box : Loaded live sp m btcdAMD64ConvTBase btcdAMD64ConvT
    (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
  /-- The linked table identifies the error interface. -/
  table : Loaded live sp m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
    (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)

/-- Add the helper's saved RBP and incoming link to the live bytes. -/
def witnessLive (live : Word → Prop) (sp : Word) : Word → Prop :=
  withObject live (frame sp + 88) 16

/-- Every original live span is still protected at the conversion. -/
theorem witnessSpan (sp : Word) (h : Span live a n) : Span (witnessLive live sp) a n :=
  ⟨h.1, fun i hi => .inl (h.2 i hi)⟩

private theorem below (sp : Word) : child sp + 136 = frame sp := by
  simp only [child, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem upper (sp : Word) (i : Nat) (high : 96 ≤ i) :
    frame sp + BitVec.ofNat 64 i = sp + BitVec.ofNat 64 (i - 96) := by
  conv =>
    rhs
    lhs
    rw [← BuildWitness.link sp]
  rw [BitVec.add_assoc]
  change _ = frame sp + (BitVec.ofNat 64 96 + _)
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le high]

/-- A read clear of the earlier frames misses all witness stores. -/
theorem Clear.witness (h : Clear sp a n) : DisjointRead (frame sp) 161 a n := by
  apply DisjointRead.flip
  intro i hi
  by_cases low : i < 96
  · rw [← below sp, BitVec.add_assoc]
    have safe := h.2.1.flip (136 + i) (by omega)
    rw [BitVec.ofNat_add] at safe
    exact safe
  rw [upper sp i (by omega)]
  exact h.1.flip _ (by omega)

/-- The old parser slots and the constructor's slots together cover
the whole witness frame for any common permission. -/
theorem witnessAccess (low : UserSpan allow (child sp) 256)
    (high : UserSpan allow sp 296) : UserSpan allow (frame sp) 161 := by
  have bottom : UserSpan allow (frame sp) 96 := by
    rw [← below]
    exact low.field 136 96 (by decide)
  constructor
  · have top := high.1
    have base := low.1
    rw [← child_top sp, BitVec.toNat_add] at top
    rw [← below, BitVec.toNat_add]
    change ((child sp).toNat + 232) % 2 ^ 64 + 296 ≤ 2 ^ 64 at top
    change ((child sp).toNat + 136) % 2 ^ 64 + 161 ≤ 2 ^ 64
    omega
  intro i hi
  by_cases small : i < 96
  · exact bottom.2 i small
  rw [upper sp i (by omega)]
  exact high.2 _ (by omega)

/-- The locking script checked by the parser supplies the same bytes
and permissions to buildWitnessProgram after the last allocation. -/
theorem WitnessImage.ready (support : WitnessImage p live m sp)
    (env : Setup p live sp m) (image : ParserImage p live m sp (r 14))
    (free : StackClearAt true live sp) (engine : ClearAt true sp vm 440)
    (pk : ParseInput p live m sp (r 14) (r 0) (r 1) bytes)
    (data : FrameData p live sp vm pair m r script len cap model heap) :
    BuildWitness.Setup p (witnessLive live sp) heap sp (r 14) vm (r 0) bytes := by
  have kept := data.kept
  have build := support.build.after kept
  have test := support.test.after kept
  have box := support.box.after kept
  have table := support.table.after kept
  have read := witnessAccess pk.access.layout.read env.read
  refine ⟨build.1, build.2.1, test.1, test.2.1, box.1, box.2.1, table.1,
    (free _ _ table.2.2.1 table.2.2.2).clear.witness, read,
    witnessAccess pk.access.layout.write env.write, pk.access.guard, ?_, ?_,
    (engine.field (off := 82) (j := 1) (by decide)).clear.witness, ?_,
    (free _ _ pk.backing pk.outside.1).clear.witness, ?_, witnessSpan sp build.2.2.1,
    witnessSpan sp table.2.2.1, ?_⟩
  · rw [kept _ _ image.guard image.apart]
    have guard := image.room
    have low := pk.access.layout.read.1
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq
    change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
    omega
  · have allowed : UserSpan p.readable vm 440 := data.engine.1.2.1
    exact allowed.field 82 1 (by decide)
  · exact ⟨pk.backing.1, fun i hi => (pk.access.lookup i hi).2.2.1.2 i hi⟩
  · exact fun i hi => (kept.byte pk.backing pk.outside.1 hi).trans (pk.contents i hi)
  · exact ⟨(read.field 88 16 (by decide)).1, fun i hi => .inr ⟨i, hi, rfl⟩⟩

end BtcLean.Impl.ISA.X86.NewEngine

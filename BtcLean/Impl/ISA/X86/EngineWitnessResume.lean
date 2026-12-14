import BtcLean.Impl.ISA.X86.EngineWitnessAccess

/-!
  # Rejoining x86-64 NewEngine after the witness test

  A nil error continues past the constructor's error return and
  reloads the engine pointer. Both script headers and all engine
  bytes must survive the witness helper's stack stores.

  Checked claims:
  * The witness helper's frame misses the original engine, script
    pair and all saved constructor fields.
  * A nil error reaches tokenizer setup with the engine in RBX.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded roots withObject SliceAt)
open BtcLean.Impl.ISA.X86.BuildWitness (frame)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {s t : State} {f : Flags} {respond : State → Option State}
  {sp fs vm pair script len cap main alt : Word} {sig pk : List UInt8}

/-- After the witness method returns, each engine byte, script
header and saved argument still matches the constructor model. -/
theorem FrameData.afterWitness (data : FrameData p live sp vm pair m r script len cap model heap)
    (free : StackClearAt true live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (keep : Framed heap out (frame sp) 161) :
    FrameData p live sp vm pair m r script len cap model out := by
  have preserve (off : Word) (n : Nat) (lo : 72 ≤ off.toNat) (fits : off.toNat + n ≤ 296) :
      readLE out (sp + off) n = readLE heap (sp + off) n := by
    have upper : DisjointRead (frame sp + 0#64) 161 (frame sp + 168) 224 :=
      DisjointRead.atOffsets _ (by decide)
    have pos : frame sp + 168 = sp + 72 :=
      (BitVec.add_assoc (frame sp) 96 72).symm.trans (congrArg (· + 72) (BuildWitness.link sp))
    rw [BitVec.add_zero, pos] at upper
    have slot := upper.field (off.toNat - 72) n (by omega)
    rw [BitVec.add_assoc] at slot
    change DisjointRead _ _ (sp + (BitVec.ofNat 64 72 + _)) n at slot
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat, BitVec.setWidth_eq] at slot
    exact keep _ _ slot
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE out (pair + off) 8 = readLE heap (pair + off) 8 :=
    keep _ _ (by simpa using array.witness.field off.toNat 8 fits)
  refine ⟨data.engine, data.array, ?_, ?_, ?_, (preserve _ _ (by decide) (by decide)).trans
    data.pairSlot, (preserve _ _ (by decide) (by decide)).trans data.vmSlot,
    data.saved.transfer preserve, data.kept.trans (fun a n alive away =>
      keep a n (free a n alive away).clear.witness)⟩
  · intro off fits
    have val := keep.byte engine.witness fits
    simpa [word] using val.trans (by simpa [word] using data.bytes off fits)
  · unfold SliceAt
    rw [keep _ _ (by simpa using array.witness.field 0 8 (by decide)),
      same _ (by decide), same _ (by decide)]
    exact data.unlocking
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
  simpa only [SliceAt, BitVec.add_assoc] using data.locking

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- A nil witness error makes NewEngine reload the engine pointer
and continue at tokenizer setup without further writes. -/
theorem resumeWitness (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (stack : r 4 = sp + 8) (nil : r 0 = 0)
    (receiver : readLE m (sp + 184) 8 = vm) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1707, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1724 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = vm ∧ t.mem = m) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped 1724
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), by dsimp only; decide, _, .refl, rfl, stack, rfl,
    rfl, rfl, rfl, rfl, receiver, rfl⟩

end BtcLean.Impl.ISA.X86.NewEngine

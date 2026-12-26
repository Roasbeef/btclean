import BtcLean.Impl.ISA.X86.EngineScratch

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
    FrameData p live sp vm pair m r script len cap model out :=
  data.afterScratch (.native free engine array) keep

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

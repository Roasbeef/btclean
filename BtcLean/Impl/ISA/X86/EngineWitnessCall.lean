import BtcLean.Impl.ISA.X86.EngineStackInit
import BtcLean.Impl.ISA.Spend.WitnessFields
import BtcLean.Impl.ISA.WitnessImages

/-!
  # Calling buildWitnessProgram from the linked x86-64 constructor

  The WITNESS branch requires P2SH. It follows the transaction's
  slice of input pointers again and passes the presence of a witness
  in R10B. The six script registers come from the constructor spills.

  Checked claims:
  * At a valid index the unsigned bounds check passes.
  * The checked CALL supplies both script headers, the engine pointer
    and the selected witness presence byte, and pushes the actual link.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r rs : Nat → Word}
  {sp vm pair fs : Word} {f : Flags} {i count len n : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem selected (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len) :
    (r 6).toNat < (word count).toNat := by
  have small := e.fits
  have valid := e.valid
  rw [e.index, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : count < 2 ^ 64)]
  exact valid

/-- The helper receives the engine, selected scriptSig and supplied
scriptPubKey headers, and the presence byte for the selected witness. -/
def WitnessCall (sp fs vm : Word) (r : Nat → Word) (script len cap : Word) (n : Nat)
    (s : State) : Prop :=
  s.pc = btcdAMD64BuildWitnessProgramBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1707 ∧ s.regs 0 = vm ∧
  s.regs 3 = script ∧ s.regs 1 = len ∧ s.regs 7 = cap ∧
  s.regs 6 = r 0 ∧ s.regs 8 = r 3 ∧ s.regs 9 = r 1 ∧
  (s.regs 10).truncate 8 = if n = 0 then 0 else 1

/-- With WITNESS and P2SH enabled the constructor reloads both
headers and checks the selected witness before calling the method.
The pushed link is the only write. -/
theorem callWitness (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (fields : e.WitnessFields live n)
    (data : FrameData p live sp vm pair m r e.script (word len) e.cap model heap)
    (stack : rs 4 = sp + 8) (bp : rs 5 = sp + 192) (g : rs 14 = r 14)
    (lo : rs 46 = 0) (hi : rs 47 = 0) (ptr : rs 3 = vm)
    (on : (readLE model vm 4).getLsbD 12 = true)
    (hash : (readLE model vm 4).getLsbD 0 = true) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1596, rs, f, heap, fs⟩ (fun t =>
      WitnessCall sp fs vm r e.script (word len) e.cap n t ∧
      t.mem = storeLE 8 heap sp (btcdAMD64NewEngineBase + 1707)) := by
  have mapped := (env.after data.kept).engine.1
  have ex := env.engine.2.1
  have read : UserSpan p.readable vm 440 := data.engine.1.2.1
  have flag : UserSpan p.readable vm 4 := by simpa using read.field 0 4 (by decide)
  have eq : readLE heap vm 4 = readLE model vm 4 := by
    simpa using data.bytes.read 0 4 (by decide)
  obtain ⟨size, array, slot, witness⟩ := fields.after data.kept
  x86_block mapped
  simp only [zeroAdd, ptr, show vm + 0 = vm from BitVec.add_zero _]
  refine ⟨flag, ?_⟩
  rw [Next.readFour, eq, on, ite_eq_right (by decide)]
  x86_block mapped
  rw [hash, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot env.read (by decide), ?_⟩
  rw [data.saved.tx]
  refine ⟨e.size.1, Spend.xSlot env.read (by decide), ?_⟩
  rw [size, data.saved.index, ite_eq_right (by rw [decide_eq_true (selected e)]; decide)]
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨e.data.1, ?_⟩
  rw [array, addZero]
  refine ⟨e.slot.1, ?_⟩
  rw [slot]
  refine ⟨fields.length.1, ?_⟩
  rw [witness]
  simp only [stack, BitVec.add_sub_cancel, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot env.read (by decide), Spend.xSlot env.read (by decide),
    Spend.xSlot env.read (by decide), Spend.xSlot env.read (by decide),
    Spend.xSlot env.read (by decide), Spend.xSlot env.read (by decide),
    by simpa using env.write.field 0 8 (by decide), ?_, _, .refl, ?_, rfl⟩
  · dsimp only
    decide
  refine ⟨rfl, rfl, bp, g, rfl, lo, hi, Scan.read_eight .., ptr, data.saved.ptr,
    data.saved.length, data.saved.capacity, data.saved.pk,
    data.saved.pkLength, data.saved.pkCap, ?_⟩
  change (rs 10 &&& ~~~255 ||| if (!(word n == 0)) = true then 1 else 0).truncate 8 =
    if n = 0 then 0 else 1
  by_cases empty : n = 0
  · subst n
    change (rs 10 &&& ~~~255 ||| (0 : Word)).truncate 8 = 0
    simp
  · rw [beq_eq_false_iff_ne.mpr (fields.nonzero (by omega)), ite_eq_right empty,
      ite_eq_left (by decide)]
    simp

end BtcLean.Impl.ISA.X86.NewEngine

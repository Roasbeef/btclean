import RattleEncodingEntry
import BtcLean.Impl.ISA.X86.EngineWitnessEmptyTerminal

/-!
  # Saving the signature slice at the second pop return

  Checked claims:
  * Six cycles check the Go error register, spill all three words and reload the engine.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (saveSignature missesText)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _

/-- The signature words are on the stack and R9 holds the engine.
The first TEST supersedes the arithmetic flags on entry. -/
def savedSignatureState (r : Nat → Word) (m : Memory) (fs sp vm : Word) : State :=
  ⟨btcdAMD64OpcodeCheckSigBase + 154, put r 9 vm, .logic true 0,
    saveSignature m sp (r 0) (r 3) (r 1), fs⟩

/-- The linked handler saves all three signature words and reloads the caller's VM. -/
theorem save_signature (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (read : UserSpan p.readable sp 1400)
    (aligned : sp.toNat % 8 = 0) (top : r 4 = sp + 296) (ok : r 7 = 0)
    (engine : readLE m (sp + 1392) 8 = vm) :
    Segment p ⟨btcdAMD64OpcodeCheckSigBase + 113, r, f, m, fs⟩ (fun k t => k = 6 ∧
      t = savedSignatureState r m fs sp vm) := by
  have safe := missesText write ex
  rattle_block mapped
  rw [ok, ite_eq_right (by decide)]
  rattle_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
  have cap := mapped.afterStore 8 (r 1) (safe.storeField 664 8 (by decide))
  rattle_block cap
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
  have data := cap.afterStore 8 (r 0) (safe.storeField 704 8 (by decide))
  rattle_block data
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
  have length := data.afterStore 8 (r 3) (safe.storeField 648 8 (by decide))
  rattle_block length 154
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide), ?_⟩
  have recv : readLE (saveSignature m sp (r 0) (r 3) (r 1)) (sp + 1392) 8 = vm := by
    simp (disch := decide) only [saveSignature, DisjointRead.read_field]
    exact engine
  refine Segment.stop (by dsimp only; decide) ⟨rfl, ?_⟩
  unfold savedSignatureState
  rw [← recv]
  rfl

#assert_axioms save_signature

end BtcLean.Impl.ISA.X86.Rattle

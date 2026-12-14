import BtcLean.Impl.ISA.RV64.EngineWitnessCall
import BtcLean.Impl.ISA.RV64.EngineParseComplete

/-!
  # Reaching the witness helper from the two parsed scripts

  The engine starts from zeroed storage. The non-hash path initializes
  its fields and stack headers without setting the P2SH marker.

  Checked claims:
  * The initialized stack model still has a zero marker.
  * The alternate stack allocation reaches the linked witness helper
    with both original script headers, the selected witness bit,
    the saved constructor link and the caller's live data.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm pair main : Word} {s : State}
  {i count len n : Nat}

/-- The initialized stack model outside the P2SH path has no marker. -/
theorem stacksModel_unmarked (vm pair len : Word) (r : Nat → Word) (main alt : Word) :
    readLE (stacksModel vm pair len r main alt) (vm + 82) 1 = 0 := by
  unfold stacksModel mainModel stackStores scriptsModel assigned fields
  split <;> simp (disch := decide) only [DisjointRead.read_field] <;> simp [readLE]

/-- At witness helper entry all selected arguments are intact. The
constructor has a fresh unmarked engine and its original return link. -/
def WitnessCall (p : Permissions) (live : Word → Prop) (m : Memory) (sp vm : Word)
    (r : Nat → Word) (script len cap : Word) (n : Nat) (s : State) : Prop :=
  s.pc = btcdRV64BuildWitnessProgramBase ∧ s.regs 1 = btcdRV64NewEngineBase + 1278 ∧
  s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm ∧ s.regs 11 = script ∧
  s.regs 12 = len ∧ s.regs 13 = cap ∧ s.regs 14 = r 10 ∧ s.regs 15 = r 11 ∧
  s.regs 16 = r 12 ∧ s.regs 17 = (if n = 0 then 0 else 1) ∧
  readLE s.mem (vm + 82) 1 = 0 ∧ readLE s.mem sp 8 = r 1 ∧
  Allocated p live sp vm 440 ∧ Preserved live sp 296 m s.mem

/-- After the alternate stack is allocated, WITNESS and BIP16
select the helper call. Both stack allocations and the supplied
engine model still hold at the helper entry. -/
theorem AtAlt.toBuildWithFrame
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (h : AtAlt p live sp vm pair m r e.script (word len) e.cap main s)
    (env : Setup p live sp m) (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (p2sh : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (observed : e.WitnessFields live n)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 27) (btcdRV64NewEngineBase + 1160) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 27)
      (btcdRV64NewEngineBase + 1160) 1000 alt s t ∧
      WitnessCall p live m sp vm r e.script (word len) e.cap n t ∧
      Allocated p (roots live vm pair) sp main (24 * 1003) ∧
      Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
      FrameData p live sp vm pair m r e.script (word len) e.cap
        (stacksModel vm pair (word len) r main alt) t.mem := by
  obtain ⟨alt, ⟨pc, regs, heap⟩, via, dest, top, thread, ptr, first, second, now⟩ :=
    AtAltWith.toWitness h env runtime
  dsimp only at dest top thread ptr now
  subst pc
  have image := (env.after now.kept).engine
  have flag : DataAccess p.readable vm 4 := by
    simpa using Spend.rvSlot (off := 0) (n := 4) now.engine.1.2.1 now.engine.2.2.1
      (by decide) (by decide) (by decide)
  have flags : readLE heap vm 4 = ((r 15).truncate 32).zeroExtend 64 := by
    rw [← stacksModel_flags vm pair (word len) r main alt]
    simpa [stacksModel] using now.bytes.read 0 4 (by decide)
  have plain : readLE heap (vm + 82) 1 = 0 :=
    (now.bytes.read 82 1 (by decide)).trans (stacksModel_unmarked vm pair (word len) r main alt)
  obtain ⟨t, run, entry, link, stack, tls, dst, sig, size, cap, pk, pkSize, pkCap, bit, mem⟩ :=
    callWitness image.1 image.2.1 flag (by rw [flags]; exact witness) (by rw [flags]; exact p2sh)
      ptr top env.read env.aligned e observed now.kept now.saved
  obtain ⟨u, v, initial, call, answer, back, result, alloc, trace⟩ := via
  refine ⟨alt, t, ⟨u, v, initial, call, answer, back, result, alloc, trace.trans run⟩,
    ⟨entry, link, stack, tls.trans thread, dst, sig, size, cap, pk, pkSize, pkCap, bit, ?_⟩,
    first, second, by rw [mem]; exact now⟩
  rw [mem]
  exact ⟨plain, by simpa using now.saved.link, now.engine, now.kept⟩

/-- After the alternate stack is allocated, WITNESS and BIP16
select the helper call and the saved input selects the witness bit. -/
theorem AtAlt.toBuild (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (h : AtAlt p live sp vm pair m r e.script (word len) e.cap main s)
    (env : Setup p live sp m) (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (p2sh : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (observed : e.WitnessFields live n)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 27) (btcdRV64NewEngineBase + 1160) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 27)
      (btcdRV64NewEngineBase + 1160) 1000 alt s t ∧
      WitnessCall p live m sp vm r e.script (word len) e.cap n t := by
  obtain ⟨alt, t, via, call, _⟩ := AtAlt.toBuildWithFrame e h env witness p2sh observed runtime
  exact ⟨alt, t, via, call⟩

end BtcLean.Impl.ISA.RV64.NewEngine

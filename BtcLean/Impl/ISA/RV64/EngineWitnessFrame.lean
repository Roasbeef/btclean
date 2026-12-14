import BtcLean.Impl.ISA.RV64.BuildWitnessAbsent
import BtcLean.Impl.ISA.RV64.EngineWitnessSetupCall

/-!
  # RV64 constructor state after an empty witness check

  The witness helper spills below the caller and into its outgoing
  argument area. It preserves the caller's link separately. All the
  other constructor spills start above the last byte it can change.

  Checked claims:
  * The helper preserves the engine model, both script headers,
    saved arguments, object pointers and live caller reads.
  * With a nil error, NewEngine reloads the engine from its own
    saved slot and reaches tokenizer initialization.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {sp vm pair script len cap : Word}

/-- The helper's scratch area and its preserved return slot leave all
constructor data needed for a successful return intact. -/
theorem FrameData.afterWitness (data : FrameData p live sp vm pair m r script len cap model heap)
    (free : StackClear live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (framed : Framed heap out (BuildWitness.frame sp) 153)
    (link : readLE out sp 8 = readLE heap sp 8) :
    FrameData p live sp vm pair m r script len cap model out := by
  have keep (off : Word) (n : Nat) (lo : 72 ≤ off.toNat) (hi : off.toNat + n ≤ 296) :
      readLE out (sp + off) n = readLE heap (sp + off) n := by
    apply framed
    intro i bound
    have addr : sp + off = BuildWitness.frame sp + (88 + off) := by
      rw [← BitVec.add_assoc, BuildWitness.caller]
    rw [addr, BitVec.add_assoc, BitVec.add_comm (BuildWitness.frame sp),
      BitVec.add_sub_cancel, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 153 ≤ ((88 + off.toNat) % 2^64 + i % 2^64) % 2^64
    omega
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE out (pair + off) 8 = readLE heap (pair + off) 8 :=
    framed _ _ (by simpa using (BuildWitness.separate array).field off.toNat 8 fits)
  refine ⟨data.engine, data.array, ?_, ?_, ?_,
    (keep _ _ (by decide) (by decide)).trans data.pairSlot,
    (keep _ _ (by decide) (by decide)).trans data.vmSlot, ?_, ?_⟩
  · intro off fits
    exact (by simpa [word] using framed.byte (BuildWitness.separate engine) fits :
      out (vm + off) = heap (vm + off)).trans (data.bytes off fits)
  · simp (disch := decide) only [SliceAt, same]
    exact data.unlocking
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using data.locking
  · have saved := data.saved
    constructor
    · simpa using link.trans (by simpa using saved.link : readLE heap sp 8 = r 1)
    all_goals simp (disch := decide) only [keep]
    exacts [saved.length, saved.capacity, saved.offset, saved.ptr, saved.pk, saved.pkLength,
      saved.pkCap, saved.tx, saved.index, saved.flags, saved.sigCache, saved.hashCache,
      saved.amount, saved.itab, saved.fetcher]
  · intro a n alive outside
    exact (framed _ _ (BuildWitness.separate (free a n alive outside))).trans
      (data.kept a n alive outside)

/-- The nil witness result takes the linked fallthrough branch and
reloads the engine pointer from the saved constructor slot. -/
theorem resumeWitness (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (slot : readLE m (sp + 192) 8 = vm) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1278, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1284 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped 1284
  rw [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, slot, rfl⟩

end BtcLean.Impl.ISA.RV64.NewEngine

import BtcLean.Impl.ISA.RV64.ExecuteFalseFrame

/-!
  # The final RV64 error conversion

  The final conversion runs in a different frame from the DropN
  conversion. Protect each link the caller will reload. The runtime
  may use the argument slots in this frame.

  Checked claims:
  * The second convT call has the linked type and the error words
    produced by the false branch.
  * Its response returns a copy of those words, with the saved
    links intact and the main stack empty.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {pk : List UInt8}

/-- The final conversion must preserve the remaining return links,
engine and live inputs. Its own outgoing argument slots are excluded
from the required link spans. -/
structure RejectLive (live protect : Word → Prop) (old vm : Word) : Prop where
  /-- The original inputs and code outside the earlier frame remain live. -/
  outside : ∀ a n, Span live a n → DisjointRead old 296 a n → Span protect a n
  /-- The condition method must return to the loop. -/
  condition : Span protect (base old + 208) 8
  /-- The loop must return to the public wrapper. -/
  loop : Span protect (base old + 256) 8
  /-- The wrapper must return to the caller. -/
  wrapper : Span protect (base old + 280) 8
  /-- The engine survives the copy. -/
  engine : Span protect vm 440

/-- After conversion the copied value is distinct from a nil error
and the three caller links are available for the checked returns. -/
def FalseCopy (live : Word → Prop) (m : Memory) (old vm ra g : Word) (s : State) : Prop :=
  s.pc = btcdRV64CheckErrorConditionBase + 340 ∧ s.regs 2 = base old + 208 ∧ s.regs 27 = g ∧
  s.regs 10 ≠ 0 ∧ Spend.ErrorAt s.mem (s.regs 10) 10 0x5ae763 44 ∧
  ErrorLinks s.mem (base old) ra ∧ readLE s.mem (vm + 296) 8 = 0 ∧
  Preserved live old 296 m s.mem

/-- All live inputs outside the original frame are unchanged while
the three linked calls load and pop the final stack item. -/
theorem falseMemory_kept (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (free : StackClear live old) :
    Preserved live old 296 m (falseMemory heap (base old) vm) := by
  intro a n alive outside
  have stack := (separate (free a n alive outside)).1
  have depth : DisjointRead (vm + 288 + 8) 8 a n := by
    rw [BitVec.add_assoc]
    exact (engine.apart alive).storeField 296 8 (by decide)
  exact (popped_read (stack.storeField 48 160 (by decide)) depth _ _).trans
    ((beforePop_framed _ _ _ _ stack).trans (keep a n alive outside))

/-- After any false pop with intact caller links and protected inputs,
the reached conversion copies the linked ErrEvalFalse object. -/
theorem PoppedFalse.boxSaved {prior : Memory} (obs : PoppedFalse prior (base old) vm (r 27) t)
    (calls : SavedCalls prior (base old) vm ra) (kept : Preserved live old 296 m prior)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (checks : CheckImages p live old m) (drop : DropImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (regions : RejectLive live protect old vm) (runtime : Runtime p respond protect t) :
    ∃ u, ViaConversion p protect respond (btcdRV64CheckErrorConditionBase + 340)
      10 0x5ae763 44 t u ∧ FalseCopy live m old vm ra (r 27) u := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, no, nil, _, mem⟩ := obs
  dsimp only at addr top thread no nil mem
  subst pc out
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have write := region layout.write env.write
  have align := aligned layout.read layout.aligned
  have access := Spend.rvSlot (off := 208) (n := 8) read align (by decide) (by decide) (by decide)
  have engine := (returnedFrame h).engine
  have before := falseMemory_kept kept engine free
  have image := reuse free (checks.check.after before)
  have jump := reuse free (drop.jump.after before)
  obtain ⟨call, path, target, link, stack, tg, ty, src, same⟩ :=
    requestFalse image.1 image.2.1 (image.2.2.2.storeField 208 48 (by decide)) jump.1
      jump.2.1 (jump.2.2.2.storeField 208 48 (by decide)) (write.field 208 48 (by decide))
      access.1 top no nil
  have callMem : call.mem = rejectMemory prior (base old) vm := same
  have ready := rejectMemory_kept kept engine free
  have preservation : Preserved live old 296 m call.mem := by rw [callMem]; exact ready
  have box := drop.convert.after preservation
  have arg : Span p.readable (call.regs 11) 24 := by
    rw [src, BitVec.add_assoc]
    exact read.field 232 24 (by decide)
  have fields : Spend.ErrorAt call.mem (call.regs 11) 10 0x5ae763 44 := by
    rw [same, src]
    exact (falseStores_fields _ _).2
  obtain ⟨u, run, dest, back, g, keep, nonzero, copy⟩ :=
    convert runtime path target box.1 box.2.1 link ty arg fields
  have pointers : ErrorLinks call.mem (base old) ra := by
    rw [callMem]
    exact rejectMemory_links calls (separate clear).1
  refine ⟨u, run, dest, back.trans stack, g.trans (tg.trans thread), nonzero, copy, ?_, ?_, ?_⟩
  · exact ⟨(keep.read regions.condition).trans pointers.1,
      (keep.read regions.loop).trans pointers.2.1, (keep.read regions.wrapper).trans pointers.2.2⟩
  · have depth : Span protect (vm + 296) 8 := regions.engine.field 296 8 (by decide)
    rw [keep.read depth, callMem]
    exact rejectMemory_depth _ (separate clear).1
  intro a n alive outside
  exact (keep.read (regions.outside a n alive outside)).trans (preservation a n alive outside)

/-- The reached conversion copies the actual error 10. Its result
leaves all three links, the empty stack depth and live inputs intact. -/
theorem Observed.box (obs : Observed live m old vm main ra (r 27) t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (checks : CheckImages p live old m) (drop : DropImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (regions : RejectLive live protect old vm) (runtime : Runtime p respond protect t) :
    ∃ u, ViaConversion p protect respond (btcdRV64CheckErrorConditionBase + 340)
      10 0x5ae763 44 t u ∧ FalseCopy live m old vm ra (r 27) u := by
  obtain ⟨_, ⟨calls, _, _, _, kept⟩, popped⟩ := obs
  exact popped.boxSaved calls kept h env checks drop ctx free clear regions runtime

end BtcLean.Impl.ISA.RV64.Execute

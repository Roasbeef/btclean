import BtcLean.Impl.ISA.X86.ExecuteLimit

/-!
  # The Step fields after the first x86-64 OP_0

  Step reads the saved engine pointer, stack lengths and tokenizer.
  The dispatcher and the two returns preserve those fields except
  for the update to the main stack depth.

  Checked claims:
  * The saved receiver still points to the engine.
  * The cursor is one, the error is nil and the length is unchanged.
  * The conditional and alternate stacks remain empty and the first
    opcode index has yet to be incremented.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (publishOne advanceCursor)
open BtcLean.Impl.ISA.Tokenizer (oneMemory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open BtcLean.Impl.ISA.RV64.Execute (pushedZero_read)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt : Word} {s : State}

/-- The first item of the newly allocated main stack is separate
from the engine itself. -/
theorem itemEngine (h : Success p live old fs vm pair m r script 0 cap main alt s) :
    DisjointRead main 24 vm 440 := by
  have data := returnedFrame h
  have ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have sep := items.apart (data.engine.protectedSpan.mono fun _ h => Or.inl h)
  simpa using sep.storeField 0 24 (by decide)

/-- The saved Step receiver lies beyond the dispatcher's argument
slots. The nil push leaves it intact. -/
theorem afterZero_receiver (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (m : Memory) (bp ra : Word) :
    readLE (afterZero m (child old) vm main bp ra) (child old + 384) 8 = vm := by
  have depth := (separate clear).flip.storeField 296 8 (by decide)
  refine (pushedZero_read (depth.field 384 8 (by decide)) (item.field 384 8 (by decide)) _).trans ?_
  simp (disch := decide) only [handlerMemory, jumpStores, dispatchMemory, checkMemory,
    opcodeStores, opcodeMemory, DisjointRead.read_field]
  exact afterNext_receiver (separate clear) m bp ra 0

/-- Outside the main stack depth word, the engine retains its
contents from the first tokenizer return. -/
theorem afterZero_engine {off : Word} {n : Nat}
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (fits : off.toNat + n ≤ 440)
    (away : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat) (ra : Word) :
    readLE (afterZero s.mem (child old) vm main (r 5) ra) (vm + off) n =
      readLE (tokenMemory s.mem (child old) vm (r 5) ra 0) (vm + off) n := by
  have item : DisjointRead main 24 (vm + off) n := by
    simpa using (itemEngine h).field off.toNat n fits
  have frame : DisjointRead (child old) 440 (vm + off) n := by
    simpa using (separate clear).field off.toNat n fits
  have link := frame.storeField 40 8 (by decide)
  have call := frame.storeField 120 8 (by decide)
  exact (pushedZero_read (DisjointRead.atOffsets _ away) item _).trans
    ((jumpStores_framed _ _ _ _ _ frame).trans ((link.read_store _ _).trans
      ((opcodeStores_framed _ _ _ _ _ _ frame).trans (call.read_store _ _))))

private theorem readCursor (m : Memory) (a : Word) :
    readLE (storeLE 4 m a 1) a 4 = 1 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]

/-- The first width-one token sets cursor one and retains the
script length and nil error. -/
theorem tokenMemory_token (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    let out := tokenMemory s.mem (child old) vm (r 5) ra op
    readLE out (vm + 204) 4 = 1 ∧ readLE out (vm + 184) 8 = r 3 ∧
    readLE out (vm + 248) 8 = 0 := by
  have fresh := freshAtNext h clear ra
  have slot := (separate clear).storeField 112 8 (by decide)
  have length := slot.field 184 8 (by decide)
  have err := slot.field 248 8 (by decide)
  simp (disch := decide) only [tokenMemory, afterNext, oneMemory, publishOne, advanceCursor,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  refine ⟨readCursor _ _, ?_, ?_⟩
  · exact (length.read_store _ _).trans (by simpa [BitVec.add_assoc] using fresh.2.1)
  exact (err.read_store _ _).trans (by simpa [BitVec.add_assoc] using fresh.2.2.2.2.2.1)

/-- The opcode index begins at zero and the alternate and
conditional stacks are still empty after the push. -/
theorem afterZero_counts (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    let out := afterZero s.mem (child old) vm main (r 5) ra
    readLE out (vm + 160) 8 = 0 ∧ readLE out (vm + 328) 8 = 0 ∧
      readLE out (vm + 360) 8 = 0 := by
  have data := returnedFrame h
  have original (off : Word) (fits : off.toNat + 8 ≤ 440)
      (away : ∀ i : Fin 8, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (tok : ∀ i : Fin 8, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE (afterZero s.mem (child old) vm main (r 5) ra) (vm + off) 8 =
        readLE (completed m vm pair script 0 cap r main alt) (vm + off) 8 := by
    have stack : DisjointRead (child old) 440 (vm + off) 8 := by
      simpa using (separate clear).field off.toNat 8 fits
    have slot := stack.storeField 112 8 (by decide)
    exact (afterZero_engine h clear fits away ra).trans
      ((afterNext_read slot (DisjointRead.atOffsets vm tok) _ _).trans
        ((prefix_framed _ _ _ _ _ _ _ stack).trans (data.bytes.read off 8 fits)))
  simp (disch := decide) only [original, completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    assigned, ite_true, eq_self, fields, DisjointRead.read_field, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, Scan.read_eight]
  simp [readLE]

end BtcLean.Impl.ISA.X86.Execute

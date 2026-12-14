import BtcLean.Impl.ISA.RV64.ExecutePushReturn

/-!
  # The RV64 stack and frame after the push

  Both call links are live when the dispatcher stores the slice.
  The executeOpcode link sits in the dispatcher's argument area but
  none of the stores target that word. The payload remains a view
  into the script.

  Checked claims:
  * The push preserves the opcode return link and all prior stack items.
  * The stack depth increases by one. The pushed item is the exact
    slice passed by Step, including its capacity.
  * Reads outside the frame, depth and item are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ptr len size : Word} {d slots : Nat}

/-- The exact frame stores of executeOpcode followed by dispatchOpcode. -/
def pushSpills (m : Memory) (sp vm ptr : Word) : Memory :=
  zeroFrame (opcodeStores m (sp + 104) (btcdRV64EngineStepBase + 214) ptr)
    sp (btcdRV64ExecuteOpcodeBase + 690) ptr vm

/-- The data push performed after the five spill stores. -/
def afterPayload (m : Memory) (sp vm main : Word) (d : Nat) (ptr len size : Word) : Memory :=
  StackPush.write (pushSpills m sp vm ptr) vm main d ptr len size

/-- Both sets of spills lie in the combined frame and argument area. -/
theorem pushSpills_framed (m : Memory) (sp vm ptr : Word) :
    Framed m (pushSpills m sp vm ptr) sp 208 := by
  intro a n away
  have keep : DisjointRead sp 136 a n := by simpa using away.storeField 0 136 (by decide)
  exact (zeroFrame_framed _ _ _ _ _ a n keep).trans
    (opcodeStores_framed _ _ _ _ a n (away.storeField 104 104 (by decide)))

/-- The complete push changes no reads disjoint from the spills,
depth store and newly installed item. -/
theorem afterPayload_read {a : Word} {n : Nat} (frame : DisjointRead sp 208 a n)
    (depth : DisjointRead (vm + 296) 8 a n) (item : DisjointRead (StackPush.slot main d) 24 a n)
    (m : Memory) (ptr len size : Word) :
    readLE (afterPayload m sp vm main d ptr len size) a n = readLE m a n :=
  (StackPush.read depth item _ _ _ _).trans (pushSpills_framed _ _ _ _ a n frame)

/-- The dispatcher spills and push do not alter the link from
executeOpcode back to the calling Step. -/
theorem PushStack.link (h : PushStack p sp vm main d slots)
    (m : Memory) (ptr len size : Word) :
    readLE (afterPayload m sp vm main d ptr len size) (sp + 104) 8 =
      btcdRV64EngineStepBase + 214 := by
  have keep := StackPush.read ((h.clear.flip.storeField 296 8 (by decide)).field 104 8
    (by decide)) (h.slot.2.2.1.flip.field 104 8 (by decide)) (pushSpills m sp vm ptr) ptr len size
  erw [afterPayload, keep]
  simp (disch := decide) only [pushSpills, zeroFrame, dispatchStores, opcodeStores,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  exact Scan.read_eight ..

/-- A byte outside the three written ranges still comes from the caller. -/
theorem afterPayload_byte {a : Word} {n : Nat} (frame : DisjointRead sp 208 a n)
    (depth : DisjointRead (vm + 296) 8 a n) (item : DisjointRead (StackPush.slot main d) 24 a n)
    (m : Memory) (ptr len size : Word) :
    ∀ i, i < n → afterPayload m sp vm main d ptr len size (a + word i) = m (a + word i) := by
  intro i hi
  have read := afterPayload_read (frame.field i 1 (by omega)) (depth.field i 1 (by omega))
    (item.field i 1 (by omega)) m ptr len size
  rw [readByte, readByte] at read
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) read

/-- Every earlier stack item's 24 bytes retain their old values. -/
theorem PushStack.previous (h : PushStack p sp vm main d slots)
    (m : Memory) (ptr len size : Word) :
    ∀ i, i < 24 * d → afterPayload m sp vm main d ptr len size (main + word i) =
      m (main + word i) := by
  have fits : 24 * slots ≤ 2 ^ 64 := by have := h.items.1; omega
  have count : 0 + 24 * d ≤ 24 * slots := by have := h.space; omega
  have frame : DisjointRead sp 208 main (24 * d) := by simpa using h.separate.field _ _ count
  have depth : DisjointRead (vm + 296) 8 main (24 * d) := by
    simpa using (h.away.storeField 296 8 (by decide)).field _ _ count
  exact afterPayload_byte frame depth (StackPush.previous main h.space fits) m ptr len size

/-- The main stack has its old pointer and capacity, its length
increases by one and the appended header has the three incoming words. -/
theorem PushStack.fields (h : PushStack p sp vm main d slots)
    (header : SliceAt m (vm + 288) main (word d) (word slots)) (ptr len size : Word) :
    SliceAt (afterPayload m sp vm main d ptr len size) (vm + 288)
      main (word (d + 1)) (word slots) ∧
    SliceAt (afterPayload m sp vm main d ptr len size) (StackPush.slot main d) ptr len size := by
  have frame := pushSpills_framed m sp vm ptr
  apply StackPush.fields _ h.slot.2.2.2.1
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    frame _ _ (h.clear.field 288 8 (by decide)), frame _ _ (h.clear.field 296 8 (by decide)),
    frame _ _ (h.clear.field 304 8 (by decide))]
  simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using header

end BtcLean.Impl.ISA.RV64.Execute

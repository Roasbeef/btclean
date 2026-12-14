import BtcLean.Impl.ISA.RV64.ExecuteDupCharge

/-!
  # The RV64 OP_DUP frame and operation count

  The charge lies between the opcode and dispatcher prologues.
  The copy writes only the newly occupied slice and stack depth.

  Checked claims:
  * Reads outside the five modified regions retain their original values.
  * Both the charge and the saved Step link survive the nested calls.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

variable {a raw : Word} {k : Nat}

/-- The two argument stores and the counted opcode increment. -/
def dupCharged (m : Memory) (sp vm raw : Word) (count : Nat) : Memory :=
  storeLE 8 (opcodeStores m (sp + 104) (btcdRV64EngineStepBase + 214) raw)
    (vm + 376) (word (count + 1))

/-- The stack spill and counter stores leave a disjoint read unchanged. -/
theorem dupCharged_read (frame : DisjointRead sp 208 a k)
    (charged : DisjointRead (vm + 376) 8 a k) (m : Memory) (raw : Word) (count : Nat) :
    readLE (dupCharged m sp vm raw count) a k = readLE m a k :=
  (charged.read_store _ _).trans
    (opcodeStores_framed _ _ _ _ a k (frame.storeField 104 104 (by decide)))

/-- The memory at the first instruction of Step after OP_DUP. -/
def dupMemory (m : Memory) (sp vm main raw : Word) (count d : Nat)
    (value len cap : Word) : Memory :=
  StackPush.write (beforeDup (dupCharged m sp vm raw count) sp
    (btcdRV64ExecuteOpcodeBase + 690) raw vm) vm main d value len cap

/-- Outside the callee and dispatcher areas, the operation counter,
the stack length and the new slot, reads keep their pre-call values. -/
theorem dupMemory_read (frame : DisjointRead sp 208 a k)
    (deep : DisjointRead (dupBase sp) 156 a k)
    (charged : DisjointRead (vm + 376) 8 a k) (depth : DisjointRead (vm + 296) 8 a k)
    (item : DisjointRead (StackPush.slot main d) 24 a k)
    (m : Memory) (raw : Word) (count : Nat) (value len cap : Word) :
    readLE (dupMemory m sp vm main raw count d value len cap) a k = readLE m a k := by
  have arg : DisjointRead sp 136 a k := by simpa using frame.storeField 0 136 (by decide)
  exact (StackPush.read depth item _ _ _ _).trans
    ((dupSpills_framed _ _ _ _ a k deep).trans
      ((dispatchStores_framed _ _ _ _ a k arg).trans (dupCharged_read frame charged m raw count)))

/-- The nested spills, depth and header stores preserve the increment. -/
theorem dupMemory_count (h : PushStack p sp vm main d n) (deep : DupFrame p sp vm main n)
    (m : Memory) (raw : Word) (count : Nat) (value len cap : Word) :
    readLE (dupMemory m sp vm main raw count d value len cap) (vm + 376) 8 =
      word (count + 1) := by
  have outer : DisjointRead sp 136 vm 440 := by simpa using h.clear.storeField 0 136 (by decide)
  unfold dupMemory beforeDup
  refine (StackPush.read (DisjointRead.atOffsets _ (by decide))
    (h.slot.2.2.2.1.field 376 8 (by decide)) _ _ _ _).trans ?_
  refine (dupSpills_framed _ _ _ _ _ _ (deep.clear.field 376 8 (by decide))).trans ?_
  exact (dispatchStores_framed _ _ _ _ _ _ (outer.field 376 8 (by decide))).trans
    (Scan.read_eight ..)

/-- The link from executeOpcode back to Step remains in the caller's
slot through the callee and dispatcher writes. -/
theorem dupMemory_link (h : PushStack p sp vm main d n)
    (m : Memory) (raw : Word) (count : Nat) (value len cap : Word) :
    readLE (dupMemory m sp vm main raw count d value len cap) (sp + 104) 8 =
      btcdRV64EngineStepBase + 214 := by
  have miss := h.clear.flip.storeField 376 8 (by decide)
  unfold dupMemory beforeDup
  refine (StackPush.read ((h.clear.flip.storeField 296 8 (by decide)).field 104 8 (by decide))
    (h.slot.2.2.1.flip.field 104 8 (by decide)) _ _ _ _).trans ?_
  have below : DisjointRead (dupBase sp) 156 (sp + 104) 8 :=
    DisjointRead.atOffsets sp (by decide)
  refine (dupSpills_framed _ _ _ _ _ _ below).trans ?_
  simp (disch := decide) only [dispatchStores, DisjointRead.read_field]
  unfold dupCharged
  refine ((miss.field 104 8 (by decide)).read_store _ _).trans ?_
  simp (disch := decide) only [opcodeStores, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, DisjointRead.read_field]
  exact Scan.read_eight ..

end BtcLean.Impl.ISA.RV64.Execute

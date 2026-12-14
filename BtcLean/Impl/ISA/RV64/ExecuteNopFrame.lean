import BtcLean.Impl.ISA.RV64.ExecuteSecondToken

/-!
  # RV64 OP_NOP writes and live ranges

  The opcode and dispatcher prologues save their return PCs and
  arguments. The only write to the engine after the tokenizer
  returns is the operation count.

  Checked claims:
  * Live inputs survive all the stores through OP_NOP.
  * Only the tokenizer and operation count can change in the engine.
  * Both links and the incremented operation count are present.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- After OP_0 and k NOPs, the next NOP is at cursor k + 1.
The stored ordinal starts at k. -/
def nopToken (k : Nat) (heap : Memory) (old vm : Word) : Memory :=
  tokenStores (stepStores heap (base old) vm) (base old) vm (k + 1) (BitVec.ofNat 32 k) 97

/-- The opcode method saves its link and nil data pointer after
the token at cursor k + 1. -/
def nopInspectAt (k : Nat) (heap : Memory) (old vm : Word) : Memory :=
  opcodeStores (nopToken k heap old vm) (opcodeBase old) (btcdRV64EngineStepBase + 214) 0

/-- The linked method records the incremented operation count. -/
def nopCountedAt (k : Nat) (heap : Memory) (old vm : Word) : Memory :=
  storeLE 8 (nopInspectAt k heap old vm) (vm + 376) (word (k + 1))

/-- The dispatcher writes only its link and empty data pointer. -/
def afterNopAt (k : Nat) (heap : Memory) (old vm : Word) : Memory :=
  dispatchStores (nopCountedAt k heap old vm) (dispatchBase old)
    (btcdRV64ExecuteOpcodeBase + 690) 0

/-- The opcode method saves its PC and nil data pointer for the first NOP. -/
def nopInspect (heap : Memory) (old vm : Word) : Memory :=
  nopInspectAt 0 heap old vm

/-- On the first NOP, the operation count increases from zero to one. -/
def nopCounted (heap : Memory) (old vm : Word) : Memory :=
  nopCountedAt 0 heap old vm

/-- The dispatcher returns without changing the engine again. -/
def afterNop (heap : Memory) (old vm : Word) : Memory :=
  afterNopAt 0 heap old vm

/-- Each stage from the current Step entry through the dispatcher
retains the original live memory outside the constructor frame. -/
theorem nopAt_kept (k : Nat) (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (frame : DispatchStack p live old vm main) :
    Preserved live old 296 m (nopToken k heap old vm) ∧
    Preserved live old 296 m (nopInspectAt k heap old vm) ∧
    Preserved live old 296 m (nopCountedAt k heap old vm) ∧
    Preserved live old 296 m (afterNopAt k heap old vm) := by
  have token : Preserved live old 296 m (nopToken k heap old vm) := by
    intro a n alive outside
    obtain ⟨stack, slot⟩ := separate (free a n alive outside)
    have tok := (engine.apart alive).storeField 176 88 (by decide)
    exact (tokenStores_read slot tok _ _ _ _).trans
      ((stepStores_framed _ _ _ _ _ stack).trans (keep _ _ alive outside))
  have inspect : Preserved live old 296 m (nopInspectAt k heap old vm) := by
    intro a n alive outside
    have clear := (free a n alive outside).2.1.storeField 56 104 (by decide)
    exact (opcodeStores_framed _ _ _ _ a n clear).trans (token _ _ alive outside)
  have count : Preserved live old 296 m (nopCountedAt k heap old vm) :=
    engine.preserved inspect (Framed.write (by decide) (fun _ _ _ => rfl))
  refine ⟨token, inspect, count, ?_⟩
  intro a n alive outside
  exact (dispatchStores_framed _ _ _ _ a n (frame.outside _ _ alive outside)).trans
    (count _ _ alive outside)

/-- The outer frames and tokenizer writes leave all other engine
fields as they were at the current Step entry. -/
theorem nopInspectAt_read (k : Nat) {off : Word} {n : Nat}
    (clear : Clear old vm 440) (fits : off.toNat + n ≤ 440)
    (token : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) (heap : Memory) :
    readLE (nopInspectAt k heap old vm) (vm + off) n = readLE heap (vm + off) n := by
  have field := clear.field fits
  obtain ⟨stack, slot⟩ := separate field
  have localFrame := field.2.1.storeField 56 104 (by decide)
  exact (opcodeStores_framed _ _ _ _ _ _ localFrame).trans
    ((tokenStores_read slot (DisjointRead.atOffsets vm token) _ _ _ _).trans
      (stepStores_framed _ _ _ _ _ stack))

/-- After the tokenizer return only the operation counter changes
in the engine before Step resumes. -/
theorem afterNopAt_read (k : Nat) {off : Word} {n : Nat}
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (fits : off.toNat + n ≤ 440)
    (count : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 376).toNat) (heap : Memory) :
    readLE (afterNopAt k heap old vm) (vm + off) n =
      readLE (nopToken k heap old vm) (vm + off) n := by
  have localFrame := (clear.field fits).2.1.storeField 56 104 (by decide)
  have target : DisjointRead (dispatchBase old) 136 (vm + off) n := by
    simpa using frame.engine.field off.toNat n fits
  exact (dispatchStores_framed _ _ _ _ _ _ target).trans
    (((DisjointRead.atOffsets vm count).read_store _ _).trans
      (opcodeStores_framed _ _ _ _ _ _ localFrame))

/-- The linked saved PCs survive the operation count write and
dispatcher spills, and the engine records the incremented count. -/
theorem afterNopAt_links (k : Nat) (frame : DispatchStack p live old vm main)
    (heap : Memory) :
    let out := afterNopAt k heap old vm
    readLE out (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE out (opcodeBase old) 8 = btcdRV64EngineStepBase + 214 ∧
    readLE out (vm + 376) 8 = word (k + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have saved : readLE (afterNopAt k heap old vm) (dispatchBase old + 0) 8 =
        btcdRV64ExecuteOpcodeBase + 690 := by
      simp (disch := decide) only [afterNopAt, dispatchStores,
        DisjointRead.read_field, Scan.read_eight]
    simpa using saved
  · have count := (frame.engine.flip.storeField 376 8 (by decide)).field 104 8 (by decide)
    unfold afterNopAt
    rw [← dispatch_top]
    simp (disch := decide) only [dispatchStores, DisjointRead.read_field]
    erw [count.read_store]
    rw [show dispatchBase old + 104#64 = opcodeBase old from dispatch_top old]
    suffices readLE (nopInspectAt k heap old vm) (opcodeBase old + 0) 8 =
        btcdRV64EngineStepBase + 214 by simpa using this
    simp (disch := decide) only [nopInspectAt, opcodeStores,
      DisjointRead.read_field, Scan.read_eight]
  exact (dispatchStores_framed _ _ _ _ _ _ (frame.engine.field 376 8 (by decide))).trans
    (Scan.read_eight ..)

/-- Each stage from the second Step entry through the dispatcher
retains the original live memory outside the constructor frame. -/
theorem nop_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (frame : DispatchStack p live old vm main) :
    Preserved live old 296 m (secondStores heap old vm 97) ∧
    Preserved live old 296 m (nopInspect heap old vm) ∧
    Preserved live old 296 m (nopCounted heap old vm) ∧
    Preserved live old 296 m (afterNop heap old vm) :=
  nopAt_kept 0 free keep engine frame

/-- The outer frames and tokenizer writes leave all other engine
fields as they were at the second Step entry. -/
theorem nopInspect_read {off : Word} {n : Nat}
    (clear : Clear old vm 440) (fits : off.toNat + n ≤ 440)
    (token : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) (heap : Memory) :
    readLE (nopInspect heap old vm) (vm + off) n = readLE heap (vm + off) n :=
  nopInspectAt_read 0 clear fits token heap

/-- After the tokenizer return only the operation counter changes
in the engine before Step resumes. -/
theorem afterNop_read {off : Word} {n : Nat}
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (fits : off.toNat + n ≤ 440)
    (count : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 376).toNat) (heap : Memory) :
    readLE (afterNop heap old vm) (vm + off) n =
      readLE (secondStores heap old vm 97) (vm + off) n :=
  afterNopAt_read 0 clear frame fits count heap

/-- The linked saved PCs survive the operation count write and
dispatcher spills, and the engine records one counted opcode. -/
theorem afterNop_links (frame : DispatchStack p live old vm main) (heap : Memory) :
    let out := afterNop heap old vm
    readLE out (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE out (opcodeBase old) 8 = btcdRV64EngineStepBase + 214 ∧
    readLE out (vm + 376) 8 = 1 :=
  afterNopAt_links 0 frame heap

end BtcLean.Impl.ISA.RV64.Execute

import BtcLean.Impl.ISA.RV64.ExecuteChecks

/-!
  # The initial opcode context in the RV64 engine

  The first token changes the tokenizer but leaves the conditional
  stack and Taproot context alone. The opcode method's stack and
  argument spill slots fall inside the earlier parser frame.

  Checked claims:
  * The Taproot context, conditional depth and minimal-data byte
    are all zero at the initial opcode checks.
  * Opcode storage preserves live reads outside the old frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script len cap main alt ra : Word} {s : State} {op : UInt8}

/-- The opcode method reserves 72 bytes below the Step frame. -/
def opcodeBase (old : Word) : Word := child old + 56

/-- Restoring the opcode frame reaches the Step stack pointer. -/
theorem opcode_top (old : Word) : opcodeBase old + 72 = base old := by
  unfold opcodeBase base
  rw [BitVec.add_assoc]
  rfl

/-- The memory after the first token and the opcode prologue. -/
def dispatchMemory (heap : Memory) (old vm ra : Word) (op : UInt8) : Memory :=
  opcodeStores (opcodeMemory heap (base old) vm ra op) (opcodeBase old)
    (btcdRV64EngineStepBase + 214) 0

/-- The opcode method's 104 bytes of frame and spills occupy the
old parser's stack and miss the protected live inputs. -/
theorem dispatchMemory_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (ra : Word) (op : UInt8) :
    Preserved live old 296 m (dispatchMemory heap old vm ra op) := by
  intro a n alive outside
  have clear := (free a n alive outside).2.1.storeField 56 104 (by decide)
  exact (opcodeStores_framed _ _ _ _ a n clear).trans
    (opcodeMemory_kept free keep engine ra op a n alive outside)

/-- All engine fields disjoint from the embedded tokenizer have
the same values at dispatch as at the constructor return. -/
theorem dispatchMemory_read {off : Word} {n : Nat}
    (clear : Clear old vm 440) (fits : off.toNat + n ≤ 440)
    (sep : DisjointRead (vm + 176) 88 (vm + off) n) (heap : Memory) (ra : Word) (op : UInt8) :
    readLE (dispatchMemory heap old vm ra op) (vm + off) n = readLE heap (vm + off) n := by
  have field := clear.field fits
  obtain ⟨frame, slot⟩ := separate field
  have localFrame := field.2.1.storeField 56 104 (by decide)
  exact (opcodeStores_framed _ _ _ _ _ _ localFrame).trans
    ((afterNext_read slot sep _ _).trans (prefix_framed _ _ _ _ _ _ frame))

/-- On the initial path the engine has no Taproot context, no
conditional frames and no minimal-data checks. -/
theorem dispatchContext (h : Success p live old vm pair m r script len cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    let out := dispatchMemory s.mem old vm ra op
    readLE out (vm + 424) 8 = 0 ∧ readLE out (vm + 360) 8 = 0 ∧ readLE out (vm + 312) 1 = 0 := by
  have data := returnedFrame h
  have ctx (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (sep : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :=
    (dispatchMemory_read clear fits (DisjointRead.atOffsets vm sep) s.mem ra op).trans
      (data.bytes.read off n fits)
  simp (disch := decide) only [ctx, completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- Permissions on the opcode table include the first byte at the
address passed by the tokenizer. -/
theorem recordAccess (read : Span p.readable btcdRV64OpcodesBase (256 * 32)) (op : UInt8) :
    DataAccess p.readable (record btcdRV64OpcodesBase op) 1 := by
  have bound := op.toNat_lt
  have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  refine ⟨Nat.mod_one _, ?_⟩
  have row := read.field (op.toNat * 32) 1 (by omega)
  rw [record, eq]
  rw [BitVec.ofNat_mul] at row
  exact row

end BtcLean.Impl.ISA.RV64.Execute

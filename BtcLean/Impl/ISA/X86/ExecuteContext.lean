import BtcLean.Impl.ISA.X86.ExecuteChecks

/-!
  # The first x86-64 opcode context

  The opcode record stays in the table. The embedded tokenizer
  receives a pointer to it, a new cursor and ordinal and a nil
  payload. All other writes use the caller's stack.

  Checked claims:
  * The opcode checks see a nil Taproot context, empty conditional
    stack and disabled minimal-data byte.
  * The calls preserve protected reads outside the old frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script len cap main alt : Word} {s : State}

/-- The memory after the first token and the opcode prologue. -/
def checkMemory (heap : Memory) (sp vm bp ra : Word) (op : UInt8) : Memory :=
  opcodeStores (opcodeMemory heap sp vm bp ra op) sp (sp + 368) 0

/-- The dispatch call saves its return address under the opcode frame. -/
def dispatchMemory (heap : Memory) (sp vm bp ra : Word) (op : UInt8) : Memory :=
  storeLE 8 (checkMemory heap sp vm bp ra op) (sp + 40) (btcdAMD64ExecuteOpcodeBase + 624)

/-- The opcode prologue preserves live reads outside the constructor stack. -/
theorem checkMemory_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (bp ra : Word) (op : UInt8) :
    Preserved live old 296 m (checkMemory heap (child old) vm bp ra op) := by
  intro a n alive outside
  have clear := separate (free a n alive outside)
  exact (opcodeStores_framed _ _ _ _ a n clear).trans
    (opcodeMemory_kept free keep engine bp ra op a n alive outside)

/-- The link pushed by the dispatch call leaves those reads intact. -/
theorem dispatchMemory_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (bp ra : Word) (op : UInt8) :
    Preserved live old 296 m (dispatchMemory heap (child old) vm bp ra op) := by
  intro a n alive outside
  have slot := (separate (free a n alive outside)).storeField 40 8 (by decide)
  exact (slot.read_store _ _).trans (checkMemory_kept free keep engine bp ra op a n alive outside)

/-- The opcode checks see the original engine fields outside the tokenizer. -/
theorem checkMemory_read {off : Word} {n : Nat}
    (clear : Clear old vm 440) (fits : off.toNat + n ≤ 440)
    (sep : DisjointRead (vm + 176) 88 (vm + off) n) (heap : Memory) (bp ra : Word) (op : UInt8) :
    readLE (checkMemory heap (child old) vm bp ra op) (vm + off) n =
      readLE heap (vm + off) n := by
  have frame : DisjointRead (child old) 440 (vm + off) n := by
    simpa using (separate clear).field off.toNat n fits
  have slot := frame.storeField 112 8 (by decide)
  have link := frame.storeField 120 8 (by decide)
  exact (opcodeStores_framed _ _ _ _ _ _ frame).trans ((link.read_store _ _).trans
    ((afterNext_read slot sep _ _).trans (prefix_framed _ _ _ _ _ _ _ frame)))

/-- On the initial path the engine has no Taproot context, no
conditional frames and no minimal-data checks. -/
theorem dispatchContext (h : Success p live old fs vm pair m r script len cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    let out := checkMemory s.mem (child old) vm (r 5) ra op
    readLE out (vm + 424) 8 = 0 ∧ readLE out (vm + 360) 8 = 0 ∧ readLE out (vm + 312) 1 = 0 := by
  have data := returnedFrame h
  have ctx (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (sep : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :=
    (checkMemory_read clear fits (DisjointRead.atOffsets vm sep) s.mem (r 5) ra op).trans
      (data.bytes.read off n fits)
  simp (disch := decide) only [ctx, completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- Permissions on the opcode table include the first byte at the
address passed by the tokenizer. -/
theorem recordAccess (read : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32)) (op : UInt8) :
    UserSpan p.readable (record btcdAMD64OpcodesBase op) 1 := by
  have bound := op.toNat_lt
  have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have row := read.field (op.toNat * 32) 1 (by omega)
  rw [record, eq]
  rw [BitVec.ofNat_mul] at row
  exact row

end BtcLean.Impl.ISA.X86.Execute

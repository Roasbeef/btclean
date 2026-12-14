import BtcLean.Impl.ISA.RV64.ExecuteNop

/-!
  # The first RV64 btcd operation above the limit

  OP_NOP with count 201 increments the operation count before
  taking the error path.

  Checked claims:
  * The linked OP_NOP path stores 202 and calls convT with error 15
    and the pointer and length of the 35-byte message.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main val ra : Word}

open BtcLean.Impl.ISA.Tokenizer (errorType)

/-- The error code and string header occupy the last three words
of the executeOpcode frame. -/
def overStores (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 48) 15) (sp + 56) 0x5a5886) (sp + 64) 35

/-- Each saved word outside the frame survives the three writes. -/
theorem overStores_framed (m : Memory) (sp : Word) :
    Framed m (overStores m sp) sp 72 :=
  Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (fun _ _ _ => rfl)))

/-- The error stores keep the return link and set the local error
to code 15 with the linked message address and size. -/
theorem overStores_fields (m : Memory) (sp : Word) :
    readLE (overStores m sp) sp 8 = readLE m sp 8 ∧
    Spend.ErrorAt (overStores m sp) (sp + 48) 15 0x5a5886 35 := by
  constructor
  · have same : readLE (overStores m sp) (sp + 0) 8 = readLE m (sp + 0) 8 := by
      simp (disch := decide) only [overStores, DisjointRead.read_field]
    simpa using same
  simp (disch := decide) only [overStores, Spend.ErrorAt, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- The conversion call receives the local error with the operation
counter already updated in memory. -/
def OverRequest (m : Memory) (sp g : Word) (s : State) : Prop :=
  s.pc = btcdRV64ConvTBase ∧ s.regs 1 = btcdRV64ExecuteOpcodeBase + 402 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = errorType btcdRV64ErrorITab ∧
  s.regs 11 = sp + 48 ∧ s.mem = overStores m sp

/-- With 201 operations already counted, OP_NOP raises the stored
count to 202 and follows the operation limit branch. -/
theorem countOverLimit (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead vm 440 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0)
    (stack : Span p.writable sp 104) (sa : sp.toNat % 8 = 0) (top : r 2 = sp)
    (gap : DisjointRead sp 104 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
      (storeLE 8 m (vm + 376) 202))
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 72 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (ptr : r 10 = vm) (op : r 5 = 97) (context : readLE m (vm + 424) 8 = 0)
    (count : readLE m (vm + 376) 8 = 201) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 334, r, m⟩
      (OverRequest (storeLE 8 m (vm + 376) 202) sp (r 27)) := by
  rv_block mapped
  rw [ptr, context]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [op, ite_eq_right (by decide)]
  rv_block mapped
  simp only [ptr, count, store64]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 202 (safe.storeField 376 8 (by decide))
  rv_block image
  rv_block image
  simp only [top, store64]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide), ?_⟩
  have first := image.afterStore 8 15 (gap.storeField 48 8 (by decide))
  rv_block first
  simp only [top, store64]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide), ?_⟩
  have second := first.afterStore 8 0x5a5886 (gap.storeField 56 8 (by decide))
  rv_block second
  simp only [top, store64]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide), ?_⟩
  have last := second.afterStore 8 35 (gap.storeField 64 8 (by decide))
  rv_block last
  have linked := (overStores_framed _ sp).mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, top, rfl, rfl, ?_, rfl⟩
  simp [put_apply, top]

end BtcLean.Impl.ISA.RV64.Execute

import BtcLean.Impl.ISA.RV64.ExecuteVerifyBit

/-!
  # Boxing the RV64 EQUALVERIFY error

  Checked claims:
  * The helper stores the saved code and both result words returned
    by concatstring2, then invokes convT through the linked trampoline.
  * The linked epilogue returns the new object with the pinned
    error interface table.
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
  {sp ra vm g : Word} {s t : State}



/-- The caller's error object contains the saved code and the
returned message pointer and length in three consecutive words. -/
def verifyError (m : Memory) (sp code ptr len : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 48) code) (sp + 56) ptr) (sp + 64) len

/-- The linked stores and call pass the actual local error object
and descriptor address to the runtime conversion. -/
theorem verifyBox (mapped : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (ex : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (safe : DisjointRead sp 72 btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (stub : DisjointRead sp 72 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 72) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (read : DataAccess p.readable (sp + 96) 8)
    (saved : readLE m (sp + 96) 8 = 21) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase + 106, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTBase ∧ t.regs 1 = btcdRV64AbstractVerifyBase + 128 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = errorType btcdRV64ErrorITab ∧
      t.regs 11 = sp + 48 ∧ t.mem = verifyError m sp 21 (r 10) (r 11)) := by
  rv_block mapped
  rw [top, saved]
  refine ⟨read, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have code := mapped.afterStore 8 21 (safe.storeField 48 8 (by decide))
  rv_block code
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have ptr := code.afterStore 8 (r 10) (safe.storeField 56 8 (by decide))
  rv_block ptr
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have len := ptr.afterStore 8 (r 11) (safe.storeField 64 8 (by decide))
  rv_block len
  have first := jump.afterStore 8 21 (stub.storeField 48 8 (by decide))
  have second := first.afterStore 8 (r 10) (stub.storeField 56 8 (by decide))
  have final := second.afterStore 8 (r 11) (stub.storeField 64 8 (by decide))
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block final
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, by rw [top]; rfl, rfl⟩

/-- The helper returns the interface table and object pointer
supplied by the checked epilogue after conversion. -/
theorem verifyReject (mapped : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (ex : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64AbstractVerifyBase + 128, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩


end BtcLean.Impl.ISA.RV64.Execute

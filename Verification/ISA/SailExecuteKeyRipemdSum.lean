import SailExecuteKeyShaThrough

/-!
  # The paired RIPEMD-160 call to Sum

  Resume at the return link established by Write. The linked
  wrapper clears a separate 20-byte destination and passes its
  actual address to Sum, keeping the buffered receiver intact.

  Checked claims:
  * Every admitted Write continuation pairs through Sum entry.
  * The original request reads the same digest and has room for
    all 20 output bytes.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram ordinary)
open EngineWitness (separate)
open EngineWitness.KeyHash (methodBase AfterWrite writeSize methodScratch SumCall SumAt)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {m : Memory} {sig : List UInt8} {signature key : Script.Token} {s u v w : State}

/-- The measured request and the Sail path agree on the states
before and after the wrapper sets up the Sum call. -/
structure Summing (key : Script.Token) (v s : State) : Prop where
  /-- The linked method receives the established RIPEMD-160 buffer. -/
  call : SumCall key v s
  /-- The wrapper supplies every fetched instruction. -/
  narrow : CheckedTrace ripemdText v s
  /-- Each step from Write's continuation retires in Sail. -/
  sail : Relation.ReflTransGen
    (PairedIn ram (singleImageFamily btcdRV64Ripemd160Base btcdRV64Ripemd160)) v s

/-- The resumed wrapper reaches Sum with the same receiver, an
empty slice of capacity twenty and the measured continuation. -/
theorem toSum (result : AfterWrite m sig signature key u w v) :
    ∃ s, Summing key v s := by
  have image := result.held.code.wrapper
  obtain ⟨s, path, pc, link, sp, g, ctx, dest, len, cap, mem⟩ :=
    Execute.invokeSum (p := ripemdText) (r := v.regs) (sp := methodBase)
      image.1 (restricted image.2.1)
      (EngineWitness.outside (by decide) (by decide) image.2.2.1 image.2.2.2)
      (EngineWitness.writable (by decide) (by decide)) (by decide) result.top
  rw [← result.pc] at path
  have frame : Framed v.mem s.mem (methodBase + 44) 20 := by
    rw [mem]
    exact Execute.shaClearBytes_framed _ _ _ le_rfl
  have sail := oneSegment ripemdFetches ordinary image.2.1 image.1 path (by rw [pc]; decide)
  refine ⟨s, ⟨path.mono (textAllowed _ _), pc, link, sp, g.trans result.thread, ctx, dest,
    ⟨len, cap⟩, ?_, frame⟩, path, sail⟩
  rw [ctx]
  exact result.buffered.after frame (separate (by decide) (by decide) (by decide))

/-- The paired Sum call satisfies the existing memory, stack,
receiver and saved-link obligations of the method contract. -/
theorem Summing.client (path : Summing key v s) (result : AfterWrite m sig signature key u w v) :
    SumAt m sig signature key u v s := by
  have enter := path.call
  have frame : Framed v.mem s.mem 0x7000 writeSize :=
    fun a n gap => enter.effect a n (gap.storeField (methodScratch + 44) 20
      (by unfold writeSize; omega))
  have link := (enter.effect _ _ (separate (by decide) (by decide) (by decide))).trans
    result.held.saved
  have held := result.held.after frame link
  exact ⟨enter, held, enter.request held⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.toSum
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Summing.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

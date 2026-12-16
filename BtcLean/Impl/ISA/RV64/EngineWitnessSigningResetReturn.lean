import BtcLean.Impl.ISA.RV64.EngineWitnessSigningResetAt

/-!
  # Returning the initialized signing digest

  Checked claims:
  * The linked return uses the actual saved +100 link.
  * The returned memory contains the entire initial SHA-256 state.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {k : State}

/-- The same digest allocation reaches Reset and returns to the driver
with every initial word, both counters and the remaining zeroes. -/
structure ResetReturn (y z : State) : Prop where
  /-- The driver enters the actual method and consumes its RET. -/
  path : ∃ a, ResetAt y a ∧ Returns permissions a (· = z)
  /-- The method resumes in the caller at +100. -/
  pc : z.pc = btcdRV64DoubleHashRawBase + 100
  /-- The caller stack and goroutine are unchanged. -/
  caller : z.regs 2 = driverSP ∧ z.regs 27 = 0x6000
  /-- The saved pointer and receiver writes are the whole effect. -/
  mem : z.mem = resetMemory (storeLE 8 y.mem (driverSP + 96) hashPtr) hashPtr
  /-- The returned receiver agrees with the independent SHA-256 state. -/
  initial : HashInitial z.mem hashPtr

/-- The allocation supplies the selector byte. The actual Reset writes
the eight limbs and the counters before returning to the driver. -/
theorem HashGrant.resetReturn (grant : HashGrant scratch k y) (state : HashState x y)
    (pc : y.pc = btcdRV64DoubleHashRawBase + 94) :
    ∃ z, ResetReturn y z := by
  obtain ⟨a, start⟩ := grant.resetAt state pc
  have ex := state.methods.shaReset.2.1
  have gap : DisjointRead hashPtr 120 btcdRV64ShaResetBase btcdRV64ShaReset.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, test, branch, link, sp, g, obj, mem⟩ :=
    reset256 (r := a.regs) start.code ex
      (by rw [start.ptr]; exact ⟨by decide, readable (by decide)⟩)
      (by erw [start.ptr, readByte, start.zero 112 (by decide)]; rfl)
  rw [← start.pc] at test
  have img : Text.Mapped btcdRV64ShaResetBase btcdRV64ShaReset b.mem :=
    mem.symm ▸ start.code
  obtain ⟨c, write, next, ret, top, gor, receiver, words⟩ :=
    resetStore img ex gap grant.fresh.2.1 grant.fresh.2.2.1 (obj.trans start.ptr)
  rw [← branch] at write
  have image : Text.Mapped btcdRV64ShaResetBase btcdRV64ShaReset c.mem := by
    rw [words]
    exact (resetWords_frame _ _).mapped (by simpa using gap.storeField 0 32 (by decide)) img
  obtain ⟨last, z, done, decoded, step, loc, stack, thread, _, after⟩ :=
    Execute.resetReturn (r := c.regs) image ex (receiver.symm ▸ gap)
      (receiver.symm ▸ grant.fresh.2.1) (receiver.symm ▸ grant.fresh.2.2.1)
      (ret.trans (link.trans start.link))
  rw [← next] at done
  rw [receiver, words, mem] at after
  refine ⟨z, ⟨a, start, last, z, test.trans (write.trans done), decoded, step, rfl⟩, loc,
    ⟨stack.trans (top.trans (sp.trans start.caller.1)),
      thread.trans (gor.trans (g.trans start.caller.2))⟩, ?_, ?_⟩
  · rw [← start.mem]
    exact after
  rw [after]
  exact resetInitial start.zero

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

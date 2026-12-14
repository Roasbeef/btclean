import BtcLean.Impl.ISA.X86.EngineWitnessVerifyWrites

/-!
  # An explicit x86-64 concatstring2 response

  Checked claims:
  * The model reads the incoming strings and returns their
    concatenation, spilling RBX and RDI at +16 and +32.
  * The caller's two spill slots and all lower callee scratch
    are disjoint from the 21-byte destination.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


open BtcLean.Impl.ISA.RV64.EngineWitness (prior Before)

/-- Read the arguments from the reached Go interface. -/
def verifyParts (a : State) : List (Word × Word) :=
  [(a.regs 3, a.regs 1), (a.regs 7, a.regs 6)]

/-- The normal-path wrapper stores both input pointers in the
caller-supplied argument area. Lower scratch is unconstrained. -/
def stringEffect (a : State) (scratch : Memory) : Memory :=
  let heap := VerifyMessage.write a.mem (window 6) (verifyParts a)
  let top := a.regs 4
  clobber (storeLE 8 (storeLE 8 heap (top + 16) (a.regs 3)) (top + 32) (a.regs 7)) scratch top

/-- Only the mapped caller's nil buffer and bounded string lengths
select this service. The string contents come from argument memory. -/
def stringReply (scratch : Memory) (a : State) : Option State :=
  if a.pc = btcdAMD64ConcatString2Base ∧
      readLE a.mem (a.regs 4) 8 = btcdAMD64AbstractVerifyBase + 93 ∧
      a.regs 0 = 0 ∧ a.regs 1 = 14 ∧ a.regs 6 = 7 then
    let b := resume a (window 6) (stringEffect a scratch)
    some {b with regs := fun j => if j = 3 then a.regs 1 + a.regs 6 else b.regs j}
  else none

/-- The actual spills and scratch preserve everything outside
the reserved stack, including the result of the data service. -/
theorem stringEffect_frame (a : State) (scratch : Memory) (top : a.regs 4 = verifySlot) :
    Framed (VerifyMessage.write a.mem (window 6) (verifyParts a))
      (stringEffect a scratch) 0x7000 verifySpan := by
  unfold stringEffect
  simp only [top]
  apply verifyScratch
  iterate 2
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The returned message is a separate readable allocation and
contains precisely the original strings despite both pointer spills. -/
theorem VerifyConcat.made {u a : State} (call : VerifyConcat u a) (scratch : Memory) :
    MadeString (prior 6) (fun x => x.toNat < 2 ^ 47 ∧ permissions.readable x)
      a.mem (stringEffect a scratch) (verifyParts a) (window 6) 21 ∧
    stringBytes (stringEffect a scratch) (window 6) 21 = VerifyMessage.bytes := by
  obtain ⟨_, _, top, _, _, _, _, _, _, _, len, _, width, _, _, _, _, _, _, msg⟩ := call
  have lower : Before (prior 6) 6 := fun _ h => h
  have alloc := EngineWitness.allocate (n := 21) lower (by decide) (by decide)
  have fit : (21 : Word).toNat = messageSize (verifyParts a) := by
    rw [verifyParts, len, width]
    rfl
  have made := VerifyMessage.made (m := a.mem) alloc.1 fit
  have data := (stringBytes_framed (stringEffect_frame a scratch top)
    (separate (by decide) (by decide) (by decide) :
      DisjointRead 0x7000 verifySpan (window 6) 21)).trans made.2.2
  exact ⟨⟨alloc.1, fit, data⟩, data.trans msg⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

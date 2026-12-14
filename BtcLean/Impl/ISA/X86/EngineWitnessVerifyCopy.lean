import BtcLean.Impl.ISA.X86.EngineWitnessVerifyBox

/-!
  # The x86-64 EQUALVERIFY conversion service

  Checked claims:
  * The concrete model for convT copies the 24-byte input with
    the existing responder and spills its two arguments at +8 and +16.
  * Every choice of lower scratch preserves the return link, the copied
    object and the separate string allocation.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (prior Before copyError copyRead)

variable {b c back : State}

/-- This ABI model adds the two argument stores and private stack
effects of this convT call to the existing allocation service. -/
def boxEffect (c : State) (scratch heap : Memory) : Memory :=
  clobber (storeLE 8 (storeLE 8 heap (c.regs 4 + 8) (c.regs 0))
    (c.regs 4 + 16) (c.regs 3)) scratch (c.regs 4)

/-- Resume the measured call with the conversion result and its spills. -/
def boxReply (scratch : Memory) (c : State) : Option State :=
  if c.pc = btcdAMD64ConvTBase ∧
      readLE c.mem (c.regs 4) 8 = btcdAMD64AbstractVerifyBase + 133 ∧
      readLE c.mem (c.regs 0) 8 = 24 then
    (respond c).map fun raw => {raw with mem := boxEffect c scratch raw.mem}
  else none

/-- The conversion writes only its destination in addition to
the separately accounted scratch and caller argument slots. -/
theorem copyVerify_framed (m : Memory) (src dst : Word) :
    Framed m (copyError m src dst) dst 24 := by
  intro x n clear
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j h => clear j (by omega))]
    simp only [copyError, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

/-- Argument and scratch stores preserve the conversion link
and all reads beyond the modelled footprint. -/
theorem boxEffect_frame (scratch heap : Memory) (top : c.regs 4 = verifySlot) :
    Framed heap (boxEffect c scratch heap) 0x7000 verifySpan ∧
    readLE (boxEffect c scratch heap) verifySlot 8 = readLE heap verifySlot 8 := by
  unfold boxEffect
  simp only [top]
  constructor
  · apply verifyScratch
    iterate 2
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  rw [clobber_frame _ _ _ _ _ (separate (by decide) (by decide) (by decide))]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [DisjointRead.read_store]

/-- The live output region contains exactly the source words
despite the callee's scratch effects and spills. -/
theorem VerifyBox.data (box : VerifyBox b c) (scratch : Memory) :
    let heap := boxEffect c scratch (copyError c.mem (c.regs 3) (window 5))
    Copies (prior 5) (fun x => x.toNat < 2 ^ 47 ∧ permissions.readable x)
      c.mem heap (c.regs 4) (c.regs 3) (window 5) := by
  have lower : Before (prior 5) 5 := fun _ h => h
  have dest := EngineWitness.allocate (n := 24) lower (by decide) (by decide)
  have top := box.2.2.1
  refine ⟨dest.1, by decide, by rw [top]; exact separate (by decide) (by decide) (by decide), ?_⟩
  intro off fit
  have safe : DisjointRead 0x7000 verifySpan (window 5) 24 :=
    separate (by decide) (by decide) (by decide)
  exact ((boxEffect_frame scratch _ top).1 _ _ (by simpa using safe.field off.toNat 8 fit)).trans
    (copyRead _ _ _ off 8 fit)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

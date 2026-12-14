import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashDispatch

/-!
  # The RV64 constructor state in the locking script

  Checked claims:
  * Fixed engine fields and the separator at OP_HASH160 come from
    the selected constructor return and script switch.
  * Further steps can reuse the same constructor whenever they
    preserve this subset of the engine and the two script headers.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- Fixed reads still see the constructor result at the selected input.
The locking separator is zero after the switch. -/
def FromConstructor (m : Memory) (i : Nat) (sig h : List UInt8) (heap : Memory) : Prop :=
  ∃ s, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      (Split.regs i (Script.payToPubKeyHashScript h)) m 0xc000
      (word sig.length) (word sig.length) s ∧
    Locked (window 0) (window 1) s.mem heap

/-- Reading only the fixed fields suffices to retain the same constructor. -/
theorem FromConstructor.after {next : Memory} (start : FromConstructor m i sig h heap)
    (keep : ∀ a k, FixedRead (window 0) (window 1) a k → readLE next a k = readLE heap a k) :
    FromConstructor m i sig h next := by
  obtain ⟨s, ret, locked⟩ := start
  exact ⟨s, ret, locked.after keep⟩

/-- Each fixed read lies in the first two engine allocations. -/
theorem fixedSpan (read : FixedRead (window 0) (window 1) x n) :
    Span (prior 2) x n :=
  read.held (priorSpan (by decide)) (priorSpan (by decide))

/-- Dispatch, its saved link and the tokenizer all miss the fixed fields. -/
theorem FromConstructor.hash (start : FromConstructor m i sig h t.mem)
    (post : AtHash permissions live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 1 25 3 1 1 t w) :
    FromConstructor m i sig h w.mem := by
  obtain ⟨u, path, _, mem⟩ := post.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, details⟩ := path
  have effects := details.2.2.2.2.2.2.2.2.2.2
  apply start.after
  intro a k read
  have frame : DisjointRead (dispatchBase old) 208 a k :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  have stack : DisjointRead (base old) 296 a k :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  have link : DisjointRead (Next.frame (base old)) 8 a k :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  rw [mem]
  exact (hashMemory_read frame read.away.2.2.2 _ _).trans
    (effects.keep stack link read.away.2.1)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

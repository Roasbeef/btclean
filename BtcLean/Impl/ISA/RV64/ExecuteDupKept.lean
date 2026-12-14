import BtcLean.Impl.ISA.RV64.ExecuteDupAfter

/-!
  # Fixed reads through a checked RV64 OP_DUP

  Checked claims:
  * Step, Next, the dispatch and DupN leave disjoint reads unchanged.
  * The exclusion covers both the current item and all caller spills.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- Step and its nested calls can change only their stack ranges, the tokenizer,
the charged count, the operand depth and the new slot. -/
def DupKept (old vm main : Word) (d : Nat) (m heap : Memory) : Prop :=
  ∀ a k, Clear old a k → DisjointRead (dispatchBase old) 208 a k →
    DisjointRead (dupBase (dispatchBase old)) 156 a k →
    DisjointRead (vm + 176) 88 a k → DisjointRead (vm + 376) 8 a k →
    DisjointRead (vm + 296) 8 a k → DisjointRead (StackPush.slot main d) 24 a k →
    readLE heap a k = readLE m a k

/-- The tokenizer's frame and the exact post-DUP memory account for
all changes between the reached Step and its depth test. -/
theorem DupReturned.keep {raw value len cap : Word}
    (done : DupReturned heap (dispatchBase old) vm main g raw count d value len cap t)
    (effects : ReadEffects m heap (base old) vm) :
    DupKept old vm main d m t.mem := by
  intro a k clear frame deep tok charged depth slot
  obtain ⟨stack, link⟩ := separate clear
  obtain ⟨_, _, _, _, _, mem⟩ := done
  rw [mem]
  exact (dupMemory_read frame deep charged depth slot _ _ _ _ _ _).trans
    (effects.keep stack link tok)

end BtcLean.Impl.ISA.RV64.Execute
